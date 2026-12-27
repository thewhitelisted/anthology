use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use super::folder::{FileId, cannot_exist};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resolved {
    pub path: PathBuf,
    pub stale: bool,
}

#[derive(Debug, thiserror::Error)]
pub enum BookmarkError {
    #[error("bookmark data is malformed")]
    Malformed,
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
}

pub trait Bookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError>;
    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError>;
    fn start_access(&self, folder: &Path) -> bool;
    fn stop_access(&self, folder: &Path);
}

pub trait Volume {
    fn is_local(&self, folder: &Path) -> io::Result<bool>;
    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool>;
}

const PATH_BOOKMARK_MAGIC: &[u8] = b"anthology-path-bookmark-1\0";

#[derive(Debug, Clone, Copy, Default)]
pub struct PathBookmarks;

impl Bookmarks for PathBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        let meta = fs::metadata(folder).map_err(|source| BookmarkError::Io {
            path: folder.to_owned(),
            source,
        })?;
        let mut data = PATH_BOOKMARK_MAGIC.to_vec();
        data.extend_from_slice(&meta.dev().to_le_bytes());
        data.extend_from_slice(&meta.ino().to_le_bytes());
        data.extend_from_slice(folder.as_os_str().as_bytes());
        Ok(data)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        let rest = data
            .strip_prefix(PATH_BOOKMARK_MAGIC)
            .ok_or(BookmarkError::Malformed)?;
        if rest.len() <= 16 {
            return Err(BookmarkError::Malformed);
        }
        let (numbers, path) = rest.split_at(16);
        let word = |range: std::ops::Range<usize>| {
            u64::from_le_bytes(
                numbers[range]
                    .try_into()
                    .expect("the range is exactly eight bytes"),
            )
        };
        let stored = FileId {
            dev: word(0..8),
            ino: word(8..16),
        };
        resolve_stored(PathBuf::from(OsStr::from_bytes(path)), stored, |path| {
            fs::canonicalize(path)
        })
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

fn resolve_stored(
    path: PathBuf,
    stored: FileId,
    canonicalize: impl FnOnce(&Path) -> io::Result<PathBuf>,
) -> Result<Option<Resolved>, BookmarkError> {
    let found = fs::metadata(&path).and_then(|meta| {
        if meta.is_dir() && FileId::of(&meta) == stored {
            canonicalize(&path).map(Some)
        } else {
            Ok(None)
        }
    });
    match found {
        Ok(Some(real)) => {
            let stale = real != path;
            Ok(Some(Resolved { path: real, stale }))
        }
        Ok(None) => Ok(None),
        Err(error) if cannot_exist(&error) => Ok(None),
        Err(source) => Err(BookmarkError::Io { path, source }),
    }
}

#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
mod macos {
    use std::collections::HashMap;
    use std::ffi::{OsStr, c_void};
    use std::fs;
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::ptr;
    use std::slice;
    use std::sync::Mutex;

    use super::{BookmarkError, Bookmarks, PATH_BOOKMARK_MAGIC, PathBookmarks, Resolved};
    use crate::registry::folder::cannot_exist;

    type CFTypeRef = *const c_void;
    type CFAllocatorRef = *const c_void;
    type CFArrayRef = *const c_void;
    type CFDataRef = *const c_void;
    type CFErrorRef = *const c_void;
    type CFStringRef = *const c_void;
    type CFURLRef = *const c_void;
    type CFIndex = isize;
    type CFOptionFlags = usize;
    type Boolean = u8;

    const K_CFURL_BOOKMARK_CREATION_WITH_SECURITY_SCOPE: CFOptionFlags = 1 << 11;
    const K_CFURL_BOOKMARK_RESOLUTION_WITHOUT_UI: CFOptionFlags = 1 << 8;
    const K_CFURL_BOOKMARK_RESOLUTION_WITHOUT_MOUNTING: CFOptionFlags = 1 << 9;
    const K_CFURL_BOOKMARK_RESOLUTION_WITH_SECURITY_SCOPE: CFOptionFlags = 1 << 10;

    const NS_FILE_READ_NO_PERMISSION_ERROR: CFIndex = 257;
    const NS_FILE_READ_CORRUPT_FILE_ERROR: CFIndex = 259;

    const MACOS_BOOKMARK_MAGIC: &[u8] = b"book";
    const PATH_BUF_CAPACITY: usize = 4096;

    #[link(name = "CoreFoundation", kind = "framework")]
    unsafe extern "C" {
        static kCFErrorDomainPOSIX: CFStringRef;
        static kCFErrorDomainCocoa: CFStringRef;

        fn CFRelease(cf: CFTypeRef);
        fn CFEqual(the_first: CFTypeRef, the_second: CFTypeRef) -> Boolean;

        fn CFDataCreate(allocator: CFAllocatorRef, bytes: *const u8, length: CFIndex) -> CFDataRef;
        fn CFDataGetLength(the_data: CFDataRef) -> CFIndex;
        fn CFDataGetBytePtr(the_data: CFDataRef) -> *const u8;

        fn CFURLCreateFromFileSystemRepresentation(
            allocator: CFAllocatorRef,
            buffer: *const u8,
            buf_len: CFIndex,
            is_directory: Boolean,
        ) -> CFURLRef;
        fn CFURLGetFileSystemRepresentation(
            url: CFURLRef,
            resolve_against_base: Boolean,
            buffer: *mut u8,
            max_buf_len: CFIndex,
        ) -> Boolean;
        fn CFURLCreateBookmarkData(
            allocator: CFAllocatorRef,
            url: CFURLRef,
            options: CFOptionFlags,
            resource_properties_to_include: CFArrayRef,
            relative_to_url: CFURLRef,
            error: *mut CFErrorRef,
        ) -> CFDataRef;
        fn CFURLCreateByResolvingBookmarkData(
            allocator: CFAllocatorRef,
            bookmark: CFDataRef,
            options: CFOptionFlags,
            relative_to_url: CFURLRef,
            resource_properties_to_include: CFArrayRef,
            is_stale: *mut Boolean,
            error: *mut CFErrorRef,
        ) -> CFURLRef;
        fn CFURLStartAccessingSecurityScopedResource(url: CFURLRef) -> Boolean;
        fn CFURLStopAccessingSecurityScopedResource(url: CFURLRef);

        fn CFErrorGetDomain(err: CFErrorRef) -> CFStringRef;
        fn CFErrorGetCode(err: CFErrorRef) -> CFIndex;
    }

    struct CfOwned {
        raw: CFTypeRef,
    }

    // SAFETY: CoreFoundation immutable URL, Data, and Error objects are thread-safe to send across threads.
    unsafe impl Send for CfOwned {}

    // SAFETY: Access to stored `CFURLRef` handles is synchronized by `Mutex` in `MacOsBookmarks`.
    unsafe impl Sync for CfOwned {}

    impl CfOwned {
        fn new(raw: CFTypeRef) -> Option<CfOwned> {
            (!raw.is_null()).then(|| CfOwned { raw })
        }

        fn as_ptr(&self) -> CFTypeRef {
            self.raw
        }
    }

    impl Drop for CfOwned {
        fn drop(&mut self) {
            // SAFETY: `self.raw` is a non-null CoreFoundation object owned by this wrapper.
            unsafe {
                CFRelease(self.raw);
            }
        }
    }

    fn url_from_path(path: &Path) -> Result<CfOwned, BookmarkError> {
        let bytes = path.as_os_str().as_bytes();
        let len = CFIndex::try_from(bytes.len()).map_err(|_| BookmarkError::Io {
            path: path.to_owned(),
            source: io::Error::new(io::ErrorKind::InvalidInput, "path length exceeds CFIndex"),
        })?;
        let raw = {
            // SAFETY: `bytes` is a valid byte slice of length `len` for the duration of the call.
            unsafe { CFURLCreateFromFileSystemRepresentation(ptr::null(), bytes.as_ptr(), len, 1) }
        };
        CfOwned::new(raw).ok_or_else(|| BookmarkError::Io {
            path: path.to_owned(),
            source: io::Error::new(
                io::ErrorKind::InvalidInput,
                "CoreFoundation could not build a file URL for path",
            ),
        })
    }

    fn path_from_url(url: &CfOwned) -> Option<PathBuf> {
        let mut buf = vec![0u8; PATH_BUF_CAPACITY];
        let max_len = CFIndex::try_from(buf.len()).ok()?;
        let ok = {
            // SAFETY: `url` is a valid `CFURLRef` and `buf` has writable capacity `max_len`.
            unsafe { CFURLGetFileSystemRepresentation(url.as_ptr(), 1, buf.as_mut_ptr(), max_len) }
        };
        if ok == 0 {
            return None;
        }
        let nul = buf.iter().position(|&b| b == 0)?;
        Some(PathBuf::from(OsStr::from_bytes(&buf[..nul])))
    }

    fn classify_resolve_error(error: Option<CfOwned>) -> Result<Option<Resolved>, BookmarkError> {
        let Some(error) = error else {
            return Ok(None);
        };
        // SAFETY: `error` is a valid `CFErrorRef` returned by CoreFoundation.
        let (domain, code) = unsafe {
            (
                CFErrorGetDomain(error.as_ptr()),
                CFErrorGetCode(error.as_ptr()),
            )
        };
        // SAFETY: `domain` and `kCFErrorDomainPOSIX` are valid `CFStringRef`s when `domain` is non-null.
        let is_posix = !domain.is_null() && unsafe { CFEqual(domain, kCFErrorDomainPOSIX) != 0 };
        if is_posix && let Ok(errno) = i32::try_from(code) {
            let source = io::Error::from_raw_os_error(errno);
            if cannot_exist(&source) {
                return Ok(None);
            }
            return Err(BookmarkError::Io {
                path: PathBuf::new(),
                source,
            });
        }
        // SAFETY: `domain` and `kCFErrorDomainCocoa` are valid `CFStringRef`s when `domain` is non-null.
        let is_cocoa = !domain.is_null() && unsafe { CFEqual(domain, kCFErrorDomainCocoa) != 0 };
        if is_cocoa {
            if code == NS_FILE_READ_CORRUPT_FILE_ERROR {
                return Err(BookmarkError::Malformed);
            }
            if code == NS_FILE_READ_NO_PERMISSION_ERROR {
                return Err(BookmarkError::Io {
                    path: PathBuf::new(),
                    source: io::Error::from_raw_os_error(libc::EACCES),
                });
            }
        }
        Ok(None)
    }

    fn create_error_io(path: &Path, error: Option<CfOwned>) -> BookmarkError {
        if let Some(error) = error {
            // SAFETY: `error` is a valid `CFErrorRef` returned by CoreFoundation.
            let (domain, code) = unsafe {
                (
                    CFErrorGetDomain(error.as_ptr()),
                    CFErrorGetCode(error.as_ptr()),
                )
            };
            let is_posix = !domain.is_null() && {
                // SAFETY: `domain` and `kCFErrorDomainPOSIX` are valid `CFStringRef`s when `domain` is non-null.
                unsafe { CFEqual(domain, kCFErrorDomainPOSIX) != 0 }
            };
            if is_posix && let Ok(errno) = i32::try_from(code) {
                return BookmarkError::Io {
                    path: path.to_owned(),
                    source: io::Error::from_raw_os_error(errno),
                };
            }
            return BookmarkError::Io {
                path: path.to_owned(),
                source: io::Error::other(format!("macOS bookmark creation failed (code {code})")),
            };
        }
        BookmarkError::Io {
            path: path.to_owned(),
            source: io::Error::other("macOS bookmark creation failed"),
        }
    }

    #[derive(Default)]
    pub struct MacOsBookmarks {
        resolved_urls: Mutex<HashMap<PathBuf, CfOwned>>,
    }

    impl MacOsBookmarks {
        pub fn new() -> MacOsBookmarks {
            MacOsBookmarks::default()
        }

        fn lookup_url_key(map: &HashMap<PathBuf, CfOwned>, folder: &Path) -> Option<PathBuf> {
            if map.contains_key(folder) {
                return Some(folder.to_path_buf());
            }
            let canonical = fs::canonicalize(folder).ok()?;
            map.contains_key(&canonical).then_some(canonical)
        }
    }

    impl Bookmarks for MacOsBookmarks {
        fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
            let meta = fs::metadata(folder).map_err(|source| BookmarkError::Io {
                path: folder.to_owned(),
                source,
            })?;
            if !meta.is_dir() {
                return Err(BookmarkError::Io {
                    path: folder.to_owned(),
                    source: io::Error::from_raw_os_error(libc::ENOTDIR),
                });
            }
            let canonical = fs::canonicalize(folder).unwrap_or_else(|_| folder.to_path_buf());
            let url = url_from_path(&canonical)?;
            let mut raw_err: CFErrorRef = ptr::null();
            // SAFETY: `url` is a valid `CFURLRef` and `raw_err` is a valid out-pointer.
            let raw_data = unsafe {
                CFURLCreateBookmarkData(
                    ptr::null(),
                    url.as_ptr(),
                    K_CFURL_BOOKMARK_CREATION_WITH_SECURITY_SCOPE,
                    ptr::null(),
                    ptr::null(),
                    &mut raw_err,
                )
            };
            let error = CfOwned::new(raw_err);
            let data = CfOwned::new(raw_data).ok_or_else(|| create_error_io(folder, error))?;
            // SAFETY: `data` is a valid `CFDataRef` owned by this scope.
            let len = unsafe { CFDataGetLength(data.as_ptr()) };
            let len = usize::try_from(len).map_err(|_| BookmarkError::Malformed)?;
            if len == 0 {
                return Err(BookmarkError::Malformed);
            }
            // SAFETY: `data` is a valid non-empty `CFDataRef` of `len` bytes.
            let ptr = unsafe { CFDataGetBytePtr(data.as_ptr()) };
            if ptr.is_null() {
                return Err(BookmarkError::Malformed);
            }
            // SAFETY: `ptr` points to `len` readable bytes owned by `data` for the slice lifetime.
            let bytes = unsafe { slice::from_raw_parts(ptr, len) }.to_vec();
            Ok(bytes)
        }

        fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
            if data.starts_with(PATH_BOOKMARK_MAGIC) {
                return PathBookmarks.resolve(data);
            }
            if !data.starts_with(MACOS_BOOKMARK_MAGIC) {
                return Err(BookmarkError::Malformed);
            }
            let len = CFIndex::try_from(data.len()).map_err(|_| BookmarkError::Malformed)?;
            // SAFETY: `data` is a valid byte slice of length `len`.
            let raw_data = unsafe { CFDataCreate(ptr::null(), data.as_ptr(), len) };
            let cf_data = CfOwned::new(raw_data).ok_or(BookmarkError::Malformed)?;
            let mut is_stale: Boolean = 0;
            let mut raw_err: CFErrorRef = ptr::null();
            let options = K_CFURL_BOOKMARK_RESOLUTION_WITH_SECURITY_SCOPE
                | K_CFURL_BOOKMARK_RESOLUTION_WITHOUT_UI
                | K_CFURL_BOOKMARK_RESOLUTION_WITHOUT_MOUNTING;
            // SAFETY: `cf_data` is a valid `CFDataRef`, and `is_stale`/`raw_err` are valid out-pointers.
            let raw_url = unsafe {
                CFURLCreateByResolvingBookmarkData(
                    ptr::null(),
                    cf_data.as_ptr(),
                    options,
                    ptr::null(),
                    ptr::null(),
                    &mut is_stale,
                    &mut raw_err,
                )
            };
            let error = CfOwned::new(raw_err);
            let Some(url) = CfOwned::new(raw_url) else {
                return classify_resolve_error(error);
            };
            let Some(raw_path) = path_from_url(&url) else {
                return Ok(None);
            };
            let path = match fs::metadata(&raw_path) {
                Ok(meta) if meta.is_dir() => fs::canonicalize(&raw_path).unwrap_or(raw_path),
                Ok(_) => return Ok(None),
                Err(err) if cannot_exist(&err) => return Ok(None),
                Err(source) => {
                    return Err(BookmarkError::Io {
                        path: raw_path,
                        source,
                    });
                }
            };
            if let Ok(mut guard) = self.resolved_urls.lock() {
                guard.insert(path.clone(), url);
            }
            Ok(Some(Resolved {
                path,
                stale: is_stale != 0,
            }))
        }

        fn start_access(&self, folder: &Path) -> bool {
            let Ok(guard) = self.resolved_urls.lock() else {
                return false;
            };
            let Some(key) = Self::lookup_url_key(&guard, folder) else {
                return true;
            };
            let Some(url) = guard.get(&key) else {
                return true;
            };
            // SAFETY: `url` is a valid `CFURLRef` returned by `CFURLCreateByResolvingBookmarkData`.
            unsafe { CFURLStartAccessingSecurityScopedResource(url.as_ptr()) != 0 }
        }

        fn stop_access(&self, folder: &Path) {
            let Ok(guard) = self.resolved_urls.lock() else {
                return;
            };
            let Some(key) = Self::lookup_url_key(&guard, folder) else {
                return;
            };
            if let Some(url) = guard.get(&key) {
                // SAFETY: `url` is a valid `CFURLRef` returned by `CFURLCreateByResolvingBookmarkData`.
                unsafe {
                    CFURLStopAccessingSecurityScopedResource(url.as_ptr());
                }
            }
        }
    }
}

#[cfg(target_os = "macos")]
pub use macos::MacOsBookmarks;

#[cfg(target_os = "macos")]
pub type PlatformBookmarks = MacOsBookmarks;

#[cfg(not(target_os = "macos"))]
pub type PlatformBookmarks = PathBookmarks;

#[derive(Debug, Clone, Copy, Default)]
pub struct SystemVolume;

fn swap_first_ascii_letter(name: &str) -> Option<String> {
    let at = name.find(|c: char| c.is_ascii_alphabetic())?;
    let mut swapped = name.to_owned();
    let byte = name.as_bytes()[at];
    let other = if byte.is_ascii_uppercase() {
        byte.to_ascii_lowercase()
    } else {
        byte.to_ascii_uppercase()
    };
    swapped.replace_range(at..=at, char::from(other).encode_utf8(&mut [0; 4]));
    Some(swapped)
}

fn case_probe(entry: &Path, dev: u64) -> io::Result<Option<bool>> {
    let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
        return Ok(None);
    };
    let (Some(parent), Some(swapped)) = (entry.parent(), swap_first_ascii_letter(name)) else {
        return Ok(None);
    };
    let original = fs::symlink_metadata(entry)?;
    if original.dev() != dev || fs::symlink_metadata(parent)?.dev() != dev {
        return Ok(None);
    }
    match fs::symlink_metadata(parent.join(swapped)) {
        Ok(other) => Ok(Some(
            other.dev() != original.dev() || other.ino() != original.ino(),
        )),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Some(true)),
        Err(error) => Err(error),
    }
}

pub fn is_local_mount(statfs_flags: u32) -> bool {
    statfs_flags & libc::MNT_LOCAL as u32 != 0
}

impl Volume for SystemVolume {
    fn is_local(&self, folder: &Path) -> io::Result<bool> {
        Ok(is_local_mount(rustix::fs::statfs(folder)?.f_flags))
    }

    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool> {
        let folder = fs::canonicalize(folder)?;
        let dev = fs::metadata(&folder)?.dev();
        for ancestor in folder.ancestors() {
            if fs::symlink_metadata(ancestor)?.dev() != dev {
                break;
            }
            if let Some(answer) = case_probe(ancestor, dev)? {
                return Ok(answer);
            }
        }
        let mut stack = vec![folder];
        while let Some(dir) = stack.pop() {
            for entry in fs::read_dir(&dir)? {
                let entry = entry?;
                if let Some(answer) = case_probe(&entry.path(), dev)? {
                    return Ok(answer);
                }
                if entry.file_type()?.is_dir() {
                    stack.push(entry.path());
                }
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stored_id(path: &Path) -> FileId {
        FileId::of(&fs::metadata(path).expect("the test folder exists"))
    }

    #[test]
    fn folder_vanishing_before_canonicalize_is_missing() {
        let root = tempfile::tempdir().expect("a temp dir can be created");
        let folder = root.path().join("vault");
        fs::create_dir(&folder).expect("the vault folder can be created");
        let stored = stored_id(&folder);
        let resolved = resolve_stored(folder.clone(), stored, |path| {
            fs::remove_dir(path).expect("the vault folder can be removed");
            fs::canonicalize(path)
        });
        assert!(matches!(resolved, Ok(None)), "{resolved:?}");
    }

    #[test]
    fn canonicalize_errors_are_classified_like_metadata_errors() {
        let root = tempfile::tempdir().expect("a temp dir can be created");
        let folder = root.path().join("vault");
        fs::create_dir(&folder).expect("the vault folder can be created");
        let stored = stored_id(&folder);
        for errno in [libc::ENOENT, libc::ENOTDIR, libc::ELOOP] {
            let resolved = resolve_stored(folder.clone(), stored, |_| {
                Err(io::Error::from_raw_os_error(errno))
            });
            assert!(matches!(resolved, Ok(None)), "{errno}: {resolved:?}");
        }
        for errno in [libc::EACCES, libc::EIO] {
            let resolved = resolve_stored(folder.clone(), stored, |_| {
                Err(io::Error::from_raw_os_error(errno))
            });
            assert!(
                matches!(
                    &resolved,
                    Err(BookmarkError::Io { path, source })
                        if path == &folder && source.raw_os_error() == Some(errno)
                ),
                "{errno}: {resolved:?}"
            );
        }
        let real = fs::canonicalize(&folder).expect("the vault folder exists");
        let resolved = resolve_stored(folder.clone(), stored, |_| Ok(real.clone()))
            .expect("a present folder resolves");
        assert_eq!(
            resolved,
            Some(Resolved {
                stale: real != folder,
                path: real,
            })
        );
    }

    #[test]
    fn a_stored_folder_is_missing_exactly_when_the_error_says_it_cannot_exist() {
        let root = tempfile::tempdir().expect("a temp dir can be created");
        let folder = root.path().join("vault");
        fs::create_dir(&folder).expect("the vault folder can be created");
        let stored = stored_id(&folder);
        for errno in 1..=libc::ELAST {
            let resolved = resolve_stored(folder.clone(), stored, |_| {
                Err(io::Error::from_raw_os_error(errno))
            });
            let missing = [libc::ENOENT, libc::ENOTDIR, libc::ELOOP].contains(&errno);
            match &resolved {
                Ok(None) => assert!(missing, "{errno}"),
                Err(BookmarkError::Io { path, source }) => {
                    assert_eq!((path, source.raw_os_error()), (&folder, Some(errno)));
                    assert!(!missing, "{errno}");
                }
                _ => panic!("{errno}: {resolved:?}"),
            }
        }
    }
}
