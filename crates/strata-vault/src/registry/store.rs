use std::collections::BTreeMap;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use rustix::fs::{FlockOperation, flock};
use rustix::io::Errno;
use serde::de::{self, Deserializer, MapAccess, Visitor};
use serde::{Deserialize, Serialize};

use super::RegistryError;

pub const REGISTRY_FILE: &str = "vaults.json";
pub const TEMP_PREFIX: &str = "vaults.json.";
pub const TEMP_SUFFIX: &str = ".tmp";
pub const LOCK_FILE: &str = "vaults.json.lock";
pub const SCHEMA_VERSION: u64 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VaultId([u8; 16]);

const HYPHENS: [usize; 4] = [8, 13, 18, 23];

impl VaultId {
    pub fn random() -> VaultId {
        let mut bytes = [0u8; 16];
        getrandom::fill(&mut bytes)
            .expect("macOS getentropy always fills 16 bytes; a failure means the OS is broken");
        bytes[6] = (bytes[6] & 0x0f) | 0x40;
        bytes[8] = (bytes[8] & 0x3f) | 0x80;
        VaultId(bytes)
    }

    pub fn fresh(taken: &BTreeMap<VaultId, Entry>, mut source: impl FnMut() -> VaultId) -> VaultId {
        loop {
            let id = source();
            if !taken.contains_key(&id) {
                return id;
            }
        }
    }

    pub fn parse(text: &str) -> Option<VaultId> {
        let raw = text.as_bytes();
        if raw.len() != 36 || HYPHENS.iter().any(|&i| raw[i] != b'-') {
            return None;
        }
        let hex: Vec<u8> = raw
            .iter()
            .enumerate()
            .filter(|(i, _)| !HYPHENS.contains(i))
            .map(|(_, b)| *b)
            .collect();
        let bytes = from_hex(std::str::from_utf8(&hex).ok()?)?;
        Some(VaultId(bytes.try_into().ok()?))
    }
}

impl fmt::Display for VaultId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = to_hex(&self.0);
        write!(
            f,
            "{}-{}-{}-{}-{}",
            &hex[0..8],
            &hex[8..12],
            &hex[12..16],
            &hex[16..20],
            &hex[20..32]
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub bookmark: Vec<u8>,
    pub last_path: PathBuf,
    pub last_opened: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Registry {
    pub vaults: BTreeMap<VaultId, Entry>,
}

#[derive(Serialize)]
struct FileV1 {
    schema: u64,
    vaults: BTreeMap<String, EntryV1>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FileV1In {
    #[serde(rename = "schema")]
    _schema: u64,
    vaults: UniqueKeys,
}

#[derive(Deserialize)]
struct SchemaProbe {
    schema: Option<serde_json::Value>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct EntryV1 {
    bookmark: String,
    last_path: String,
    last_opened: Option<i64>,
}

struct UniqueKeys(Vec<(String, EntryV1)>);

struct UniqueKeysVisitor;

impl<'de> Visitor<'de> for UniqueKeysVisitor {
    type Value = UniqueKeys;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a map of vault ids to entries")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<UniqueKeys, A::Error> {
        let mut out: Vec<(String, EntryV1)> = Vec::new();
        while let Some((key, entry)) = map.next_entry::<String, EntryV1>()? {
            if out.iter().any(|(seen, _)| *seen == key) {
                return Err(de::Error::custom(format!(
                    "vault {key:?} appears more than once"
                )));
            }
            out.push((key, entry));
        }
        Ok(UniqueKeys(out))
    }
}

impl<'de> Deserialize<'de> for UniqueKeys {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_map(UniqueKeysVisitor)
    }
}

fn to_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push(char::from(DIGITS[usize::from(b >> 4)]));
        out.push(char::from(DIGITS[usize::from(b & 15)]));
    }
    out
}

fn from_hex(text: &str) -> Option<Vec<u8>> {
    let digit = |c: u8| match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        _ => None,
    };
    if !text.len().is_multiple_of(2) {
        return None;
    }
    text.as_bytes()
        .chunks(2)
        .map(|pair| Some(digit(pair[0])? << 4 | digit(pair[1])?))
        .collect()
}

impl Registry {
    pub fn to_json(&self) -> Result<String, RegistryError> {
        let mut vaults = BTreeMap::new();
        for (id, entry) in &self.vaults {
            let last_path = entry
                .last_path
                .to_str()
                .ok_or_else(|| RegistryError::NonUtf8Path(entry.last_path.clone()))?
                .to_owned();
            vaults.insert(
                id.to_string(),
                EntryV1 {
                    bookmark: to_hex(&entry.bookmark),
                    last_path,
                    last_opened: entry.last_opened,
                },
            );
        }
        let file = FileV1 {
            schema: SCHEMA_VERSION,
            vaults,
        };
        let mut text = serde_json::to_string_pretty(&file)
            .expect("a map of strings and integers always serializes to JSON");
        text.push('\n');
        Ok(text)
    }

    pub fn from_json(bytes: &[u8], path: &Path) -> Result<Registry, RegistryError> {
        let corrupt = |detail: String| RegistryError::Corrupt {
            path: path.to_owned(),
            detail,
        };
        let probe: SchemaProbe =
            serde_json::from_slice(bytes).map_err(|e| corrupt(e.to_string()))?;
        let schema = probe
            .schema
            .as_ref()
            .and_then(serde_json::Value::as_u64)
            .ok_or_else(|| corrupt("no numeric \"schema\" field".to_owned()))?;
        if schema != SCHEMA_VERSION {
            return Err(RegistryError::UnsupportedSchema {
                path: path.to_owned(),
                found: schema,
            });
        }
        let file: FileV1In = serde_json::from_slice(bytes).map_err(|e| corrupt(e.to_string()))?;
        let mut registry = Registry::default();
        for (key, entry) in file.vaults.0 {
            let id = VaultId::parse(&key)
                .ok_or_else(|| corrupt(format!("{key:?} is not a lowercase hyphenated UUID")))?;
            let bookmark = from_hex(&entry.bookmark)
                .ok_or_else(|| corrupt(format!("bookmark of {key} is not lowercase hex")))?;
            registry.vaults.insert(
                id,
                Entry {
                    bookmark,
                    last_path: PathBuf::from(entry.last_path),
                    last_opened: entry.last_opened,
                },
            );
        }
        Ok(registry)
    }

    pub fn load(file: &Path) -> Result<Registry, RegistryError> {
        match fs::read(file) {
            Ok(bytes) => Registry::from_json(&bytes, file),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Registry::default()),
            Err(source) => Err(RegistryError::Io {
                path: file.to_owned(),
                source,
            }),
        }
    }

    pub fn save(&self, file: &Path) -> Result<(), RegistryError> {
        let text = self.to_json()?;
        write_atomic(file, text.as_bytes())
    }
}

fn io_at(path: &Path) -> impl FnOnce(io::Error) -> RegistryError + use<> {
    let path = path.to_owned();
    move |source| RegistryError::Io { path, source }
}

fn temp_name() -> String {
    let mut bytes = [0u8; 8];
    getrandom::fill(&mut bytes)
        .expect("macOS getentropy always fills 8 bytes; a failure means the OS is broken");
    format!("{TEMP_PREFIX}{}{TEMP_SUFFIX}", to_hex(&bytes))
}

fn write_atomic(file: &Path, bytes: &[u8]) -> Result<(), RegistryError> {
    let dir = file.parent().ok_or_else(|| RegistryError::Io {
        path: file.to_owned(),
        source: io::Error::new(io::ErrorKind::InvalidInput, "registry file has no parent"),
    })?;
    fs::create_dir_all(dir).map_err(io_at(dir))?;
    let temp = dir.join(temp_name());
    let mut out = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temp)
        .map_err(io_at(&temp))?;
    let written = out
        .write_all(bytes)
        .and_then(|()| out.sync_all())
        .map_err(io_at(&temp))
        .and_then(|()| {
            drop(out);
            fs::rename(&temp, file).map_err(io_at(file))
        });
    if let Err(error) = written {
        let _ = fs::remove_file(&temp);
        return Err(error);
    }
    File::open(dir)
        .and_then(|d| d.sync_all())
        .map_err(io_at(dir))
}

#[derive(Debug)]
pub struct RegistryLock {
    _file: File,
}

pub fn lock_dir(dir: &Path) -> Result<RegistryLock, RegistryError> {
    fs::create_dir_all(dir).map_err(io_at(dir))?;
    let path = dir.join(LOCK_FILE);
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(&path)
        .map_err(io_at(&path))?;
    loop {
        match flock(&file, FlockOperation::LockExclusive) {
            Ok(()) => return Ok(RegistryLock { _file: file }),
            Err(Errno::INTR) => continue,
            Err(errno) => return Err(io_at(&path)(errno.into())),
        }
    }
}
