use Outcome::{Detached, Ran};
use std::ffi::OsStr;
use std::fs;
use std::io::{self, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const BUSY_LIMIT: Duration = Duration::from_secs(20);
const BUSY_PAUSE: Duration = Duration::from_millis(200);
const VOLUME_NAME: &str = "ANTHOLOGYX";

pub struct Image {
    pub mount: PathBuf,
    device: PathBuf,
    identity: Identity,
    _dir: tempfile::TempDir,
}

pub trait Watch {
    fn printed(&mut self, _listing: &mut String) {}

    fn trying(&mut self, _program: &str, _args: &[&OsStr]) {}
}

impl Watch for () {}

enum Identity {
    DeviceInode(u64),
    ImageFile(PathBuf),
}

enum Outcome {
    Ran,
    Detached,
}

struct Format {
    layout: &'static str,
    partition_type: &'static str,
    newfs: &'static str,
    options: &'static [&'static str],
}

impl Format {
    fn of(filesystem: &str) -> Format {
        let (layout, partition_type, newfs, options): (_, _, _, &[_]) = match filesystem {
            "APFS" => ("GPTSPUD", "Apple_APFS", "newfs_apfs", &["-i"]),
            "Case-sensitive APFS" => ("GPTSPUD", "Apple_APFS", "newfs_apfs", &["-e"]),
            "HFS+" => ("GPTSPUD", "Apple_HFS", "newfs_hfs", &[]),
            "ExFAT" => ("MBRSPUD", "Windows_NTFS", "newfs_exfat", &[]),
            "MS-DOS" => ("MBRSPUD", "DOS_FAT_32", "newfs_msdos", &[]),
            other => panic!("the disk image helper cannot format {other:?}"),
        };
        Format {
            layout,
            partition_type,
            newfs,
            options,
        }
    }

    fn is_apfs(&self) -> bool {
        self.partition_type == "Apple_APFS"
    }
}

fn succeeded(program: &str, args: &[&OsStr], out: io::Result<Output>) -> Result<String, String> {
    let out = out
        .map_err(|error| format!("{program} could not be run for the disk image tests: {error}"))?;
    if !out.status.success() {
        return Err(format!(
            "{program} {args:?} failed: {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn try_run(program: &str, args: &[&OsStr]) -> Result<String, String> {
    succeeded(program, args, Command::new(program).args(args).output())
}

fn run(program: &str, args: &[&OsStr]) -> String {
    try_run(program, args).unwrap_or_else(|error| panic!("{error}"))
}

fn run_on(input: &[u8], program: &str, args: &[&OsStr]) -> String {
    let out = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            let written = child.stdin.take().expect("stdin is piped").write_all(input);
            let out = child.wait_with_output()?;
            match written {
                Err(error) if out.status.success() => Err(error),
                _ => Ok(out),
            }
        });
    succeeded(program, args, out).unwrap_or_else(|error| panic!("{error}"))
}

fn attached_device(attached: &str, kind_matches: impl Fn(&str) -> bool) -> Option<PathBuf> {
    attached.lines().find_map(|line| {
        let mut columns = line.split_whitespace();
        let device = columns.next()?;
        let kind = columns.next()?;
        kind_matches(kind).then(|| device.into())
    })
}

fn base_disk(attached: &str) -> Result<(PathBuf, u64), String> {
    let device = attached_device(attached, |kind| kind.ends_with("_partition_scheme"))
        .ok_or_else(|| format!("no base disk in {attached:?}"))?;
    let found = fs::metadata(&device)
        .map_err(|error| format!("the attached device {}: {error}", device.display()))?;
    Ok((device, found.ino()))
}

fn disk_of_file(
    image_file: &Path,
    read: &mut dyn FnMut(&mut String),
) -> Result<Option<PathBuf>, String> {
    let file =
        fs::metadata(image_file).map_err(|error| format!("{}: {error}", image_file.display()))?;
    let same_file = |path: &str| {
        fs::metadata(path).is_ok_and(|found| (found.dev(), found.ino()) == (file.dev(), file.ino()))
    };
    let mut info = try_run("hdiutil", &["info".as_ref()])?;
    read(&mut info);
    let mut images = vec![String::new()];
    for line in info.lines() {
        if !line.is_empty() && line.bytes().all(|byte| byte == b'=') {
            images.push(String::new());
        } else if let Some(image) = images.last_mut() {
            image.push_str(line);
            image.push('\n');
        }
    }
    let Some(image) = images.iter().find(|image| {
        image.lines().any(|line| {
            line.split_once(':').is_some_and(|(key, value)| {
                key.trim_end() == "image-path" && same_file(value.trim_start())
            })
        })
    }) else {
        return Ok(None);
    };
    image
        .lines()
        .find_map(|line| {
            let device = line.split_whitespace().next()?;
            device.starts_with("/dev/").then(|| device.into())
        })
        .map(Some)
        .ok_or_else(|| {
            format!(
                "hdiutil info lists {} with no device: {image:?}",
                image_file.display()
            )
        })
}

impl Image {
    pub fn attach(base: &Path, filesystem: &str, mount_name: &str) -> Image {
        Image::attach_watched(base, filesystem, mount_name, ())
    }

    pub fn attach_watched(
        base: &Path,
        filesystem: &str,
        mount_name: &str,
        mut watch: impl Watch,
    ) -> Image {
        let format = Format::of(filesystem);
        let dir = tempfile::Builder::new()
            .prefix("anthology-image-")
            .tempdir_in(base)
            .expect("temp dir");
        let file = dir.path().join("vault.dmg");
        let mount = dir.path().join(mount_name);
        fs::create_dir(&mount).expect("mount point");
        run(
            "hdiutil",
            &[
                "create".as_ref(),
                "-size".as_ref(),
                "16m".as_ref(),
                "-layout".as_ref(),
                format.layout.as_ref(),
                "-partitionType".as_ref(),
                format.partition_type.as_ref(),
                file.as_os_str(),
            ],
        );
        let mut attached = run(
            "hdiutil",
            &[
                "attach".as_ref(),
                "-nomount".as_ref(),
                "-nobrowse".as_ref(),
                file.as_os_str(),
            ],
        );
        watch.printed(&mut attached);
        let printed = base_disk(&attached);
        let (device, identity) = match &printed {
            Ok((device, ino)) => (device.clone(), Identity::DeviceInode(*ino)),
            Err(failure) => match disk_of_file(&file, &mut |info| watch.printed(info)) {
                Ok(Some(device)) => (device, Identity::ImageFile(file.clone())),
                Ok(None) => panic!(
                    "after hdiutil attach, {failure}; hdiutil info lists no disk for {}",
                    file.display()
                ),
                Err(unfound) => panic!(
                    "after hdiutil attach, {failure}; the disk could not be found to detach: \
                     {unfound}"
                ),
            },
        };
        let image = Image {
            mount,
            device,
            identity,
            _dir: dir,
        };
        if let Err(failure) = printed {
            let detached = match image.eject() {
                Ok(()) => "is detached".to_owned(),
                Err(error) => format!("could not be detached: {error}"),
            };
            panic!(
                "after hdiutil attach, {failure}; {}, listed for the image file by hdiutil info, \
                 {detached}",
                image.device.display()
            );
        }
        image.format_and_mount(&format, &attached, watch);
        image
    }

    fn format_and_mount(&self, format: &Format, attached: &str, mut watch: impl Watch) {
        let mut before_each_try = |program: &str, args: &[&OsStr]| watch.trying(program, args);
        let partition = attached_device(attached, |kind| kind == format.partition_type)
            .unwrap_or_else(|| {
                panic!(
                    "hdiutil attach printed no {} partition: {attached}",
                    format.partition_type
                )
            });
        let mut newfs: Vec<&OsStr> = format.options.iter().map(OsStr::new).collect();
        newfs.extend(["-v".as_ref(), VOLUME_NAME.as_ref(), partition.as_os_str()]);
        self.run_while_attached(format.newfs, &newfs, &mut before_each_try);
        let volume = if format.is_apfs() {
            apfs_volume(&partition)
        } else {
            partition
        };
        self.run_while_attached(
            "diskutil",
            &[
                "mount".as_ref(),
                "nobrowse".as_ref(),
                "-mountPoint".as_ref(),
                self.mount.as_os_str(),
                volume.as_os_str(),
            ],
            &mut before_each_try,
        );
    }

    fn run_while_attached(
        &self,
        program: &str,
        args: &[&OsStr],
        before_each_try: &mut dyn FnMut(&str, &[&OsStr]),
    ) {
        match self.run_until_not_busy(program, args, before_each_try) {
            Ok(Ran) => {}
            Ok(Detached) => panic!(
                "{} was detached before {program} {args:?} ran",
                self.device.display()
            ),
            Err(error) => panic!("{error}"),
        }
    }

    fn run_until_not_busy(
        &self,
        program: &str,
        args: &[&OsStr],
        before_each_try: &mut dyn FnMut(&str, &[&OsStr]),
    ) -> Result<Outcome, String> {
        let device = self.device.display();
        let deadline = Instant::now() + BUSY_LIMIT;
        loop {
            if !self.still_attached()? {
                return Ok(Detached);
            }
            before_each_try(program, args);
            let out = Command::new(program)
                .args(args)
                .output()
                .map_err(|error| format!("{program} could not be run: {error}"))?;
            if out.status.success() {
                return Ok(Ran);
            }
            let stderr = String::from_utf8_lossy(&out.stderr);
            let error = stderr.trim_end();
            if !error.ends_with("Resource busy") {
                return Err(format!(
                    "{program} {args:?} failed: {}{error}",
                    String::from_utf8_lossy(&out.stdout)
                ));
            }
            if Instant::now() >= deadline {
                return Err(format!(
                    "{device} was still busy after {BUSY_LIMIT:?}: {error}"
                ));
            }
            thread::sleep(BUSY_PAUSE);
        }
    }

    fn still_attached(&self) -> Result<bool, String> {
        let device = self.device.display();
        match &self.identity {
            Identity::DeviceInode(ino) => match fs::metadata(&self.device) {
                Ok(found) if found.ino() == *ino => Ok(true),
                Ok(_) => Err(format!("{device} is another disk now, not touching it")),
                Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
                Err(error) => Err(format!("{device} could not be checked: {error}")),
            },
            Identity::ImageFile(file) => match disk_of_file(file, &mut |_| {})? {
                Some(found) if found == self.device => Ok(true),
                Some(found) => Err(format!(
                    "{} is attached as {} now, not {device}; not touching {device}",
                    file.display(),
                    found.display()
                )),
                None => Ok(false),
            },
        }
    }

    fn eject(&self) -> Result<(), String> {
        self.run_until_not_busy(
            "hdiutil",
            &[
                "detach".as_ref(),
                "-force".as_ref(),
                self.device.as_os_str(),
            ],
            &mut |_, _| {},
        )
        .map(|_| ())
    }
}

fn apfs_volume(partition: &Path) -> PathBuf {
    let container = diskutil_plist_value(
        &["info".as_ref(), "-plist".as_ref(), partition.as_os_str()],
        "APFSContainerReference",
    );
    let volume = diskutil_plist_value(
        &["list".as_ref(), "-plist".as_ref(), container.as_ref()],
        "AllDisksAndPartitions.0.APFSVolumes.0.DeviceIdentifier",
    );
    Path::new("/dev").join(volume)
}

fn diskutil_plist_value(diskutil: &[&OsStr], key_path: &str) -> String {
    let plist = run("diskutil", diskutil);
    let value = run_on(
        plist.as_bytes(),
        "plutil",
        &[
            "-extract".as_ref(),
            key_path.as_ref(),
            "raw".as_ref(),
            "-o".as_ref(),
            "-".as_ref(),
            "-".as_ref(),
        ],
    );
    value.trim_end().to_owned()
}

impl Drop for Image {
    fn drop(&mut self) {
        if let Err(error) = self.eject() {
            if thread::panicking() {
                eprintln!("{error}");
            } else {
                panic!("{error}");
            }
        }
    }
}
