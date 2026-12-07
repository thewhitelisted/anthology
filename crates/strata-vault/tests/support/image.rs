use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};

const BUSY_LIMIT: Duration = Duration::from_secs(20);
const BUSY_PAUSE: Duration = Duration::from_millis(200);

pub struct Image {
    pub mount: PathBuf,
    file: PathBuf,
    _dir: tempfile::TempDir,
}

fn hdiutil(args: &[&OsStr]) -> Result<String, String> {
    let out = Command::new("hdiutil")
        .args(args)
        .output()
        .map_err(|error| format!("hdiutil {args:?} could not be run: {error}"))?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        Err(format!("hdiutil {args:?} failed: {}", stderr.trim_end()))
    }
}

fn retry_while_busy(mut attempt: impl FnMut() -> Result<(), String>) -> Result<(), String> {
    let deadline = Instant::now() + BUSY_LIMIT;
    loop {
        match attempt() {
            Err(error) if error.ends_with("Resource busy") => {
                if Instant::now() >= deadline {
                    return Err(format!(
                        "the disk image was still busy after {BUSY_LIMIT:?}: {error}"
                    ));
                }
                thread::sleep(BUSY_PAUSE);
            }
            done => return done,
        }
    }
}

fn attached_device(file: &Path) -> Result<Option<String>, String> {
    let info = hdiutil(&["info".as_ref()])?;
    let mut ours = false;
    for line in info.lines() {
        if let Some((key, value)) = line.split_once(':')
            && key.trim_end() == "image-path"
        {
            ours = Path::new(value.trim_start()) == file;
        } else if ours && line.starts_with("/dev/disk") {
            return Ok(line.split_whitespace().next().map(str::to_owned));
        }
    }
    Ok(None)
}

fn detach_if_attached(file: &Path) -> Result<(), String> {
    if let Some(device) = attached_device(file)? {
        hdiutil(&["detach".as_ref(), "-force".as_ref(), device.as_ref()])?;
    }
    Ok(())
}

impl Image {
    pub fn attach(base: &Path, filesystem: &str, mount_name: &str) -> Image {
        let dir = tempfile::Builder::new()
            .prefix("strata-image-")
            .tempdir_in(base)
            .expect("temp dir");
        let image = Image {
            mount: dir.path().join(mount_name),
            file: fs::canonicalize(dir.path())
                .expect("canonical temp dir")
                .join("vault.dmg"),
            _dir: dir,
        };
        fs::create_dir(&image.mount).expect("mount point");
        retry_while_busy(|| {
            detach_if_attached(&image.file)?;
            hdiutil(&[
                "create".as_ref(),
                "-ov".as_ref(),
                "-size".as_ref(),
                "16m".as_ref(),
                "-fs".as_ref(),
                filesystem.as_ref(),
                "-volname".as_ref(),
                "STRATAX".as_ref(),
                image.file.as_os_str(),
            ])?;
            Ok(())
        })
        .unwrap_or_else(|error| panic!("{error}"));
        hdiutil(&[
            "attach".as_ref(),
            "-nobrowse".as_ref(),
            "-mountpoint".as_ref(),
            image.mount.as_os_str(),
            image.file.as_os_str(),
        ])
        .unwrap_or_else(|error| panic!("{error}"));
        let device = attached_device(&image.file).unwrap_or_else(|error| panic!("{error}"));
        assert!(
            device.is_some(),
            "hdiutil info does not list {} after attaching it",
            image.file.display()
        );
        image
    }
}

impl Drop for Image {
    fn drop(&mut self) {
        if let Err(error) = retry_while_busy(|| detach_if_attached(&self.file)) {
            if thread::panicking() {
                eprintln!("{error}");
            } else {
                panic!("{error}");
            }
        }
    }
}
