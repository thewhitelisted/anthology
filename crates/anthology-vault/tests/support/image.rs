use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};

const BUSY_LIMIT: Duration = Duration::from_secs(20);
const BUSY_PAUSE: Duration = Duration::from_millis(200);

pub struct Image {
    pub mount: PathBuf,
    device: PathBuf,
    device_ino: u64,
    _dir: tempfile::TempDir,
}

fn hdiutil(args: &[&OsStr]) -> String {
    let out = Command::new("hdiutil")
        .args(args)
        .output()
        .expect("hdiutil must be installed to run the disk image tests");
    assert!(
        out.status.success(),
        "hdiutil {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn base_disk(attached: &str) -> Option<PathBuf> {
    attached.lines().find_map(|line| {
        let mut columns = line.split_whitespace();
        let device = columns.next()?;
        let kind = columns.next()?;
        kind.ends_with("_partition_scheme").then(|| device.into())
    })
}

impl Image {
    pub fn attach(base: &Path, filesystem: &str, mount_name: &str) -> Image {
        let dir = tempfile::Builder::new()
            .prefix("anthology-image-")
            .tempdir_in(base)
            .expect("temp dir");
        let image = dir.path().join("vault.dmg");
        let mount = dir.path().join(mount_name);
        fs::create_dir(&mount).expect("mount point");
        hdiutil(&[
            "create".as_ref(),
            "-size".as_ref(),
            "16m".as_ref(),
            "-fs".as_ref(),
            filesystem.as_ref(),
            "-volname".as_ref(),
            "ANTHOLOGYX".as_ref(),
            image.as_os_str(),
        ]);
        let attached = hdiutil(&[
            "attach".as_ref(),
            "-nobrowse".as_ref(),
            "-mountpoint".as_ref(),
            mount.as_os_str(),
            image.as_os_str(),
        ]);
        let device = base_disk(&attached)
            .unwrap_or_else(|| panic!("hdiutil attach printed no base disk: {attached}"));
        let device_ino = fs::metadata(&device).expect("attached device").ino();
        Image {
            mount,
            device,
            device_ino,
            _dir: dir,
        }
    }

    fn eject(&self) -> Result<(), String> {
        let device = self.device.display();
        let deadline = Instant::now() + BUSY_LIMIT;
        loop {
            match fs::metadata(&self.device) {
                Ok(found) if found.ino() == self.device_ino => {}
                Ok(_) => return Err(format!("{device} is another disk now, not ejecting it")),
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
                Err(error) => return Err(format!("{device} could not be checked: {error}")),
            }
            let out = Command::new("hdiutil")
                .args(["detach", "-force"])
                .arg(&self.device)
                .output()
                .map_err(|error| format!("hdiutil detach could not be run: {error}"))?;
            if out.status.success() {
                return Ok(());
            }
            let stderr = String::from_utf8_lossy(&out.stderr);
            let error = stderr.trim_end();
            if !error.ends_with("Resource busy") {
                return Err(format!("hdiutil detach {device} failed: {error}"));
            }
            if Instant::now() >= deadline {
                return Err(format!(
                    "{device} was still busy after {BUSY_LIMIT:?}: {error}"
                ));
            }
            thread::sleep(BUSY_PAUSE);
        }
    }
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
