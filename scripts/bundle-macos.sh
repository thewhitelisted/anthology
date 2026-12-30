#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

ADHOC=0
SKIP_BUILD=0
CREATE_DMG=0
NOTARIZE=0

usage() {
  cat <<'EOF'
Usage: scripts/bundle-macos.sh [OPTIONS]

Assemble, optionally code-sign, notarize, and package Anthology.app for macOS.

Options:
  --adhoc        Ad-hoc sign the app bundle for local verification
  --skip-build   Reuse existing target/release/anthology-app binary
  --dmg          Also package target/release/bundle/Anthology-<version>.dmg
  --notarize     Submit signed bundle/DMG via xcrun notarytool and staple
  -h, --help     Show this help message

Environment variables:
  APPLE_SIGNING_IDENTITY  Developer ID Application signing identity
  APPLE_NOTARY_PROFILE    Keychain profile for xcrun notarytool
  ANTHOLOGY_VERSION       Override bundle version (defaults to Cargo.toml)
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --adhoc)
      ADHOC=1
      shift
      ;;
    --skip-build)
      SKIP_BUILD=1
      shift
      ;;
    --dmg)
      CREATE_DMG=1
      shift
      ;;
    --notarize)
      NOTARIZE=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "bundle-macos.sh: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

VERSION="${ANTHOLOGY_VERSION:-$(awk -F'"' '/^version *= *"/ { print $2; exit }' "${REPO_ROOT}/Cargo.toml")}"
if [[ -z "${VERSION}" ]]; then
  echo "bundle-macos.sh: could not determine version from Cargo.toml" >&2
  exit 1
fi

INFO_PLIST_SRC="${REPO_ROOT}/packaging/macos/Info.plist"
ENTITLEMENTS="${REPO_ROOT}/packaging/macos/Anthology.entitlements"
ICON_SRC="${REPO_ROOT}/crates/anthology-app/assets/brand/macos/Anthology.icns"
ICONSET_SRC="${REPO_ROOT}/crates/anthology-app/assets/brand/macos/AppIcon.iconset"
FONTS_SRC="${REPO_ROOT}/crates/anthology-app/assets/fonts"

if [[ "${SKIP_BUILD}" -eq 0 ]]; then
  cargo build --release -p anthology-app --manifest-path "${REPO_ROOT}/Cargo.toml"
fi

BIN_PATH="${REPO_ROOT}/target/release/anthology-app"
if [[ ! -x "${BIN_PATH}" ]]; then
  echo "bundle-macos.sh: release binary not found at ${BIN_PATH}" >&2
  exit 1
fi

BUNDLE_ROOT="${REPO_ROOT}/target/release/bundle"
APP_DIR="${BUNDLE_ROOT}/Anthology.app"
CONTENTS_DIR="${APP_DIR}/Contents"
MACOS_DIR="${CONTENTS_DIR}/MacOS"
RESOURCES_DIR="${CONTENTS_DIR}/Resources"

rm -rf "${APP_DIR}"
mkdir -p "${MACOS_DIR}" "${RESOURCES_DIR}"

cp "${BIN_PATH}" "${MACOS_DIR}/anthology-app"
chmod 755 "${MACOS_DIR}/anthology-app"

cp "${INFO_PLIST_SRC}" "${CONTENTS_DIR}/Info.plist"
plutil -replace CFBundleShortVersionString -string "${VERSION}" "${CONTENTS_DIR}/Info.plist"
plutil -replace CFBundleVersion -string "${VERSION}" "${CONTENTS_DIR}/Info.plist"
plutil -lint "${CONTENTS_DIR}/Info.plist" >/dev/null

printf 'APPL????' > "${CONTENTS_DIR}/PkgInfo"

if [[ -f "${ICON_SRC}" ]]; then
  cp "${ICON_SRC}" "${RESOURCES_DIR}/Anthology.icns"
elif [[ -d "${ICONSET_SRC}" ]]; then
  iconutil -c icns "${ICONSET_SRC}" -o "${RESOURCES_DIR}/Anthology.icns"
fi

if [[ -d "${FONTS_SRC}" ]]; then
  mkdir -p "${RESOURCES_DIR}/fonts"
  cp -R "${FONTS_SRC}/." "${RESOURCES_DIR}/fonts/"
fi

if [[ "${ADHOC}" -eq 1 ]]; then
  codesign --force --deep --sign - "${APP_DIR}"
  codesign --verify --deep --strict "${APP_DIR}"
  echo "bundle-macos.sh: ad-hoc signed ${APP_DIR}"
elif [[ -n "${APPLE_SIGNING_IDENTITY:-}" ]]; then
  codesign \
    --force \
    --deep \
    --options runtime \
    --timestamp \
    --entitlements "${ENTITLEMENTS}" \
    --sign "${APPLE_SIGNING_IDENTITY}" \
    "${APP_DIR}"
  codesign --verify --deep --strict --verbose=2 "${APP_DIR}"
  echo "bundle-macos.sh: signed ${APP_DIR} with ${APPLE_SIGNING_IDENTITY}"
else
  echo "bundle-macos.sh: assembled unsigned bundle at ${APP_DIR} (pass --adhoc or set APPLE_SIGNING_IDENTITY to sign)"
fi

if [[ "${NOTARIZE}" -eq 1 ]]; then
  if [[ -z "${APPLE_SIGNING_IDENTITY:-}" || -z "${APPLE_NOTARY_PROFILE:-}" ]]; then
    echo "bundle-macos.sh: --notarize requires both APPLE_SIGNING_IDENTITY and APPLE_NOTARY_PROFILE" >&2
    exit 1
  fi
  NOTARY_ZIP="${BUNDLE_ROOT}/Anthology-${VERSION}-notarize.zip"
  rm -f "${NOTARY_ZIP}"
  ditto -c -k --keepParent "${APP_DIR}" "${NOTARY_ZIP}"
  xcrun notarytool submit "${NOTARY_ZIP}" --keychain-profile "${APPLE_NOTARY_PROFILE}" --wait
  rm -f "${NOTARY_ZIP}"
  xcrun stapler staple "${APP_DIR}"
  xcrun stapler validate "${APP_DIR}"
  echo "bundle-macos.sh: notarized and stapled ${APP_DIR}"
fi

if [[ "${CREATE_DMG}" -eq 1 ]]; then
  DMG_PATH="${BUNDLE_ROOT}/Anthology-${VERSION}.dmg"
  DMG_STAGE="$(mktemp -d "${TMPDIR:-/tmp}/anthology-dmg.XXXXXX")"
  trap 'rm -rf "${DMG_STAGE}"' EXIT
  cp -R "${APP_DIR}" "${DMG_STAGE}/Anthology.app"
  ln -s /Applications "${DMG_STAGE}/Applications"
  rm -f "${DMG_PATH}"
  hdiutil create \
    -volname "Anthology" \
    -srcfolder "${DMG_STAGE}" \
    -ov \
    -format UDZO \
    "${DMG_PATH}"
  if [[ -n "${APPLE_SIGNING_IDENTITY:-}" && "${ADHOC}" -eq 0 ]]; then
    codesign --force --timestamp --sign "${APPLE_SIGNING_IDENTITY}" "${DMG_PATH}"
    if [[ "${NOTARIZE}" -eq 1 && -n "${APPLE_NOTARY_PROFILE:-}" ]]; then
      xcrun notarytool submit "${DMG_PATH}" --keychain-profile "${APPLE_NOTARY_PROFILE}" --wait
      xcrun stapler staple "${DMG_PATH}"
      xcrun stapler validate "${DMG_PATH}"
    fi
  fi
  echo "bundle-macos.sh: created ${DMG_PATH}"
fi
