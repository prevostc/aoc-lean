#!/usr/bin/env bash
# Dev Containers feature: https://containers.dev/implementors/features/
# elan and its proxies (lean, lake, …: elan itself, under another name) into /usr/local/bin, at build time, as root
# (sudo is unavailable at runtime). Not into ELAN_HOME, elan-init's default: that holds the toolchains, on a volume
# (docker-compose.yml), and a volume keeps the files it was created with, so a newer elan in the image would never
# reach it. The checksums are pinned here, not fetched beside the archive: a release swapped on GitHub fails the build
# instead of installing.
set -euo pipefail

VERSION="${VERSION:-4.5.0}"
case "$(uname -m)" in
  x86_64 | amd64) ARCH=x86_64 ;;
  aarch64 | arm64) ARCH=aarch64 ;;
  *) echo "elan feature: unsupported architecture $(uname -m)" >&2; exit 1 ;;
esac
case "${VERSION}-${ARCH}" in
  4.5.0-x86_64) SHA256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
  4.5.0-aarch64) SHA256=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
  *) echo "elan feature: no checksum for ${VERSION} on ${ARCH}: add it to install.sh" >&2; exit 1 ;;
esac
ASSET="elan-${ARCH}-unknown-linux-gnu.tar.gz"
WORK="$(mktemp -d)"
trap 'rm -rf "${WORK}"' EXIT

apt-get update
apt-get install -y --no-install-recommends ca-certificates curl
rm -rf /var/lib/apt/lists/*

curl -fsSL --connect-timeout 10 --max-time 300 --retry 3 -o "${WORK}/${ASSET}" \
  "https://github.com/leanprover/elan/releases/download/v${VERSION}/${ASSET}"
echo "${SHA256}  ${WORK}/${ASSET}" | sha256sum -c -
tar -xzf "${WORK}/${ASSET}" -C "${WORK}" elan-init

# elan-init lays out elan and every proxy it knows of; they're taken from there, so a release adding one brings it.
ELAN_HOME="${WORK}/elan" "${WORK}/elan-init" -y --default-toolchain none --no-modify-path
install -m 0755 "${WORK}/elan/bin/elan" /usr/local/bin/elan
for proxy in "${WORK}"/elan/bin/*; do
  name="$(basename "${proxy}")"
  [[ "${name}" == elan ]] || ln -sf elan "/usr/local/bin/${name}"
done

installed="$(elan --version)"
if [[ "${installed}" != "elan ${VERSION}"* ]]; then
  echo "elan feature: installed ${installed}, not ${VERSION}" >&2
  exit 1
fi
echo "${installed} installed at /usr/local/bin/elan, with $(ls "${WORK}/elan/bin" | grep -vx elan | tr '\n' ' ')"
