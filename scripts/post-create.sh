#!/usr/bin/env bash
# Run once when the devcontainer is created.
set -euo pipefail
cd "$(dirname "$0")/.."

# elan comes with the image (.devcontainer/features/elan), the toolchain into its volume (ELAN_HOME).
elan toolchain install "$(cat lean-toolchain)"
lake update
# Build every day; a broken day must not make the container creation fail.
lake build || echo "some days don't build yet (see above)"
