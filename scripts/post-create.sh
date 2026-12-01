#!/usr/bin/env bash
# Run once when the devcontainer is created.
set -euo pipefail
cd "$(dirname "$0")/.."

# The elan volume is empty on first creation: reinstall elan into it if needed.
if ! command -v elan >/dev/null 2>&1; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi

elan toolchain install "$(cat lean-toolchain)"
lake update
# Build every day; a broken day must not make the container creation fail.
lake build || echo "some days don't build yet (see above)"
