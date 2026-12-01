FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04

# python3: used by `aoc` to extract the examples from the puzzle page.
RUN apt-get update \
    && apt-get install -y --no-install-recommends python3 \
    && rm -rf /var/lib/apt/lists/*

# elan (the Lean version manager). The actual toolchain is pinned by
# `lean-toolchain` and installed by scripts/post-create.sh.
USER vscode
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none --no-modify-path
ENV PATH="/home/vscode/.elan/bin:${PATH}"
