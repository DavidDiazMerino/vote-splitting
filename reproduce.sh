#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
uv run --with numpy==2.5.5 --with pplpy==0.9.0 python verify.py
uv run --with numpy==2.5.5 --with pplpy==0.9.0 python low.py
uv run --with pplpy==0.9.0 python crosscheck.py
python3 examples.py
python3 extras.py
lake build
lake env lean Check.lean
lake env leanchecker --verbose Splitting
