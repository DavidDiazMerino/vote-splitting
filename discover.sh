#!/bin/bash
set -euo pipefail
mkdir -p cert build
for r in 2 3 4 5; do
    g++ -DR="$r" -std=c++20 -O3 -fopenmp -fsanitize=undefined -fno-sanitize-recover=all search.cpp -o "build/gen$r"
    "build/gen$r" < "cells/r$r.txt" > "cert/r$r.txt"
done
