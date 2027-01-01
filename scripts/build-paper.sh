#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../paper"
pandoc main.md -s -t latex --pdf-engine=xelatex -o main.tex
xelatex -interaction=nonstopmode -halt-on-error main.tex
xelatex -interaction=nonstopmode -halt-on-error main.tex
