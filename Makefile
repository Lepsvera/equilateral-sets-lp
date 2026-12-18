# Run from the repository root. Keep memory-heavy kernel replays sequential.
.NOTPARALLEL:
.PHONY: check build cache replay external verify paper

export LEAN_NUM_THREADS ?= 2
SOURCE_DATE_EPOCH ?= 1797465600

check: build
	lake env lean scripts/Audit.lean

build:
	lake build

cache:
	lake exe cache get

replay: check
	LEAN_NUM_THREADS=1 lake env leanchecker -v Equilateral FixedPointTheorems

external: check
	sh scripts/check-export.sh

verify: replay external

paper:
	mkdir -p tmp/pdfs output/pdf
	SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=1 \
	  latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
	  -outdir=tmp/pdfs paper/equilateral.tex
	cp tmp/pdfs/equilateral.pdf output/pdf/equilateral.pdf
