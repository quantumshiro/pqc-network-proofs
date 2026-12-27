SHELL := /bin/sh
JOB := pqc-network-proofs-ja
DEST ?= ../output/pdf
LATEXMK ?= latexmk

.PHONY: all check proof archive clean
all:
	@mkdir -p build "$(DEST)"
	$(LATEXMK) -lualatex -file-line-error -interaction=nonstopmode -halt-on-error -outdir=build -jobname=$(JOB) main.tex
	cp build/$(JOB).pdf "$(DEST)/$(JOB).pdf"

check: all
	python3 check.py

proof:
	cd .. && lake build NetworkPQC && lake env lean -DwarningAsError=true paper/Checks.lean

archive: check
	mkdir -p ../output
	cd .. && zip -q -X -FS output/pqc-network-proofs-tex.zip \
		paper/README.md paper/Makefile paper/Checks.lean paper/check.py \
		paper/*.tex paper/*.bib paper/figures/*.tex paper/sections/*.tex \
		examples/algorithms.json examples/algorithm-results.csv \
		examples/ikev2-results.csv examples/ssh-results.csv

clean:
	$(LATEXMK) -C -outdir=build -jobname=$(JOB) main.tex
