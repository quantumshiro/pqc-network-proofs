SHELL := /bin/sh
NAME := pqc-network-proofs
DEST ?= ../output/pdf
LATEXMK ?= latexmk
TEXFLAGS := -lualatex -file-line-error -interaction=nonstopmode -halt-on-error -outdir=build
LEAN := lake env lean -DwarningAsError=true
FILE ?= data/star.json
export FILE
# Midnight on the manuscript date, Japan Standard Time.
export SOURCE_DATE_EPOCH ?= 1798383600
export FORCE_SOURCE_DATE := 1
.PHONY: all ja en check figures markdown proof reproduce verify archive clean dependencies browser readers
# Relative paths work even if the containing folder includes spaces.
PROOFENV = LEAN_PATH="$(CURDIR)/build$${LEAN_PATH:+:$$LEAN_PATH}"
CORE_INPUTS := $(wildcard ../NetworkPQC.lean ../lean-toolchain ../lake-manifest.json)
ifneq ($(wildcard ../NetworkPQC),)
CORE_INPUTS += $(shell find ../NetworkPQC -type f -name '*.lean')
endif

all: ja en

ja:
	@mkdir -p build "$(DEST)"
	$(LATEXMK) $(TEXFLAGS) -jobname=$(NAME)-ja main.tex
	cp build/$(NAME)-ja.pdf "$(DEST)/$(NAME)-ja.pdf"

en:
	@mkdir -p build "$(DEST)"
	$(LATEXMK) $(TEXFLAGS) -jobname=$(NAME)-en english.tex
	cp build/$(NAME)-en.pdf "$(DEST)/$(NAME)-en.pdf"

# Reading the tracked Markdown requires neither TeX nor Lean.
figures:
	python3 scripts/figures.py --write

markdown: all
	python3 scripts/markdown.py --write

readers: markdown
	node scripts/readers.cjs --write

check: all
	python3 scripts/figures.py
	python3 scripts/markdown.py
	python3 scripts/share_study.py
	python3 scripts/policy_study.py
	python3 scripts/windows_study.py
	python3 scripts/bounds_study.py
	python3 scripts/mixed_study.py
	python3 scripts/provision_study.py
	python3 scripts/probability_study.py
	python3 check.py
	python3 scripts/check_links.py

# Ordinary verification only needs the modules imported by the saved-plan
# checker. The full audit and the replays run separately under reproduce.
dependencies:
	@mkdir -p build
	cd .. && lake build NetworkPQC >&2

build/Bridge.olean: build/Policy.olean build/Windows.olean
build/Provision.olean build/Bounds.olean: build/Bridge.olean
build/Comparisons.olean: build/Provision.olean
build/Probability.olean build/ProbabilityExample.olean: build/Comparisons.olean
build/Coupling.olean: build/Probability.olean
build/Availability.olean: build/Coupling.olean build/ProbabilityExample.olean
build/Intervals.olean: build/Bounds.olean
build/Barriers.olean: build/Intervals.olean

build/%.olean: %.lean $(CORE_INPUTS) | dependencies
	cd .. && $(PROOFENV) $(LEAN) --root=paper -o paper/$@ paper/$< >&2

proof: build/Checks.olean build/Availability.olean build/Barriers.olean
	cd .. && $(PROOFENV) $(LEAN) paper/Audit.lean
	cd .. && $(PROOFENV) lake env leanchecker --verbose Checks Policy Windows Bridge Provision Comparisons Probability ProbabilityExample Coupling Availability Bounds Intervals Barriers

# FILE may be -, absolute or relative to the paper directory. Use -s for JSON output.
verify: build/Intervals.olean
	@case "$$FILE" in -|/*) plan="$$FILE" ;; *) plan="$$PWD/$$FILE" ;; esac; \
	cd .. && $(PROOFENV) $(LEAN) --run paper/CheckPlan.lean "$$plan"

browser: build/Intervals.olean
	node scripts/readers.cjs
	node scripts/check_reader.cjs
	node scripts/check_explorer.cjs
	node scripts/check_inspect.cjs
	node scripts/check_survey.cjs
	node scripts/check_probability.cjs

reproduce: proof
	python3 scripts/share_study.py --lean
	python3 scripts/policy_study.py --lean
	python3 scripts/windows_study.py --lean --compiled
	python3 scripts/bounds_study.py --lean
	python3 scripts/mixed_study.py --lean
	python3 scripts/provision_study.py --lean
	python3 scripts/probability_study.py --lean
	python3 scripts/check_plans.py

archive: check
	python3 scripts/package.py

clean:
	$(LATEXMK) -C -outdir=build -jobname=$(NAME)-ja main.tex
	$(LATEXMK) -C -outdir=build -jobname=$(NAME)-en english.tex
	rm -f build/Checks.olean build/Windows.olean build/Policy.olean build/Bridge.olean build/Provision.olean build/Comparisons.olean build/Probability.olean build/ProbabilityExample.olean build/Coupling.olean build/Availability.olean build/Bounds.olean build/Intervals.olean build/Barriers.olean build/figures-en.* build/figures-ja.*
