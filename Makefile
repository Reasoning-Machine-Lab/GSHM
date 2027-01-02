# One entry point for Lean, the blueprint, the audit log and release archives.
# Run `make help` for the list of targets.

SHELL      := /bin/bash
BP         := blueprint
VENV       := $(BP)/.venv/bin
PORT       ?= 8000
VERSION    ?= $(shell git describe --tags --always --dirty 2>/dev/null || echo dev)
GRAPHVIZ   := $(shell brew --prefix graphviz 2>/dev/null)

# Lake: share build artifacts across projects and restore them instead of rebuilding.
export LAKE_ARTIFACT_CACHE    := 1
export LAKE_RESTORE_ARTIFACTS := 1

.PHONY: help setup lean pdf web web-main web-examples web-classical checkdecls blueprint serve watch-pdf audit archive release-check all clean

help:            ## list targets
	@grep -E '^[a-z-]+:.*## ' $(MAKEFILE_LIST) | awk -F':.*## ' '{printf "  %-14s %s\n", $$1, $$2}'

setup:           ## one-time: python env (leanblueprint) + prebuilt Mathlib
	@command -v dot >/dev/null || { echo "run: brew install graphviz pkgconf"; exit 1; }
	CFLAGS="-I$(GRAPHVIZ)/include" LDFLAGS="-L$(GRAPHVIZ)/lib" uv sync --project $(BP)
	lake exe cache get

lean:            ## build the Lean library
	lake build

pdf:             ## PDFs -> blueprint/print/{print,print_examples}.pdf
	cd $(BP)/src && latexmk -output-directory=../print print.tex print_examples.tex print_classical.tex

web: web-main web-examples web-classical  ## all three web versions + dependency graphs

web-main:        ## main blueprint -> blueprint/web/ (writes blueprint/lean_decls)
	cd $(BP)/src && ../../$(VENV)/plastex -c plastex.cfg web.tex

# plasTeX always writes blueprint/lean_decls: keep the companion's list separately.
web-examples:    ## companion (R^n, stratified groups) -> blueprint/web-examples/
	@[ -f $(BP)/lean_decls ] && mv $(BP)/lean_decls $(BP)/lean_decls.main || true
	cd $(BP)/src && ../../$(VENV)/plastex -c plastex.cfg -d ../web-examples web_examples.tex
	mv $(BP)/lean_decls $(BP)/lean_decls_examples
	@[ -f $(BP)/lean_decls.main ] && mv $(BP)/lean_decls.main $(BP)/lean_decls || true

web-classical:   ## classical GS proof -> blueprint/web-classical/
	@[ -f $(BP)/lean_decls ] && mv $(BP)/lean_decls $(BP)/lean_decls.main || true
	cd $(BP)/src && ../../$(VENV)/plastex -c plastex.cfg -d ../web-classical web_classical.tex
	mv $(BP)/lean_decls $(BP)/lean_decls_classical
	@[ -f $(BP)/lean_decls.main ] && mv $(BP)/lean_decls.main $(BP)/lean_decls || true

checkdecls: web lean  ## every \lean{...} name exists in the build
	lake exe checkdecls $(BP)/lean_decls
	lake exe checkdecls $(BP)/lean_decls_examples
	lake exe checkdecls $(BP)/lean_decls_classical

blueprint: pdf web checkdecls  ## pdf + web + checkdecls

serve:           ## browse http://localhost:$(PORT)/web/, /web-examples/, /web-classical/
	@(sleep 1 && open http://localhost:$(PORT)/web/) &
	$(VENV)/python -m http.server -d $(BP) $(PORT)

watch-pdf:       ## rebuild both PDFs on every save
	cd $(BP)/src && latexmk -pvc -output-directory=../print print.tex print_examples.tex print_classical.tex

audit: lean      ## write docs/VERIFICATION.md (axioms, sorry scan, kernel replay)
	scripts/audit.sh

archive: lean    ## dist/: source tarball + compiled .olean archive (.tar.zst)
	scripts/archive.sh $(VERSION)

release-check: blueprint audit archive  ## everything a tagged release needs
	@git diff --quiet -- docs/VERIFICATION.md || echo "docs/VERIFICATION.md changed: commit it before tagging"
	@echo "Ready. Follow the publishing steps (GitHub release, Zenodo DOI, arXiv) in the Makefile targets and scripts/archive.sh."

all: lean blueprint  ## build everything

clean:           ## remove blueprint outputs and dist/
	cd $(BP)/src && latexmk -C -output-directory=../print print.tex print_examples.tex print_classical.tex
	rm -rf $(BP)/web $(BP)/web-examples $(BP)/web-classical $(BP)/print $(BP)/lean_decls* $(BP)/src/*.paux dist
