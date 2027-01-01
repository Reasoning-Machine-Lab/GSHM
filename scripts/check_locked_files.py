#!/usr/bin/env python3
"""CI check: a pull request may change locked files only with the approval label.

Usage: check_locked_files.py FILES.json LABELS.json

FILES.json is the output of `gh api --paginate --slurp repos/O/R/pulls/N/files` (a list of pages)
and LABELS.json that of `gh api repos/O/R/issues/N/labels`. Exits 1 if the check fails.

The locked files are those of `.claude/hooks/guard_spec.py`, plus the CI configuration.
`.github/workflows/locked-files.yml` runs this script from the base branch, never from the pull
request, so a pull request cannot change its own check.
"""
import json
import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".claude", "hooks"))
from guard_spec import ALWAYS_LOCKED_DIR, LOCKED_FILES  # noqa: E402

LABEL = "spec-change-approved"
LOCKED = {f.lower() for f in LOCKED_FILES} | {"scripts/check_locked_files.py"}
LOCKED_DIRS = (ALWAYS_LOCKED_DIR + "/", ".github/")
GITHUB_FILE_LIMIT = 3000  # the API returns at most this many files


def is_locked(path):
    path = path.lower()
    return path in LOCKED or path.startswith(LOCKED_DIRS)


def main():
    with open(sys.argv[1]) as f:
        files = [entry for page in json.load(f) for entry in page]
    with open(sys.argv[2]) as f:
        labels = {label["name"] for label in json.load(f)}

    if not files or len(files) >= GITHUB_FILE_LIMIT:
        sys.exit(f"FAIL: GitHub returned {len(files)} changed files, so the list may be incomplete.")

    changed = sorted({path for entry in files
                      for path in (entry["filename"], entry.get("previous_filename"))
                      if path and is_locked(path)})
    if not changed:
        print(f"OK: none of the {len(files)} changed files is locked.")
        return
    print("Locked files changed by this pull request:")
    for path in changed:
        print(f"  {path}")
    if LABEL in labels:
        print(f"OK: approved with the label `{LABEL}`.")
        return
    sys.exit(f"FAIL: these files fix the statements, definitions, axioms and checks of the project.\n"
             f"If the changes are intended, review them and add the label `{LABEL}` to the pull "
             f"request. New commits remove the label.")


if __name__ == "__main__":
    main()
