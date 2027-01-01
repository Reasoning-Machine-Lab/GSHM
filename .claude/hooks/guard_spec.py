#!/usr/bin/env python3
"""PreToolUse hook: blocks changes to the locked files of the verification harness.

Exit code 2 blocks the tool call and shows stderr to Claude; every internal error also exits 2,
because Claude Code lets the call through on any other non-zero code.

To unlock the files below for 60 minutes, the user runs `touch .claude/UNLOCK` in their own
terminal (`rm .claude/UNLOCK` locks them again). `.claude/` itself is never unlocked.

The Bash check reads the text of the command. It stops mistakes, it is not a sandbox: a script
that builds a path at run time gets past it. `git diff` and CI are the backstop.
"""
import fnmatch
import json
import os
import re
import shlex
import sys
import time

LOCKED_FILES = [
    "Tests/StatementLock.lean",
    "Tests/Verify.lean",
    "GSSpectral/Defs.lean",
    "GSSpectral/Notation.lean",
    "GSSpectral/External.lean",
    "GSSpectral/Operator/Setting.lean",
    "CLAUDE.md",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "scripts/audit.sh",
]
ALWAYS_LOCKED_DIR = ".claude"
UNLOCK_SECONDS = 3600

READ_ONLY = {"cat", "head", "tail", "grep", "egrep", "fgrep", "rg", "ls", "wc", "diff", "cmp",
             "stat", "file", "shasum", "echo", "printf", "test", "[", "jq"}
READ_ONLY_GIT = {"diff", "log", "show", "status", "add", "commit", "blame", "ls-files", "grep"}
PREFIX_WORDS = {"time", "command", "nohup", "do", "then", "else", "if", "while", "!", "{"}
REDIRECT = re.compile(r"^(&>>?|>>?|>\||>&|<>|<|<<|<<<|<&)$")

ROOT = os.path.realpath(os.environ.get("CLAUDE_PROJECT_DIR")
                        or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
HOME = os.path.expanduser("~")


def block(what):
    sys.stderr.write(
        f"BLOCKED by .claude/hooks/guard_spec.py: {what}\n"
        "Specification, verification and configuration files are locked. Edit only proof files in "
        "GSSpectral/, or drafts in Scratch/. If the change is really needed, stop, propose it to "
        "the user, and ask them to unlock (`touch .claude/UNLOCK` in their own terminal). "
        "Do not try to work around this hook.\n")
    sys.exit(2)


def locked_files():
    """The locked files right now; empty during a user-approved unlock window."""
    try:
        age = time.time() - os.stat(os.path.join(ROOT, ".claude", "UNLOCK")).st_mtime
    except FileNotFoundError:
        return LOCKED_FILES
    return [] if abs(age) < UNLOCK_SECONDS else LOCKED_FILES


def relative(path, cwd):
    """`path` relative to the project, lower case (the macOS file system ignores case)."""
    full = os.path.realpath(os.path.join(cwd, os.path.expanduser(path)))
    return os.path.relpath(full, ROOT).lower()


def is_locked(rel, locked):
    return (rel == ALWAYS_LOCKED_DIR or rel.startswith(ALWAYS_LOCKED_DIR + "/")
            or rel in (f.lower() for f in locked))


def mentions(token, locked, cwd):
    """Does this word of a command refer to a locked path?"""
    # The user's own ~/.claude (memory, plans) is not part of the project.
    text = re.sub(r"(~|\$HOME|\$\{HOME\}|" + re.escape(HOME) + r")/\.claude", "HOMECLAUDE", token)
    text = text.lower()
    if re.search(r"(^|[^\w.-])\.claude($|[^\w.-])", text):
        return True
    for f in locked:
        # The file name alone is enough, since the command may have changed directory first.
        name = re.escape(os.path.basename(f).lower())
        if re.search(r"(^|[^\w.-])" + name + r"($|[^\w.-]|\.(?!\w))", text):
            return True
    if re.search(r"[*?\[]", token) and not re.search(r"\s", token):
        rel = relative(token, cwd)
        return any(fnmatch.fnmatch(f.lower(), rel) for f in locked + [ALWAYS_LOCKED_DIR])
    return "/" in token and not re.search(r"\s", token) and is_locked(relative(token, cwd), locked)


def contains_locked(token, locked, cwd):
    """Is this path a directory above a locked file (for `rm` and `mv`)?"""
    rel = relative(token, cwd)
    if rel == ".":
        return True
    return any(f.lower().startswith(rel + "/") for f in locked)


def read_only(words):
    """Is this simple command known not to write to the files it names?"""
    prog, args = os.path.basename(words[0]), words[1:]
    if prog == "git":
        while args and args[0].startswith("-"):
            args = args[2:] if args[0] in ("-C", "-c") else args[1:]
        return (bool(args) and args[0] in READ_ONLY_GIT
                and not any(a.startswith("--output") for a in args))
    if any("$(" in a or "`" in a for a in args):
        return False
    if prog == "lake":
        return args[:1] == ["build"] or args[:2] in (["env", "lean"], ["env", "leanchecker"])
    if prog == "sed":
        return not any(re.match(r"-[a-zA-Z]*i|--in-place", a) for a in args)
    if prog == "find":
        return not any(re.match(r"-(delete|exec|ok|fprint|fls)", a) for a in args)
    return prog in READ_ONLY


def check_bash(command, cwd, locked):
    command = command.replace("\\\n", " ")
    lexer = shlex.shlex(command, posix=True, punctuation_chars=";&|<>()\n")
    lexer.whitespace = " \t\r"
    lexer.commenters = ""
    try:
        tokens = list(lexer)
    except ValueError:  # unbalanced quotes, e.g. an apostrophe inside a heredoc
        if any(mentions(w, locked, cwd) for w in command.split()):
            block("could not parse this command, and it names a locked path")
        return

    segments, words, redirect = [], [], False
    for tok in tokens:
        if REDIRECT.match(tok):
            redirect = ">" in tok
        elif tok and all(c in ";&|<>()\n" for c in tok):
            segments.append(words)
            words, redirect = [], False
        else:
            if redirect and mentions(tok, locked, cwd):
                block(f"output redirected to a locked path: {tok}")
            words.append(tok)
            redirect = False
    segments.append(words)

    any_mention = False
    for words in segments:
        while words and (words[0] in PREFIX_WORDS or re.match(r"^\w+=", words[0])):
            if mentions(words[0], locked, cwd):
                block(f"locked path in a variable assignment: {words[0]}")
            words = words[1:]
        if not words:
            continue
        prog = os.path.basename(words[0])
        if prog in ("rm", "mv") and any(
                contains_locked(a, locked, cwd) for a in words[1:] if not a.startswith("-")):
            block(f"`{prog}` on a directory that contains locked files")
        named = [w for w in words if mentions(w, locked, cwd)]
        any_mention = any_mention or bool(named)
        if prog == "xargs" and any_mention and not read_only(
                [w for w in words[1:] if not w.startswith("-")] or ["echo"]):
            block("`xargs` runs a command that may write to a locked path")
        if named and not read_only(words):
            block(f"`{prog}` may modify a locked path: {named[0][:200]}")


def main():
    data = json.load(sys.stdin)
    tool, tool_input = data["tool_name"], data["tool_input"]
    cwd = data.get("cwd") or ROOT
    locked = locked_files()
    if tool == "Bash":
        check_bash(tool_input["command"], cwd, locked)
    else:
        path = tool_input.get("file_path") or tool_input["notebook_path"]
        if is_locked(relative(path, cwd), locked):
            block(f"{tool} on a locked path: {path}")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:  # fail closed
        sys.stderr.write(f"BLOCKED: guard_spec.py failed ({type(e).__name__}: {e})\n")
        sys.exit(2)
