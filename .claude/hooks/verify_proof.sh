#!/usr/bin/env bash
# PostToolUse hook: checks the project after every edit of a Lean file outside Scratch/.
#  1. no `sorry`, `admit`, `axiom`, `opaque`, `unsafe` in GSSpectral/
#     (`axiom` is allowed in External.lean only);
#  2. `lake build` of the edited module, then of Tests (statement lock and Tests/Verify.lean).
# `lake build`, not `lake env lean Tests/Verify.lean`: the latter loads the .olean files of the
# previous build, so it would check the proof as it was before the edit.
# Exit code 2 reports the failure to Claude. The edit itself is not undone.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"

fail() { printf '%s\n' "$@" >&2; exit 2; }

root=$(cd "${CLAUDE_PROJECT_DIR:-$(dirname "$0")/../..}" && pwd -P) || fail "verify_proof.sh: no project"
input=$(cat)
file=$(jq -er '.tool_input.file_path' <<<"$input" 2>/dev/null) ||
  fail "verify_proof.sh: could not read tool_input.file_path (is jq installed?)"
[[ $file == *.lean ]] || exit 0
[[ $file == /* ]] || file="$root/$file"
dir=$(cd "$(dirname "$file")" 2>/dev/null && pwd -P) || exit 0
rel="$dir/$(basename "$file")"
rel=${rel#"$root"/}
case $rel in
  GSSpectral.lean | GSSpectral/* | Tests/*) ;;
  *) exit 0 ;;
esac
cd "$root" || fail "verify_proof.sh: cannot enter $root"

hits=$({
  grep -rnwE 'sorry|admit|opaque|unsafe' --include='*.lean' GSSpectral GSSpectral.lean
  grep -rnw 'axiom' --include='*.lean' GSSpectral GSSpectral.lean | grep -v '^GSSpectral/External\.lean:'
} || true)
[[ -z $hits ]] || fail "FORBIDDEN KEYWORD (sorry/admit/axiom/opaque/unsafe) after editing $rel:" "$hits" \
  "Remove it. Unfinished statements belong in Scratch/ (CLAUDE.md §7)."

# Below the hook timeout of 600 s in settings.json: a hook that times out does not report failure.
limit=540
# Runs a command in its own process group and kills the whole group at the time limit.
run() {
  perl -e '
    my $t = shift; my $pid = fork // die "fork: $!";
    if (!$pid) { setpgrp(0, 0); exec @ARGV or die "exec: $!" }
    $SIG{ALRM} = sub { kill "TERM", -$pid; waitpid $pid, 0; exit 124 };
    alarm $t; waitpid $pid, 0; exit($? & 127 ? 1 : $? >> 8)' "$@"
}
for target in "$(sed 's|/|.|g; s|\.lean$||' <<<"$rel")" Tests; do
  left=$((limit - SECONDS)); ((left > 0)) || left=1
  out=$(run "$left" lake build --quiet "$target" 2>&1)
  code=$?
  ((code == 124)) && fail "TIMEOUT: \`lake build $target\` exceeded ${limit}s after editing $rel." \
    "The edit is NOT verified. Run \`lake build\` in the background before continuing."
  ((code == 0)) || fail "VERIFICATION FAILED: \`lake build $target\` after editing $rel:" "${out:0:12000}"
done
exit 0
