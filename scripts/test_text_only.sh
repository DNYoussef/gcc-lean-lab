#!/usr/bin/env bash
# Test text_only.sh in a throwaway repository.
set -euo pipefail

SCRIPT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/text_only.sh"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cd "$TMP"
git init -q
git config user.name test
git config user.email test@example.invalid
git config core.autocrlf false
printf 'a\nb\nc\n' > Proof.lean
echo text > README.md
git add . && git commit -qm base
git branch base
git update-ref refs/remotes/origin/main base
git update-ref refs/heads/release base

PUSH=(push refs/heads/topic "" "")
EVENT=("${PUSH[@]}")

expect() {  # expect <answer> <description>, after changing files
  git add -A && git commit -qm "$2"
  got=$(bash "$SCRIPT" "${EVENT[@]}" 2>/dev/null)
  if [ "$got" != "$1" ]; then echo "TEST FAILED: $2: got $got" >&2; exit 1; fi
  echo "ok: $2"
  git reset -q --hard base
}

mkdir docs; echo x > docs/Note.md; echo x > LICENSE; expect true "Markdown and license only"
echo x >> README.md; echo x >> Proof.lean; expect false "a Lean file with Markdown"
git mv Proof.lean Proof.md; expect false "a Lean file renamed to Markdown"
git rm -q Proof.lean; expect false "a deleted Lean file"
echo x >> Proof.lean; git commit -qam code; echo x >> README.md; expect false "code in an earlier commit"
for i in $(seq 400); do echo x > "docs$i.md"; done; echo x > z.lean; expect false "one Lean file after 400 others"
if [ "$(bash "$SCRIPT" "${EVENT[@]}")" != false ]; then echo "TEST FAILED: no changes" >&2; exit 1; fi

# From here on every change is text only, and the event decides.
BASE=$(git rev-parse base)
PR=(pull_request refs/pull/1/merge)
event() {  # event <answer> <description> <event> <ref> <base branch> <base commit>
  EVENT=("${@:3}"); echo x >> README.md; expect "$1" "$2"
}
event true "a pull request into main" "${PR[@]}" main "$BASE"
event false "a pull request into another branch" "${PR[@]}" release "$BASE"
event false "a pull request with no base commit" "${PR[@]}" main ""
event false "a pull request with an unknown base commit" "${PR[@]}" main 0123456789012345678901234567890123456789
event false "a push to main" push refs/heads/main "" ""
event false "a tag" push refs/tags/v1 "" ""
event false "a run started by hand" workflow_dispatch refs/heads/topic "" ""
git update-ref -d refs/remotes/origin/main
event false "a push when main is unknown" "${PUSH[@]}"
git update-ref refs/remotes/origin/main base

# The pull request's own base decides, not the current main.
echo x >> Proof.lean; git commit -qam "main moves on"; git update-ref refs/remotes/origin/main HEAD
event false "code that main has and the pull request base lacks" "${PR[@]}" main "$BASE"
echo "Text-only tests passed."
