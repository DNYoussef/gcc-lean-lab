#!/usr/bin/env bash
# text_only.sh EVENT REF BASE_BRANCH BASE_COMMIT - print "true" if a CI event
# changes only Markdown or the license, so the Lean jobs can be skipped.
# Print "false" for anything else, including no changes and any git error:
# when in doubt, the build runs.
case "$1 $2 $3" in
  "push refs/heads/main "*) base= ;;
  "push refs/heads/"*) base=origin/main ;;
  "pull_request "*" main") base=$4 ;;
  *) base= ;;  # tags, runs started by hand, pull requests into other branches
esac
# --no-renames lists both names of a renamed file.
files=
if [ -n "$base" ]; then
  files=$(git diff --name-only --no-renames "$base...HEAD") || files=
fi
answer=true
while IFS= read -r file; do
  case "$file" in
    *.md | LICENSE) ;;
    *) answer=false ;;
  esac
done <<< "$files"
echo "$answer"
