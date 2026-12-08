#!/usr/bin/env bash
# check-agda.sh — Type-check the foundation and all chapter*/Agda/ directories.
#
# The code is standalone: it needs the Agda compiler and nothing else. Agda is
# run with an empty library list and without the user's default libraries, so
# nothing installed in ~/.agda can be picked up (and ~/.agda is never modified).
#
# Each chapter's Agda/ directory is treated as an isolated root so that
# module names like Ch2.* in chapter-2 and chapter+2 don't collide.
#
# Usage:
#   bash check-agda.sh              # check the foundation and all chapters
#   bash check-agda.sh foundation   # check only the foundation
#   bash check-agda.sh chapter+6    # check a specific chapter
#   bash check-agda.sh --list       # list files that would be checked

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
AGDA="${AGDA:-agda}"

# An empty library list: the only code in scope is what is in this repository.
NO_LIBRARIES="$(mktemp)"
trap 'rm -f "$NO_LIBRARIES"' EXIT

# Colours
RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[1;33m'
CYAN='\033[0;36m'
BOLD='\033[1m'
RESET='\033[0m'

pass=0
fail=0
skip=0
declare -a failed_files=()

usage() {
  echo "Usage: $0 [--list] [chapter-dir ...]"
  echo "  --list         Print files to be checked without running Agda"
  echo "  chapter-dir    One or more chapter directories (e.g. chapter+6), or 'foundation'"
  echo ""
  echo "If none are given, the foundation and all chapter*/Agda/ roots are checked."
}

list_only=false
chapter_filter=()

for arg in "$@"; do
  case "$arg" in
    --list) list_only=true ;;
    --help|-h) usage; exit 0 ;;
    foundation|chapter*) chapter_filter+=("$arg") ;;
    *) echo "Unknown argument: $arg"; usage; exit 1 ;;
  esac
done

# Collect Agda roots to check
agda_roots=()
if [[ ${#chapter_filter[@]} -gt 0 ]]; then
  for ch in "${chapter_filter[@]}"; do
    root="$REPO_ROOT/$ch/Agda"
    [[ "$ch" == foundation ]] && root="$REPO_ROOT/foundation"
    if [[ -d "$root" ]]; then
      agda_roots+=("$root")
    else
      echo -e "${YELLOW}Warning:${RESET} No Agda/ directory found in $ch"
    fi
  done
else
  agda_roots+=("$REPO_ROOT/foundation")
  while IFS= read -r -d '' root; do
    agda_roots+=("$root")
  done < <(find "$REPO_ROOT" -maxdepth 3 -type d -name "Agda" -path "*/chapter*/Agda" -print0 | sort -z)
fi

if [[ ${#agda_roots[@]} -eq 0 ]]; then
  echo "No Agda directories found."
  exit 0
fi

check_file() {
  local agda_root="$1"
  local file="$2"
  local rel_path="${file#"$REPO_ROOT"/}"

  if $list_only; then
    echo "  $rel_path"
    return
  fi

  printf "  ${CYAN}%-60s${RESET} " "$rel_path"

  # Files that use --type-in-type are intentionally unsafe (e.g. GirardsParadox).
  # The --safe flag in veb.agda-lib is incompatible with --type-in-type, so
  # these files are checked with --no-libraries, which ignores veb.agda-lib.
  # We detect this via the OPTIONS pragma at the start of a line (not mere
  # mentions in prose or comments — those are embedded in other text).
  local use_library=true
  if grep -qE '^[[:space:]]*\{-# OPTIONS[^#]*--type-in-type' "$file" 2>/dev/null; then
    use_library=false
  fi

  # Run agda from the chapter's Agda/ root so module resolution is correct.
  # Each Agda/ directory has a veb.agda-lib file with
  # "include: . ../../foundation" — Agda auto-discovers it.
  local output
  local agda_cmd
  if $use_library; then
    agda_cmd=("$AGDA" --library-file="$NO_LIBRARIES" --no-default-libraries "$file")
  else
    agda_cmd=("$AGDA" --no-libraries "$file")
  fi

  if output=$(cd "$agda_root" && "${agda_cmd[@]}" 2>&1); then
    echo -e "${GREEN}OK${RESET}"
    ((pass++)) || true
  else
    echo -e "${RED}FAIL${RESET}"
    ((fail++)) || true
    failed_files+=("$rel_path")
    # Indent the error output
    echo "$output" | sed 's/^/    /' >&2
  fi
}

echo -e "${BOLD}BMV Agda Type-Checker${RESET}"
echo -e "Agda: $($AGDA --version 2>/dev/null || echo 'not found')"
echo ""

for agda_root in "${agda_roots[@]}"; do
  chapter_dir="$(dirname "$agda_root")"
  chapter_name="$(basename "$chapter_dir")"
  [[ "$agda_root" == "$REPO_ROOT/foundation" ]] && chapter_name="foundation"

  echo -e "${BOLD}── $chapter_name${RESET}  ($agda_root)"

  # Find all .agda and .lagda.md files; check challenge files before top-level
  # narrative (lagda.md imports the challenge files, so order matters).
  challenge_files=()
  narrative_files=()
  while IFS= read -r -d '' f; do
    if [[ "$f" == *.lagda.md ]]; then
      narrative_files+=("$f")
    else
      challenge_files+=("$f")
    fi
  done < <(find "$agda_root" -type f \( -name "*.agda" -o -name "*.lagda.md" \) -print0 | sort -z)

  if [[ ${#challenge_files[@]} -eq 0 && ${#narrative_files[@]} -eq 0 ]]; then
    echo -e "  ${YELLOW}(no Agda files found)${RESET}"
    ((skip++)) || true
    echo ""
    continue
  fi

  for f in "${challenge_files[@]}"; do
    check_file "$agda_root" "$f"
  done
  for f in "${narrative_files[@]}"; do
    check_file "$agda_root" "$f"
  done

  echo ""
done

if $list_only; then
  exit 0
fi

# Summary
echo -e "${BOLD}Results:${RESET}  ${GREEN}$pass passed${RESET}  ${RED}$fail failed${RESET}  ${YELLOW}$skip skipped${RESET}"

if [[ ${#failed_files[@]} -gt 0 ]]; then
  echo ""
  echo -e "${RED}${BOLD}Failed files:${RESET}"
  for f in "${failed_files[@]}"; do
    echo "  $f"
  done
  exit 1
fi
