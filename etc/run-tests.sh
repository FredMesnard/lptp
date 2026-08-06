#!/bin/sh
#  Created: 2026
# Filename: run-tests.sh
# Abstract: Check the whole proof corpus (src/all.pl) with one Prolog system.
#
# Usage: etc/run-tests.sh swi
#        etc/run-tests.sh gprolog
#
# Set SWIPL or GPLC to name a specific binary. The script writes
# `src/system.pl' for the chosen system, as step 1 of INSTALL.md describes.

set -eu

system=${1:-}
case "$system" in
    swi|gprolog) ;;
    *) echo "usage: $0 swi|gprolog" >&2; exit 2 ;;
esac

root=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp)
err=$(mktemp)
trap 'rm -f "$out" "$err"' EXIT

# Every proof file is checked against a clean tmp directory.
rm -f "$root"/tmp/*.thm "$root"/tmp/*.tex "$root"/tmp/*.aux

sed "s|io__lptp_home('[^']*')|io__lptp_home('$root')|" \
    "$root/src/prolog/$system.pl" > "$root/src/system.pl"

# `all.pl' names one `check' per proof file; each has to report `o.k.'.
expected=$(grep -c "^:- check(" "$root/src/all.pl")

cd "$root/src"

case "$system" in
    swi)
	# --traditional: without it `[]' is not an atom and the library fails.
	"${SWIPL:-swipl}" --traditional \
	    -g "consult('init.pl')" -g "consult('all.pl')" -g halt \
	    > "$out" 2> "$err" || true
	;;
    gprolog)
	make gprolog GPLC="${GPLC:-gplc}" >/dev/null
	make allg >/dev/null
	./lptp < allg.pl > "$out" 2> "$err" || true
	;;
esac

# Put back the version-controlled files the run rewrites, so that checking
# the corpus leaves no trace: src/system.pl, which was configured above, and
# the `.thm' files a few `.pr' files write next to the sources rather than
# into tmp -- Prolog systems disagree on how to print `$(x)'.
if git -C "$root" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    git -C "$root" checkout -- '*.thm' 2>/dev/null || true
    git -C "$root" checkout -- src/system.pl 2>/dev/null || true
fi

checked=$(grep -c "LPTP-Message: .* o\.k\.$" "$out" || true)
lptp_errors=$(grep -c "LPTP-Error" "$out" || true)
uncaught=$(grep -c "uncaught exception" "$out" || true)
host_errors=$(grep -c "^ERROR\|Fatal Error" "$err" || true)

echo "=== $system ==="
echo "proof files checked : $checked / $expected"
echo "LPTP errors         : $lptp_errors"
echo "uncaught exceptions : $uncaught"
echo "host Prolog errors  : $host_errors"
echo "LPTP warnings       : $(grep -c "LPTP-Warning" "$out" || true)"

status=0
if [ "$checked" -ne "$expected" ]; then
    echo "FAIL: $((expected - checked)) proof file(s) did not report o.k." >&2
    grep -n "uncaught exception\|LPTP-Error" "$out" | head -20 >&2 || true
    status=1
fi
for n in "$lptp_errors" "$uncaught" "$host_errors"; do
    if [ "$n" -ne 0 ]; then status=1; fi
done
if [ "$status" -ne 0 ]; then
    echo "--- stderr ---" >&2
    head -30 "$err" >&2
    echo "FAILED" >&2
else
    echo "OK"
fi
exit $status
