#!/usr/bin/env bash
# Check every proof: it must compile, and `solution` may use only Lean's standard axioms.
# Run after `lake build`. Usage: scripts/verify.sh [shard-index shard-count]
set -u
cd "$(dirname "$0")/.."
i="${1:-0}"; n="${2:-1}"
ok=0; bad=0; k=0
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
for f in Blackdrome/Proofs/*.lean; do
  k=$((k + 1))
  [ $(( (k - 1) % n )) -eq "$i" ] || continue
  { cat "$f"; printf '\n#print axioms solution\n'; } > "$tmp/check.lean"
  out="$(lake env lean "$tmp/check.lean" 2>&1)"; rc=$?
  flat="$(tr '\n' ' ' <<<"$out")"
  if grep -q "does not depend on any axioms" <<<"$flat"; then
    extra=""
  else
    extra="$(sed -n 's/.*depends on axioms: *\[\([^]]*\)\].*/\1/p' <<<"$flat" | tr ',' '\n' | tr -d ' ' \
             | grep -vxE 'propext|Classical\.choice|Quot\.sound|' )"
    grep -q "depends on axioms" <<<"$flat" || extra="(no axiom report)"
  fi
  if [ "$rc" -eq 0 ] && [ -z "$extra" ]; then
    ok=$((ok + 1))
  else
    bad=$((bad + 1)); echo "FAIL $f ${extra}"; grep -m3 "error" <<<"$out"
  fi
done
echo "verified: $ok  failed: $bad"
[ "$bad" -eq 0 ]
