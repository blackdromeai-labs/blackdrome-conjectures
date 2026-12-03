/-
Copyright 2026 Blackdrome AI Labs.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Conjectures associated with A387426

Numbers k such that all nonzero fractions (2*k mod m)/m (for 1 <= m <= k) are distinct.

*References:*
- [A387426](https://oeis.org/A387426)
-/

@[expose] public section

namespace OeisA387426

/-- The list of fractions `(2k mod m)/m` for `1 ≤ m ≤ k`. -/
def fracs (k : ℕ) : List ℚ := (List.range k).map fun i => (((2 * k) % (i + 1) : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)

/-- A387426: `k` such that all nonzero fractions `(2k mod m)/m`, `1 ≤ m ≤ k`, are distinct. -/
def InSeq (k : ℕ) : Prop := ((fracs k).filter fun x => x ≠ 0).Nodup

instance (k : ℕ) : Decidable (InSeq k) := by unfold InSeq; infer_instance

@[category test, AMS 11]
theorem inSeq_13 : InSeq 13 := by decide +kernel
@[category test, AMS 11]
theorem not_inSeq_14 : ¬ InSeq 14 := by decide +kernel
@[category test, AMS 11]
theorem inSeq_24 : InSeq 24 := by decide +kernel
@[category test, AMS 11]
theorem not_inSeq_25 : ¬ InSeq 25 := by decide +kernel
@[category test, AMS 11]
theorem inSeq_29 : InSeq 29 := by decide +kernel

/-- Conjecture (A387426 %C line): every prime is in the sequence, and no composite number greater than
`24` is. Empirically verified for `k ≤ 10^6` in the entry. -/
@[category research solved, AMS 11]
theorem inSeq_iff (k : ℕ) (hk : 25 ≤ k) : InSeq k ↔ k.Prime := by
  sorry

end OeisA387426
