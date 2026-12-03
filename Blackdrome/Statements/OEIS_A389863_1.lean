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
# Conjectures associated with A389863

Numbers k with exactly two distinct repeated values among the fractions (2*k mod m)/m for 1 <= m <= k.

*References:*
- [A389863](https://oeis.org/A389863)
-/

@[expose] public section

namespace OeisA389863

/-- The list of fractions `(2k mod m)/m` for `1 ≤ m ≤ k`. -/
def fracs (k : ℕ) : List ℚ := (List.range k).map fun i => (((2 * k) % (i + 1) : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)

/-- A389863: `k` has exactly two distinct values that are repeated among the fractions `(2k mod m)/m`,
`1 ≤ m ≤ k` (the value `0` is one of them, repeated at `m = 1, 2`, `k ≥ 2`). -/
def InSeq (k : ℕ) : Prop := (((fracs k).toFinset).filter fun v => 2 ≤ (fracs k).count v).card = 2

instance (k : ℕ) : Decidable (InSeq k) := by unfold InSeq; infer_instance

@[category test, AMS 11]
theorem inSeq_14 : InSeq 14 := by decide +kernel
@[category test, AMS 11]
theorem inSeq_15 : InSeq 15 := by decide +kernel
@[category test, AMS 11]
theorem not_inSeq_17 : ¬ InSeq 17 := by decide +kernel
@[category test, AMS 11]
theorem inSeq_38 : InSeq 38 := by decide +kernel

/-- Conjecture (A389863 %C line): all numbers `2p` with `p` prime, `p > 5`, belong to the sequence, and no
other number greater than `36` does. Empirically verified for `k ≤ 10^5` in the entry. -/
@[category research solved, AMS 11]
theorem inSeq_iff (k : ℕ) (hk : 37 ≤ k) : InSeq k ↔ ∃ p, p.Prime ∧ k = 2 * p := by
  sorry

end OeisA389863
