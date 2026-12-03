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
# Conjectures associated with A390100

Numbers k with exactly 3 coincident (repeated) values among the fractions (2*k mod m)/m for 1 <= m <= k.

*References:*
- [A390100](https://oeis.org/A390100)
-/

@[expose] public section

namespace OeisA390100

/-- The list of fractions `(2k mod m)/m` for `1 ≤ m ≤ k`. -/
def fracs (k : ℕ) : List ℚ := (List.range k).map fun i => (((2 * k) % (i + 1) : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)

/-- A390100: `k` has exactly `3` distinct values that are repeated among the fractions `(2k mod m)/m`,
`1 ≤ m ≤ k` (the value `0` counts, being repeated at `m = 1, 2` for `k ≥ 2`). -/
def InSeq (k : ℕ) : Prop := (((fracs k).toFinset).filter fun v => 2 ≤ (fracs k).count v).card = 3

instance (k : ℕ) : Decidable (InSeq k) := by unfold InSeq; infer_instance

@[category test, AMS 11]
theorem inSeq_20 : InSeq 20 := by decide +kernel

@[category test, AMS 11]
theorem inSeq_25 : InSeq 25 := by decide +kernel

@[category test, AMS 11]
theorem inSeq_28 : InSeq 28 := by decide +kernel

@[category test, AMS 11]
theorem inSeq_32 : InSeq 32 := by decide +kernel

@[category test, AMS 11]
theorem not_inSeq_14 : ¬ InSeq 14 := by decide +kernel

@[category test, AMS 11]
theorem not_inSeq_21 : ¬ InSeq 21 := by decide +kernel

/-- Conjecture (A390100 %C line): all numbers `3p` with `p` prime, `p > 7`, belong to the sequence, and
no other number greater than `52` does. Empirically verified through `10^5` in the entry. -/
@[category research solved, AMS 11]
theorem inSeq_iff (k : ℕ) (hk : 53 ≤ k) : InSeq k ↔ ∃ p, p.Prime ∧ 7 < p ∧ k = 3 * p := by
  sorry

end OeisA390100
