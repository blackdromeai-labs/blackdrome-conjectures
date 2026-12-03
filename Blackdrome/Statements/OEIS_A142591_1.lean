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
# Conjectures associated with A142591

A142591: Composite terms in A143578: 15, 35, 95, 119, 143, 209, 287, 319, 323, 377, ...

*References:*
- [A142591](https://oeis.org/A142591)
-/

@[expose] public section

namespace OeisA142591

/-- Membership in A143578 (as in the Maple program of A142591): with `D` the divisors `d` of `n` with `d^2 <= n` and `j = max D`,
`t = j + n/j` divides `k + n/k` for every `k ∈ D`. -/
def P (n : ℕ) : Prop :=
  let D := (Nat.divisors n).filter (fun d => d * d ≤ n)
  ∀ k ∈ D, (D.sup id + n / D.sup id) ∣ (k + n / k)

instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

@[category test, AMS 11]
theorem p_15 : P 15 := by decide +kernel

@[category test, AMS 11]
theorem p_35 : P 35 := by decide +kernel

@[category test, AMS 11]
theorem p_95 : P 95 := by decide +kernel

@[category test, AMS 11]
theorem p_119 : P 119 := by decide +kernel

@[category test, AMS 11]
theorem not_p_4 : ¬ P 4 := by decide +kernel

@[category test, AMS 11]
theorem not_p_6 : ¬ P 6 := by decide +kernel

@[category test, AMS 11]
theorem not_p_8 : ¬ P 8 := by decide +kernel

@[category test, AMS 11]
theorem not_p_9 : ¬ P 9 := by decide +kernel

@[category test, AMS 11]
theorem not_p_10 : ¬ P 10 := by decide +kernel

@[category test, AMS 11]
theorem not_p_12 : ¬ P 12 := by decide +kernel

@[category test, AMS 11]
theorem not_p_14 : ¬ P 14 := by decide +kernel

@[category test, AMS 11]
theorem not_p_21 : ¬ P 21 := by decide +kernel

@[category test, AMS 11]
theorem not_p_25 : ¬ P 25 := by decide +kernel

/-- Conjecture (Mohamed Bouhamida, A142591 %C line, Aug 17 2009): the composite `n` in A143578 are exactly the semiprimes `p*q`
for which `p + q` divides `p*q + 1`. Checked for all composite `n < 300000`. -/
@[category research solved, AMS 11]
theorem composite_terms (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    P n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q ∧ (p + q) ∣ (p * q + 1) := by
  sorry

end OeisA142591
