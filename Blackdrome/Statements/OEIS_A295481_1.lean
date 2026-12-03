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
# Conjectures associated with A295481

a(n) = (24*n)!*(4*n)!*(3*n)!/((12*n)!*(9*n)!*(8*n)!*(2*n)!).

*References:*
- [A295481](https://oeis.org/A295481)
-/

@[expose] public section

namespace OeisA295481

/-- The generalised factorial `x! := Γ(x + 1)` for real `x`. -/
noncomputable def fact (x : ℝ) : ℝ := Real.Gamma (x + 1)

@[category test, AMS 11]
theorem fact_zero : fact 0 = 1 := by
  simp [fact]

@[category test, AMS 11]
theorem fact_three : fact 3 = 6 := by
  have h := Real.Gamma_nat_eq_factorial 3
  unfold fact
  norm_num [Nat.factorial] at h ⊢

/-- Conjecture (Peter Bala, Jun 13 2026, OEIS A295481 comments): for all `n ≥ 0` the quantity
`a(n/2) = (12*n)!*(2*n)!*(3*n/2)! / ((6*n)!*(9*n/2)!*(4*n)!*n!)`,
with fractional factorials defined by the Gamma function, is an integer. Checked numerically for `n ≤ 60`. -/
@[category research solved, AMS 11]
theorem a_div2_integer (n : ℕ) :
    ∃ z : ℤ, fact (12*(n : ℝ))*fact (2*(n : ℝ))*fact (3*(n : ℝ)/2) / (fact (6*(n : ℝ))*fact (9*(n : ℝ)/2)*fact (4*(n : ℝ))*fact ((n : ℝ))) = z := by
  sorry

end OeisA295481
