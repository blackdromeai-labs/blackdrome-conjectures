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
# Conjectures associated with A295460

a(n) = (30*n)!*(3*n)!*(2*n)!/((15*n)!*(10*n)!*(6*n)!*(4*n)!).

*References:*
- [A295460](https://oeis.org/A295460)
-/

@[expose] public section

namespace OeisA295460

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

/-- Conjecture (Peter Bala, Jun 13 2026, OEIS A295460 comments): for all `n ≥ 0` the quantity
`a(n/2) = (15*n)!*(3*n/2)!*(n)! / ((15*n/2)!*(5*n)!*(3*n)!*(2*n)!)`,
with fractional factorials defined by the Gamma function, is an integer. Checked numerically for `n ≤ 60`. -/
@[category research solved, AMS 11]
theorem a_div2_integer (n : ℕ) :
    ∃ z : ℤ, fact (15*(n : ℝ))*fact (3*(n : ℝ)/2)*fact ((n : ℝ)) / (fact (15*(n : ℝ)/2)*fact (5*(n : ℝ))*fact (3*(n : ℝ))*fact (2*(n : ℝ))) = z := by
  sorry

/-- Conjecture (Peter Bala, Jun 13 2026, OEIS A295460 comments): for all `n ≥ 0` the quantity
`a(n/4) = (15*n/2)!*(3*n/4)!*(n/2)! / ((15*n/4)!*(5*n/2)!*(3*n/2)!*n!)`,
with fractional factorials defined by the Gamma function, is an integer. Checked numerically for `n ≤ 60`. -/
@[category research solved, AMS 11]
theorem a_div4_integer (n : ℕ) :
    ∃ z : ℤ, fact (15*(n : ℝ)/2)*fact (3*(n : ℝ)/4)*fact ((n : ℝ)/2) / (fact (15*(n : ℝ)/4)*fact (5*(n : ℝ)/2)*fact (3*(n : ℝ)/2)*fact ((n : ℝ))) = z := by
  sorry

end OeisA295460
