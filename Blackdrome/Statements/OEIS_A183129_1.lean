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
# Conjectures associated with A183129

G.f.: A(x) = exp( Sum_{n>=1} [Sum_{k>=0} C(n+k-1,k)^(k^2+k)*x^k]*x^n/n ).

*References:*
- [A183129](https://oeis.org/A183129)
-/

@[expose] public section

namespace OeisA183129

/-- `step l L` appends the next coefficient `c(m)` (`m = L.length`) of `A(x) = exp(Σ_{j ≥ 1} l(j) x^j)`
(rational weights `l`); the coefficients satisfy `m c(m) = Σ_{j=1}^m j l(j) c(m-j)`. -/
def step (l : ℕ → ℚ) (L : List ℚ) : List ℚ :=
  let m := L.length
  L ++ [(∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℚ) * l (j + 1) * L.getD (m - 1 - j) 0) / (m : ℚ)]

/-- `coef l n = [x^n] exp(Σ l(j) x^j)`. -/
def coef (l : ℕ → ℚ) (n : ℕ) : ℚ := ((step l)^[n] [1]).getD n 0

/-- The weights: `l m = Σ_(n + k = m, n ≥ 1) C(...)^(k ^ 2 + k) / n`, i.e. the coefficient of `x^m` in
`Σ_(n ≥ 1) (Σ_{k ≥ 0} C(n+k-1,k)^(k²+k) x^k) x^n / n`. -/
def l (m : ℕ) : ℚ := ∑ n ∈ Finset.Icc 1 m,
  (((((n + (m - n) - 1).choose (m - n)) : ℕ) : ℚ) ^ ((m - n) ^ 2 + (m - n))) / (n : ℚ)

@[category test, AMS 11]
theorem coef_0 : coef l 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem coef_1 : coef l 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem coef_2 : coef l 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem coef_3 : coef l 3 = 5 := by decide +kernel

@[category test, AMS 11]
theorem coef_4 : coef l 4 = 374 := by decide +kernel

/-- Conjecture (Paul D. Hanna, OEIS A183129): the power series `exp(Σ_(n ≥ 1) (Σ_{k ≥ 0} C(n+k-1,k)^(k²+k) x^k) x^n / n)` consists
entirely of integers. Checked for coefficient index `≤ 40` with exact rational arithmetic. -/
@[category research solved, AMS 11]
theorem coef_integer (n : ℕ) : (coef l n).den = 1 := by
  sorry

end OeisA183129
