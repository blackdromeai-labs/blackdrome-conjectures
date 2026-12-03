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
# Conjectures associated with A393858

G.f. A(x) satisfies A( x - x*A(6*x)/6 ) = x.

*References:*
- [A393858](https://oeis.org/A393858)
-/

@[expose] public section

namespace OeisA393858

open PowerSeries

/-- `HasProp A`: `A` is a power series over `ℚ` with `A(0) = 0`, `a(1) = 1`, satisfying
`A(x - x·A(6x)/6) = x` (`rescale 6` is `A(x) ↦ A(6x)`). A393858 lists its coefficients
`a(n) = [x^n] A(x)`, `n ≥ 1`. -/
def HasProp (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧
    A.subst (X - X * C (1 / 6 : ℚ) * rescale (6 : ℚ) A) = X

@[category test, AMS 11 40]
theorem coeff_one_of_hasProp (A : PowerSeries ℚ) (h : HasProp A) : coeff 1 A = 1 := h.2.1

/-- Conjecture (A393858 %C line): `a(n)` is an integer with `a(n) ≡ 1 (mod 7)` for all `n ≥ 1`.
Checked (exact rational/integer arithmetic via Lagrange inversion) for `n ≤ 160`. -/
@[category research solved, AMS 11 40]
theorem coeff_mod (A : PowerSeries ℚ) (hA : HasProp A) (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, coeff n A = z ∧ z ≡ 1 [ZMOD 7] := by
  sorry

end OeisA393858
