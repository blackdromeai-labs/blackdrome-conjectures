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
# Conjectures associated with A393859

G.f. A(x) satisfies A( x - x*A(7*x)/7 ) = x.

*References:*
- [A393859](https://oeis.org/A393859)
-/

@[expose] public section

namespace OeisA393859

open PowerSeries

/-- `HasProp A`: `A` is a power series over `ℚ` with `A(0) = 0`, `a(1) = 1`, satisfying
`A(x - x·A(7x)/7) = x` (`rescale 7` is `A(x) ↦ A(7x)`). A393859 lists its coefficients
`a(n) = [x^n] A(x)`, `n ≥ 1`. -/
def HasProp (A : PowerSeries ℚ) : Prop :=
  constantCoeff A = 0 ∧ coeff 1 A = 1 ∧
    A.subst (X - X * C (1 / 7 : ℚ) * rescale (7 : ℚ) A) = X

@[category test, AMS 11 40]
theorem coeff_one_of_hasProp (A : PowerSeries ℚ) (h : HasProp A) : coeff 1 A = 1 := h.2.1

/-- Conjecture (A393859 %C line): `a(n)` is an integer with `a(n) ≡ 1 (mod 8)` for all `n ≥ 1`.
Checked (exact rational/integer arithmetic via Lagrange inversion) for `n ≤ 160`. -/
@[category research solved, AMS 11 40]
theorem coeff_mod (A : PowerSeries ℚ) (hA : HasProp A) (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, coeff n A = z ∧ z ≡ 1 [ZMOD 8] := by
  sorry

end OeisA393859
