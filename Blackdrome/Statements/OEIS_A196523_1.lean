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
# Conjectures associated with A196523

G.f. A(x) satisfies A(x) = x + x*A(A(...A(x)...)) with 4 copies of A.

*References:*
- [A196523](https://oeis.org/A196523)
-/

@[expose] public section

namespace OeisA196523

open PowerSeries

/-- `comp A k` is the `k`-fold compositional iterate `A ∘ A ∘ ⋯ ∘ A` (`k` copies; `comp A 0 = X`). -/
noncomputable def comp (A : PowerSeries ℤ) : ℕ → PowerSeries ℤ
  | 0 => X
  | k + 1 => A.subst (comp A k)

@[category test, AMS 11 40]
theorem comp_zero (A : PowerSeries ℤ) : comp A 0 = X := rfl

/-- `Spec A`: `A` has no constant term and satisfies `A(x) = x + x · A(A(⋯A(x)))` with `4` copies of `A`
inside (A196523: `1, 1, 4, 28, 262, 2944, ...`, offset 0 with `a(0) = 0`). -/
def Spec (A : PowerSeries ℤ) : Prop := constantCoeff A = 0 ∧ A = X + X * comp A 4

/-- Conjecture (A196523 %C line, Paul D. Hanna, Dec 2024): `a(n) ≡ 1 (mod 3)` for all `n ≥ 1`. -/
@[category research solved, AMS 11 40]
theorem coeff_mod (A : PowerSeries ℤ) (hA : Spec A) (n : ℕ) (hn : 1 ≤ n) :
    coeff n A ≡ 1 [ZMOD 3] := by
  sorry

end OeisA196523
