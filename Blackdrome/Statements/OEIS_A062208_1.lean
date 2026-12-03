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
# Conjectures associated with A062208

a(n) = Sum_{m>=0} binomial(m,3)^n * 2^(-m-1): 1, 1, 63, 16081, 10681263, ...

*References:*
- [A062208](https://oeis.org/A062208)
-/

@[expose] public section

namespace OeisA062208

/-- Finite-difference form of A062208: `f n m = C(m,3)^n`, and
`a(n) = Sum_{m>=0} C(m,3)^n / 2^(m+1) = Sum_{k>=0} (Δ^k f_n)(0)` (a finite sum, `Δ^k f_n = 0` for `k > 3n`),
by Newton's series with `Sum_m C(m,k) / 2^(m+1) = 1`. -/
def aFD (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (3 * n + 1), ∑ i ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * ((i.choose 3 : ℤ) ^ n)

/-- A062208: `a(n) = Sum_{m>=0} C(m,3)^n 2^(-m-1)` (offset 0), as a real series. -/
noncomputable def a (n : ℕ) : ℝ := ∑' m : ℕ, ((m.choose 3 : ℝ) ^ n) / 2 ^ (m + 1)

@[category test, AMS 11]
theorem aFD_0 : aFD 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem aFD_1 : aFD 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem aFD_2 : aFD 2 = 63 := by decide +kernel

@[category test, AMS 11]
theorem aFD_3 : aFD 3 = 16081 := by decide +kernel

@[category test, AMS 11]
theorem aFD_4 : aFD 4 = 10681263 := by decide +kernel

/-- Conjecture (A062208 %C line): `a(2n) ≡ 3 (mod 60)` for `n ≥ 1` (and `a` is integer valued).
Checked for `n ≤ 40` via the finite-difference form. -/
@[category research solved, AMS 11]
theorem a_even (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℤ, a (2 * n) = k ∧ k % 60 = 3 := by
  sorry

/-- Conjecture (A062208 %C line): `a(2n+1) ≡ 1 (mod 60)`. -/
@[category research solved, AMS 11]
theorem a_odd (n : ℕ) : ∃ k : ℤ, a (2 * n + 1) = k ∧ k % 60 = 1 := by
  sorry

/-- Conjecture (A062208 %C line): for each `k ≥ 1`, `a(n) mod k` is eventually periodic with
period dividing `φ(k)`: here, `a(n + φ(k)) ≡ a(n) (mod k)` for all large `n`
(checked for `k ≤ 39, 60, 64, 100`, `n < 140`). -/
@[category research solved, AMS 11]
theorem a_periodic (k : ℕ) (hk : 1 ≤ k) : ∃ N : ℕ, ∀ n ≥ N, ∃ x y : ℤ,
    a (n + Nat.totient k) = x ∧ a n = y ∧ x ≡ y [ZMOD k] := by
  sorry

end OeisA062208
