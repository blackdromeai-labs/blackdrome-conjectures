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
# Conjectures associated with A373308

A373308: Expansion of Product_{n>=0} (1 - x^(2^n))^3: 1, -3, 0, 8, -9, 3, 8, -24, 15, ...

*References:*
- [A373308](https://oeis.org/A373308)
-/

@[expose] public section

namespace OeisA373308

/-- Coefficients of `(1 - x)^3 = 1 - 3x + 3x^2 - x^3`. -/
def c3 (j : ℕ) : ℤ := if j = 0 then 1 else if j = 1 then -3 else if j = 2 then 3 else -1

/-- `aux f n` computes `a n` using the functional equation `A(x) = (1 - x)^3 A(x^2)`, i.e.
`a(n) = Sum_(j=0..3) c3(j) * [n - j even] * a((n - j) / 2)` for `n >= 1`, with recursion depth `f` (enough when `f >= n`). -/
def aux : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | f + 1, n => if n = 0 then 1 else
      ∑ j ∈ Finset.range 4, if j ≤ n ∧ (n - j) % 2 = 0 then c3 j * aux f ((n - j) / 2) else 0

/-- A373308: expansion of `Product_(n>=0) (1 - x^(2^n))^3`, `a(n) = [x^n]`. -/
def a (n : ℕ) : ℤ := aux n n

/-- A001285 (Thue-Morse sequence on `{1, 2}`): `1 + (number of 1s in the binary expansion of n) mod 2`. -/
def tm (n : ℕ) : ℤ := 1 + ((Nat.digits 2 n).sum % 2 : ℕ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = -3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -9 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = -24 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 15 := by decide +kernel

/-- Conjecture (OEIS A373308): `a(3n) == A001285(n) (mod 3)` for `n >= 0` (checked here for `n < 350000`). -/
@[category research solved, AMS 11]
theorem a_three_mul (n : ℕ) : a (3 * n) ≡ tm n [ZMOD 3] := by
  sorry

/-- Conjecture (OEIS A373308): `a(3n+1)` and `a(3n+2)` are divisible by 3 for `n >= 0` (checked here for `n < 350000`). -/
@[category research solved, AMS 11]
theorem a_three_mul_add (n : ℕ) : (3 : ℤ) ∣ a (3 * n + 1) ∧ (3 : ℤ) ∣ a (3 * n + 2) := by
  sorry

/-- Conjecture (OEIS A373308): `a(n) = 0` iff `n = 3 m - 1` where `m >= 1` is a sum of distinct powers of 4 (A000695), i.e. `m >= 1`
has all base-4 digits in `{0, 1}` (checked here for `n <= 2^20`). -/
@[category research solved, AMS 11]
theorem a_eq_zero_iff (n : ℕ) :
    a n = 0 ↔ ∃ m : ℕ, 0 < m ∧ (∀ d ∈ Nat.digits 4 m, d ≤ 1) ∧ n + 1 = 3 * m := by
  sorry

end OeisA373308
