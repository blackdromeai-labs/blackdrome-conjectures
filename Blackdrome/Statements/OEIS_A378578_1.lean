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
# Conjectures associated with A378578

G.f. A(x) equals the series obtained by removing all factors of 3 from the coefficients in 1 + x*A(x)^3.

*References:*
- [A378578](https://oeis.org/A378578)
-/

@[expose] public section

namespace OeisA378578

/-- `rem3 fuel m`: remove all factors of `3` from `m` (`fuel ≥ m` suffices). -/
def rem3 : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if 0 < m ∧ m % 3 = 0 then rem3 f (m / 3) else m

/-- Coefficient `n` of the product of two power series given by coefficient lists. -/
def cv (x y : List ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0

/-- State `(A, A², A³)` (coefficient lists of the series truncated at `x^(n-1)`); one step appends
the coefficient of `x^n`: `a(n) = rem3 ([x^(n-1)] A³)`, from `A = rem3-coefficients of 1 + x*A³`. -/
def step (s : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ :=
  let n := s.1.length
  let a' := s.1 ++ [rem3 (s.2.2.getD (n - 1) 0) (s.2.2.getD (n - 1) 0)]
  let b' := s.2.1 ++ [cv a' a' n]
  let c' := s.2.2 ++ [cv a' b' n]
  (a', b', c')

/-- A378578: g.f. `A(x) = ∑ a(n) x^n` is the series obtained by removing all factors of `3` from the
coefficients in `1 + x*A(x)^3` (offset 0, `a(0) = 1`). -/
def a (n : ℕ) : ℕ := ((step^[n]) ([1], [1], [1])).1.getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 52 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 412 := by decide +kernel

/-- Conjecture (A378578 %C line): `a(n) ≡ binomial(3n, n)/(2n+1) (mod 2)` for all `n ≥ 0`.
Checked exactly for `n ≤ 1500`. -/
@[category research solved, AMS 11]
theorem a_mod_two (n : ℕ) : a n % 2 = (Nat.choose (3 * n) n / (2 * n + 1)) % 2 := by
  sorry

end OeisA378578
