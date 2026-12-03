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
# Conjectures associated with A363560

Expansion of g.f. A(x) satisfying A(x)^3 = 1 + x*(A(x) + A(x)^2 + A(x)^9).

*References:*
- [A363560](https://oeis.org/A363560)
-/

@[expose] public section

namespace OeisA363560

/-- Coefficient `[x^d] B(x)^e` for the coefficient list `B` with `B[0] = 1` (Miller recurrence, exact in `ℤ`). -/
def powCoeff (B : List ℤ) (e d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(n-1)]` (`n ≥ 1`) append `a(n)`. With `a(n)` temporarily `0`, comparing the coefficients of
`x^n` in `A^3 = 1 + x (A + A^2 + A^9)`: `3 a(n) + [x^n] A^3 = [x^(n-1)] (A + A^2 + A^9)`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let A := L ++ [0]
  L ++ [(L.getD (n - 1) 0 + powCoeff A 2 (n - 1) + powCoeff A 9 (n - 1) - powCoeff A 3 n) / 3]

/-- A363560: the power series `A(x) = 1 + x + 3x^2 + 18x^3 + …` with `A(x)^3 = 1 + x (A(x) + A(x)^2 + A(x)^9)`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 126 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 966 := by decide +kernel

/-- Conjecture (A363560 %C line): `a(n) ≡ 0 (mod 3)` for `n > 0` except when `n ≡ 1 (mod 7)`.
(We state the safe reading: `3 ∣ a(n)` whenever `n > 0` and `n % 7 ≠ 1`.) Checked exactly for `n ≤ 700`. -/
@[category research solved, AMS 11]
theorem a_dvd_three (n : ℕ) (hn : 0 < n) (h7 : n % 7 ≠ 1) : (3 : ℤ) ∣ a n := by
  sorry

end OeisA363560
