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
# Conjectures associated with A397356

G.f. satisfies: [x^n] 1/A(x)^(n^2) = [x^n] 1/A(x)^(n^2-1) for n > 1 with A(0) = A'(0) = 1.

*References:*
- [A397356](https://oeis.org/A397356)
-/

@[expose] public section

namespace OeisA397356

/-- Coefficient `[x^d] B(x)^e` for the integer exponent `e` (possibly negative) and the coefficient list `B` with
`B[0] = 1` (Miller recurrence; every division is exact in `ℤ`). -/
def powCoeffZ (B : List ℤ) (e : ℤ) (d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(n-1)]` (`n ≥ 2`) append `a(n)`: the equation is `[x^n] A^(-n^2) = [x^n] A^(-(n^2-1))`;
`a(n)` enters the left side as `-n^2 a(n)` and the right side as `-(n^2-1) a(n)`, so with `a(n)` temporarily `0`,
`a(n) = r₁ - r₂` where `r₁`, `r₂` are the two coefficients. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let A := L ++ [0]
  L ++ [powCoeffZ A (-((n : ℤ) ^ 2)) n - powCoeffZ A (-((n : ℤ) ^ 2 - 1)) n]

/-- A397356: the power series with `a(0) = a(1) = 1` and the stated coefficient condition. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 27 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 304 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5000 := by decide +kernel

/-- Conjecture (A397356, Paul D. Hanna): `a(n)` is odd iff `n + 1` is a power of 2 (%C line). Checked exactly for `n ≤ 140`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

/-- Second conjecture (A397356 %C line): `a(n)` is not divisible by `3` iff `2 (n + 1)` is a sum of two powers of `3`
(A055235). Checked exactly for `n ≤ 140`. -/
@[category research solved, AMS 11]
theorem a_not_dvd_three_iff (n : ℕ) :
    ¬ (3 : ℤ) ∣ a n ↔ ∃ i j : ℕ, 2 * (n + 1) = 3 ^ i + 3 ^ j := by
  sorry

end OeisA397356
