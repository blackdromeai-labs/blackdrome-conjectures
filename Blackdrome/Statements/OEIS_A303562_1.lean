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
# Conjectures associated with A303562

G.f. A(x) satisfies: 0 = [x^(n-1)] 1 / A(x)^(n^2+n-1) for n>2.

*References:*
- [A303562](https://oeis.org/A303562)
-/

@[expose] public section

namespace OeisA303562

/-- Coefficient `[x^d] B(x)^e` for the integer exponent `e` (possibly negative) and the coefficient list `B` with
`B[0] = 1` (Miller recurrence; every division is exact in `ℤ`). -/
def powCoeffZ (B : List ℤ) (e : ℤ) (d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(k-1)]` (`k ≥ 2`) append `a(k)`: the equation is `[x^k] A^(-E) = 0` with `E = k ^ 2 + 3 * k + 1`
(the equation index is `n = k + 1`); `a(k)` enters `[x^k] A^(-E)` only through `-E a(k)`, so with `a(k)` temporarily `0`
and `c` the resulting coefficient, `a(k) = c / E`. -/
def step (L : List ℤ) : List ℤ :=
  let k := L.length
  let E : ℤ := ((k ^ 2 + 3 * k + 1 : ℕ) : ℤ)
  L ++ [powCoeffZ (L ++ [0]) (-E) k / E]

/-- A303562: the power series with `a(0) = a(1) = 1` and the stated coefficient condition. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 50 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 490 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5187 := by decide +kernel

/-- Conjecture (A303562, Paul D. Hanna): `a(n)` is odd iff `n = (4^k - 1)/3` for some `k ≥ 0` (%F line). Checked exactly for `n ≤ 140`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, 3 * n + 1 = 4 ^ k := by
  sorry

end OeisA303562
