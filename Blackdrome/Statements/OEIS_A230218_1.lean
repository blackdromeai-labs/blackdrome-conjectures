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
# Conjectures associated with A230218

G.f. A(x) satisfies: [x^n] A(x)^(n^2+n+1) = 0 for n>1.

*References:*
- [A230218](https://oeis.org/A230218)
-/

@[expose] public section

namespace OeisA230218

/-- Coefficients `0..d` of `B(x)^e` for the coefficient list `B` with `B[0] = 1` (Miller recurrence, exact in `ℤ`). -/
def powCoeff (B : List ℤ) (e d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(m-1)]` (`m ≥ 2`) append `a(m)`: with `a(m)` temporarily `0`, the coefficient of `x^m`
in `A^E` is `c0`; since `a(m)` enters it only through the linear term `E * a(m)`, `a(m) = -c0 / E`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let E : ℕ := m ^ 2 + m + 1
  L ++ [-(powCoeff (L ++ [0]) E m) / (E : ℤ)]

/-- A230218: the power series `A(x) = ∑ a(n) x^n` with `a(0) = a(1) = 1` and `[x^n] A(x)^(n^2+n+1) = 0 for n > 1 (a(0)=a(1)=1)`. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -85 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 504 := by decide +kernel

/-- Conjecture (A230218, Paul D. Hanna): for `n > 0`, `a(n)` is odd iff `n` is a power of 2 (%F line). Checked exactly for `n ≤ 200`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA230218
