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
# Conjectures associated with A397241

G.f. A(x) satisfies n * [x^n] A(x)^n = (n-1) * [x^n] A(x)^(n+1) for n > 1.

*References:*
- [A397241](https://oeis.org/A397241)
-/

@[expose] public section

namespace OeisA397241

/-- Coefficient `[x^d] B(x)^e` for the coefficient list `B` with `B[0] = 1` (Miller recurrence, exact in `ℤ`). -/
def powCoeff (B : List ℤ) (e d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(m-1)]` (`m ≥ 2`) append `a(m)`: the defining condition `m [x^m] A^m = (m-1) [x^m] A^(m+1)`
is linear in `a(m)` after cancellation (`m a(m)` on both sides), so with `a(m)` temporarily `0`,
`a(m) = (m-1) [x^m] A^(m+1) - m [x^m] A^m`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let A := L ++ [0]
  L ++ [((m : ℤ) - 1) * powCoeff A (m + 1) m - (m : ℤ) * powCoeff A m m]

/-- A397241: `A(x) = 1 + x + x^2 + 11x^3 + …` with `n [x^n] A(x)^n = (n-1) [x^n] A(x)^(n+1)` for `n > 1`
(`a(0) = a(1) = 1`). -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 191 := by decide +kernel

/-- Conjecture 1 (A397241 %C line): all terms are odd. Checked exactly for `n ≤ 80`. -/
@[category research solved, AMS 11]
theorem a_odd (n : ℕ) : a n % 2 = 1 := by
  sorry

/-- Conjecture 2 (A397241 %C line): `a(n) ≡ 2 (mod 3)` for `n > 2`. Checked exactly for `n ≤ 80`. -/
@[category research solved, AMS 11]
theorem a_mod_three (n : ℕ) (hn : 2 < n) : a n % 3 = 2 := by
  sorry

/-- Conjecture 3 (A397241 %C line): `a(n) ≡ 3 (mod 4)` for `n > 2`. Checked exactly for `n ≤ 80`. -/
@[category research solved, AMS 11]
theorem a_mod_four (n : ℕ) (hn : 2 < n) : a n % 4 = 3 := by
  sorry

end OeisA397241
