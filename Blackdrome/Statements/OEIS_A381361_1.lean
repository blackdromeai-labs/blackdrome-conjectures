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
# Conjectures associated with A381361

A381361: E.g.f. A(x) = exp(Integral |1/A(x)^2| dx): 1, 1, 3, 7, 41, 225, 1435, 11815, 108945, ...

*References:*
- [A381361](https://oeis.org/A381361)
-/

@[expose] public section

namespace OeisA381361

/-- Coefficients `[B_0, ..., B_N]` (e.g.f. coefficients) of `B = A^2`, which by formula (5) of the entry satisfies `B'' = 8 B^2` with
`B(0) = 1`, `B'(0) = 2`: `B_(n+2) = 8 Sum_(i=0..n) C(n,i) B_i B_(n-i)`. -/
def betaList (N : ℕ) : List ℤ :=
  (List.range (N - 1)).foldl (fun (l : List ℤ) (n : ℕ) =>
    l ++ [8 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * l[i]! * l[n - i]!]) [1, 2]

/-- The list `[a 0, ..., a N]` of the coefficients of `A = sqrt(B)`: `a_0 = 1`, `2 a_n = B_n - Sum_(k=1..n-1) C(n,k) a_k a_(n-k)`. -/
def aList (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun (l : List ℤ) (i : ℕ) =>
    l ++ [((betaList N)[i + 1]! - ∑ k ∈ Finset.Ico 1 (i + 1), ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2]) [1]

/-- A381361: `a(n) = n! [x^n] A(x)` where `A(x) = exp(Integral abs(1/A(x)^2) dx)`; here computed via `A^2 = B`, `B'' = 8 B^2`
(formulas (3), (5) of the entry). -/
def a (n : ℕ) : ℤ := (aList n)[n]!

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 41 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 225 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1435 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 11815 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 108945 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A381361 %C line): `a(n) == 0 (mod 5)` for all `n > 4`. Checked for `n <= 120` (work/q24.py). -/
@[category research solved, AMS 11]
theorem mod_five (n : ℕ) (hn : 4 < n) : a n ≡ 0 [ZMOD 5] := by
  sorry

/-- Conjecture (A381361 %C line): all terms are odd. Checked for `n <= 120`. -/
@[category research solved, AMS 11]
theorem odd_terms (n : ℕ) : Odd (a n) := by
  sorry

end OeisA381361
