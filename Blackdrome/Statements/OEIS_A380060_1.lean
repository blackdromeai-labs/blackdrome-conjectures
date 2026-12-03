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
# Conjectures associated with A380060

A380060: G.f. A(x) = Sum_{n=-oo..oo} x^(n^2) (A(x) - x^n)^n/(1 - x^n A(x))^n: 1, 2, 4, 16, 66, 284, 1256, 5752, ...

*References:*
- [A380060](https://oeis.org/A380060)
-/

@[expose] public section

namespace OeisA380060

/-- Product of truncated series (length `L`, coefficient lists over `ℚ`). -/
def mulL (L : ℕ) (p q : List ℚ) : List ℚ :=
  (List.range L).map (fun i => ∑ j ∈ Finset.range (i + 1), p.getD j 0 * q.getD (i - j) 0)

/-- Reciprocal of a truncated series with nonzero constant term (length `L`). -/
def invL (L : ℕ) (p : List ℚ) : List ℚ :=
  (List.range (L - 1)).foldl (fun (q : List ℚ) (i : ℕ) =>
    q ++ [-(∑ k ∈ Finset.range (i + 1), p.getD (k + 1) 0 * q.getD (i - k) 0) / p.getD 0 0]) [1 / p.getD 0 0]

/-- `n`-th power of a truncated series (length `L`). -/
def powL (L : ℕ) (p : List ℚ) (n : ℕ) : List ℚ :=
  (List.range n).foldl (fun (q : List ℚ) (_ : ℕ) => mulL L q p) ((1 : ℚ) :: List.replicate (L - 1) 0)

/-- The coefficient of `x^m` in `2 Sum_(n>=1) x^(n^2) ((A - x^n)/(1 - x^n A))^n` for the truncated series `A = l` (`A_0 = 1`; entries of index `>= m`
are read as `0`). The terms `n` and `-n` of the bilateral sum in the definition coincide, since
`((A - x^(-n))/(1 - x^(-n) A))^(-n) = ((A - x^n)/(1 - x^n A))^n`, and the term `n = 0` is `1`; so `A = 1 + 2 Sum_(n>=1) ...`. -/
def rhsCoeff (l : List ℚ) (m : ℕ) : ℚ :=
  ∑ n ∈ Finset.Icc 1 m,
    if n * n ≤ m then
      2 * (powL (m + 1) (mulL (m + 1) ((List.range (m + 1)).map (fun i => l.getD i 0 - (if i = n then 1 else 0)))
        (invL (m + 1) ((List.range (m + 1)).map (fun i => (if i = 0 then 1 else 0) - (if n ≤ i then l.getD (i - n) 0 else 0))))) n).getD (m - n * n) 0
    else 0

/-- The coefficients `[A_0, ..., A_N]`, `A_0 = 1`; `A_m` depends only on `A_0, ..., A_(m-1)`. -/
def aList (N : ℕ) : List ℚ :=
  (List.range N).foldl (fun (l : List ℚ) (i : ℕ) => l ++ [rhsCoeff l (i + 1)]) [1]

/-- A380060 (the entry's terms are integers). -/
def a (n : ℕ) : ℤ := ((aList n).getD n 0).num

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 66 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 284 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1256 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A380060 %C line): for `n > 0`, `a(n) == 2 (mod 4)` if and only if `n` is a square, and `a(n)` is divisible by `4`
when `n` is not a square. Checked for `n <= 70` (work/q30c.py). -/
@[category research solved, AMS 11]
theorem mod_four (n : ℕ) (hn : 0 < n) : a n ≡ (if IsSquare n then 2 else 0) [ZMOD 4] := by
  sorry

end OeisA380060
