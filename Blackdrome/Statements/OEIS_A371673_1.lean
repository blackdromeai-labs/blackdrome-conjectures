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
# Conjectures associated with A371673

Expansion of g.f. A(x) satisfying [x^(n-1)] A(x)^(n^2) = A000108(n-1) * n^n for n >= 1.

*References:*
- [A371673](https://oeis.org/A371673)
-/

@[expose] public section

namespace OeisA371673

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- `[x^d] A(x)^j` for the series with coefficient list `A`. -/
def powCoeff (d : ℕ) (A : List ℤ) (j : ℕ) : ℤ := ((List.range j).foldl (fun P _ => mulT d P A) [1]).getD d 0

/-- Given `L = [a(0), …, a(m-2)]` (`m ≥ 2`), append `a(m-1)`: with `a(m-1)` set to `0` let
`c = [x^(m-1)] A(x)^(m²)`; the defining equation `[x^(m-1)] A^(m²) = m^m binom(2m-1, m-1)/(2m-1)` gives
`a(m-1) = (m^m binom(2m-1, m-1)/(2m-1) - c) / m²`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length + 1
  let c := powCoeff (m - 1) (L ++ [0]) (m ^ 2)
  L ++ [((m : ℤ) ^ m * (Nat.choose (2 * m - 1) (m - 1) : ℤ) / (2 * m - 1 : ℕ) - c) / (m ^ 2 : ℕ)]

/-- A371673: `A(x) = ∑ a(n) x^n` with `a(0) = 1` and `[x^(n-1)] A(x)^(n²) = Catalan(n-1) * n^n` for `n ≥ 1`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 284 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 8575 := by decide +kernel

/-- `f` is a fibbinary number: its binary expansion has no two adjacent `1`s (A003714). -/
def Fibbinary (f : ℕ) : Prop := f &&& (f >>> 1) = 0

/-- Conjecture (A371673 %C line): for `n > 0`, `a(n)` is odd iff `n = 2 f + 1` for a fibbinary number `f`
(A003714). Checked exactly for `n ≤ 260`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : a n % 2 = 1 ↔ ∃ f : ℕ, Fibbinary f ∧ n = 2 * f + 1 := by
  sorry

end OeisA371673
