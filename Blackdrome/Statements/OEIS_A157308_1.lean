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
# Conjectures associated with A157308

G.f. A(x) = x/serreverse(x*F(x)), where F is the o.g.f. of A155585 (e.g.f. exp(x)/cosh(x)); every other coefficient vanishes.

*References:*
- [A157308](https://oeis.org/A157308)
-/

@[expose] public section

namespace OeisA157308

/-- `t(0..n)`: Taylor numbers `n! [x^n] tanh x` (from `T' = 1 - T^2`), the coefficients of the e.g.f.
`exp(x)/cosh(x) = 1 + tanh x` apart from the constant term. Returned as a list. -/
def tanhList : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let L := tanhList n
    L ++ [(if n = 0 then 1 else 0) - ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * L.getD k 0 * L.getD (n - k) 0]

/-- A155585 (o.g.f. coefficients): `exp(x)/cosh(x) = ∑ A155585(n) x^n / n!`, so `F n = n! [x^n] (1 + tanh x)`. -/
def F (n : ℕ) : ℤ := if n = 0 then 1 else (tanhList n).getD n 0

/-- Coefficients `0..d` of `1/F`. -/
def invF : ℕ → List ℤ
  | 0 => [1]
  | d + 1 =>
    let I := invF d
    I ++ [-∑ i ∈ Finset.Icc 1 (d + 1), F i * I.getD (d + 1 - i) 0]

/-- `[x^d] B(x)^e` for the coefficient list `B` with `B[0] = 1` (exact Miller recurrence). -/
def powCoeff (B : List ℤ) (e d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- `Q(x) = serreverse(x F(x)) / x`; by Lagrange inversion `[x^(n-1)] Q = (1/n) [x^(n-1)] F^(-n)`.
`qList d` lists the coefficients `[x^0] Q, …, [x^(d-1)] Q`. -/
def qList (d : ℕ) : List ℤ :=
  let I := invF d
  (List.range d).map fun j => powCoeff I (j + 1) j / ((j + 1 : ℕ) : ℤ)

/-- Coefficients `0..d` of `1/Q`. -/
def aList (d : ℕ) : List ℤ :=
  let Q := qList (d + 1)
  (List.range d).foldl (fun (A : List ℤ) (k : ℕ) =>
    A ++ [-∑ i ∈ Finset.Icc 1 (k + 1), Q.getD i 0 * A.getD (k + 1 - i) 0]) [1]

/-- A157308: `A(x) = x / serreverse(x F(x))` where `F` is the o.g.f. of A155585 (e.g.f. `exp(x)/cosh(x)`). -/
def a (n : ℕ) : ℤ := (aList n).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = -38 := by decide +kernel

/-- Conjecture (A157308 %C line, Paul D. Hanna, Mar 2009): `a(m)` is odd iff `m = 0` or `m` is a power of `2`.
Checked exactly for `m ≤ 250`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (m : ℕ) : a m % 2 = 1 ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k) := by
  sorry

end OeisA157308
