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
# Conjectures associated with A383377

G.f. satisfies A(x) = Sum_{n>=0} x^n * abs(1/A(x)^n), where abs(F(x)) is the series formed by the unsigned coefficients of F(x).

*References:*
- [A383377](https://oeis.org/A383377)
-/

@[expose] public section

namespace OeisA383377

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Coefficients `0..d` of `1/A` for `A` given by the coefficient list `L` with `L[0] = 1`. -/
def invT (L : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | d + 1 =>
    let I := invT L d
    I ++ [-∑ i ∈ Finset.Icc 1 (d + 1), L.getD i 0 * I.getD (d + 1 - i) 0]

/-- Given `L = [a(0), …, a(n-1)]`, append `a(n) = ∑_{m=1}^{n} |[x^(n-m)] A(x)^(-m)|`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let I := invT L (n - 1)
  L ++ [∑ m ∈ Finset.Icc 1 n, |((List.range m).foldl (fun P _ => mulT (n - m) P I) [1]).getD (n - m) 0|]

/-- A383377: `A(x) = ∑_{n ≥ 0} x^n |1/A(x)^n|` where `|F|` takes the absolute value of every coefficient;
equivalently `a(0) = 1` and `a(n) = ∑_{k=0}^{n} |[x^k] A(x)^(-(n-k))|`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 20 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 46 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 92 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 138 := by decide +kernel

/-- Conjecture (A383377 %C line): `a(n)` is even for `n > 1`. Checked exactly for `n ≤ 700`. -/
@[category research solved, AMS 11]
theorem a_even (n : ℕ) (hn : 1 < n) : 2 ∣ a n := by
  sorry

end OeisA383377
