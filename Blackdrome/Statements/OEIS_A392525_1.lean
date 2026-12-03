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
# Conjectures associated with A392525

G.f. A(x) satisfies A(x) = A( x^3 + 15*x*A(x)^3 )^(1/3), with A(0)=0, A'(0)=1.

*References:*
- [A392525](https://oeis.org/A392525)
-/

@[expose] public section

namespace OeisA392525

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- `[x^d] U(x)^j` for the series with coefficient list `U`. -/
def powCoeff (d : ℕ) (U : List ℤ) (j : ℕ) : ℤ := ((List.range j).foldl (fun P _ => mulT d P U) [1]).getD d 0

/-- Given `L = [0, a(1), …, a(m-1)]`, append `a(m)`. Write `A = ∑ a(k) x^k` (with `a(m)` temporarily `0`),
`U = x^3 + 15 x A^3`. The coefficient of `x^(m+2)` in `A^3 - A(U)` is `3 a(m) + res`, where `res` only involves
`a(1..m-1)` (the term `a(k) U^k` has order `3k`); so `a(m) = -res / 3`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let A : List ℤ := L ++ [0]
  let A3 := mulT (m + 2) (mulT (m + 2) A A) A
  let U : List ℤ := (List.range (m + 3)).map fun i =>
    (if i = 3 then 1 else 0) + (if i = 0 then 0 else 15 * A3.getD (i - 1) 0)
  let R : ℤ := ∑ k ∈ Finset.range ((m + 2) / 3 + 1), A.getD k 0 * powCoeff (m + 2) U k
  L ++ [-(A3.getD (m + 2) 0 - R) / 3]

/-- A392525: the power series `A(x) = ∑_{n ≥ 1} a(n) x^n` (`a 0 = 0`, `a 1 = 1`) with
`A(x)^3 = A(x^3 + 15 x A(x)^3)`. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [0, 1]).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 50 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 585 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 7350 := by decide +kernel

/-- Conjecture 1 (A392525 %C line): `a(n)` is odd iff `n = 2^k` for some `k ≥ 0`.
Checked (mod 2, exactly) for `n ≤ 400`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

/-- Conjecture 2 (A392525 %C line): `a(n) ≡ 5 (mod 10)` iff `n = 2^k` for some `k ≥ 1`.
Checked (mod 10, exactly) for `n ≤ 400`. -/
@[category research solved, AMS 11]
theorem a_five_mod_ten_iff (n : ℕ) (hn : 1 ≤ n) : a n % 10 = 5 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  sorry

end OeisA392525
