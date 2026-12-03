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
# Conjectures associated with A380558

G.f. A(x) satisfies A(x - A(x)) = x^2/(1 - x^2).

*References:*
- [A380558](https://oeis.org/A380558)
-/

@[expose] public section

namespace OeisA380558

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Given `L = [a(0), …, a(n-1)]` (with `a(0) = a(1) = 0`), append `a(n)` determined by comparing the
coefficients of `x^n` in `A(x - A(x)) = x²/(1-x²)`:
`a(n) = [n even] - ∑_{k=2}^{n-1} a(k) [x^n] (x - A(x))^k`. -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  let u : List ℤ := (List.range (n + 1)).map fun i => (if i = 1 then 1 else 0) - L.getD i 0
  L ++ [(if n % 2 = 0 then 1 else 0) -
    ∑ k ∈ Finset.Ico 2 n, L.getD k 0 * ((List.range k).foldl (fun P _ => mulT n P u) [1]).getD n 0]

/-- A380558: the power series `A(x) = ∑_{n ≥ 2} a(n) x^n` with `A(x - A(x)) = x²/(1 - x²)`
(`a(0) = a(1) = 0`). -/
def a (n : ℕ) : ℤ := ((step^[n]) [0]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 62 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 469 := by decide +kernel

/-- `m` is `1`, or its binary expansion has at least two digits and begins with `11`
(i.e. does not begin with `10`): `3 * 2 ^ (⌊log₂ m⌋ - 1) ≤ m`. -/
def noTen (m : ℕ) : Prop := m = 1 ∨ (2 ≤ m ∧ 3 * 2 ^ (Nat.log 2 m - 1) ≤ m)

/-- Conjecture (A380558 %C line): `a(n)` is odd iff `n = 2m` where `m ≥ 1` has a binary expansion that does
not begin with `10` (`n = 2·A004760(k)`, `k > 1`). Checked exactly for `n ≤ 700`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 2 ≤ n) : a n % 2 = 1 ↔ (2 ∣ n ∧ noTen (n / 2)) := by
  sorry

end OeisA380558
