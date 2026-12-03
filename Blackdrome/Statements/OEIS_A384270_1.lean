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
# Conjectures associated with A384270

G.f. satisfies A(x) = A(x^4 + 4*x*A(x)^4) / A(x^3 + 3*x*A(x)^3).

*References:*
- [A384270](https://oeis.org/A384270)
-/

@[expose] public section

namespace OeisA384270

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- `[x^d] ∑_{k ≤ K} A[k] U(x)^k` (composition `A(U)` truncated to `U`-degree `K`). -/
def compCoeff (d K : ℕ) (A U : List ℤ) : ℤ :=
  ∑ k ∈ Finset.range (K + 1), A.getD k 0 * ((List.range k).foldl (fun P _ => mulT d P U) [1]).getD d 0

/-- Given `L = [0, a(1), …, a(m-1)]`, append `a(m)`. With `A = L ++ [0]`, `V = x^3 + 3 x A^3`,
`U = x^4 + 4 x A^4`, the coefficient of `x^(m+3)` in `A(x) A(V) - A(U)` is `a(m) + res` (the term `a(k) U^k`
has order `4k`, and `a(m)` first enters through `A(x) · x^3`), so `a(m) = -res`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let d := m + 3
  let A : List ℤ := L ++ [0]
  let A3 := mulT d (mulT d A A) A
  let A4 := mulT d (mulT d A A) (mulT d A A)
  let V : List ℤ := (List.range (d + 1)).map fun i =>
    (if i = 3 then 1 else 0) + (if i = 0 then 0 else 3 * A3.getD (i - 1) 0)
  let U : List ℤ := (List.range (d + 1)).map fun i =>
    (if i = 4 then 1 else 0) + (if i = 0 then 0 else 4 * A4.getD (i - 1) 0)
  let LHS := mulT d A (List.range (d + 1) |>.map fun j => (∑ k ∈ Finset.range (d / 3 + 1), A.getD k 0 *
    ((List.range k).foldl (fun P _ => mulT d P V) [1]).getD j 0))
  L ++ [-(LHS.getD d 0 - compCoeff d (d / 4) A U)]

/-- A384270: the power series `A(x) = ∑_{n ≥ 1} a(n) x^n` (`a 0 = 0`, `a 1 = 1`) with
`A(x) = A(x^4 + 4 x A(x)^4) / A(x^3 + 3 x A(x)^3)`. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [0, 1]).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 21 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 130 := by decide +kernel

/-- Conjecture (A384270 %C line): `a(n)` is odd iff `n = 2^k` for some `k ≥ 0`.
Checked (mod 2, exactly) for `n ≤ 300`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA384270
