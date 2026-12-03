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
# Conjectures associated with A375449

Expansion of g.f. A(x) satisfying [x^n] x*A'(x) / (1 - n*A(x)) = n^(n+1) for n >= 1.

*References:*
- [A375449](https://oeis.org/A375449)
-/

@[expose] public section

namespace OeisA375449

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- `[x^d] A(x)^j` for the series with coefficient list `A`. -/
def powCoeff (d : ℕ) (A : List ℤ) (j : ℕ) : ℤ := ((List.range j).foldl (fun P _ => mulT d P A) [1]).getD d 0

/-- Given `L = [0, a(1), …, a(m-1)]`, append `a(m)`. The coefficient of `x^m` in `x A'(x) / (1 - m A(x))`
equals `m * a(m) + R`, where `R = ∑_{i=1}^{m-1} i a(i) ∑_{j ≥ 1} m^j [x^(m-i)] A(x)^j` only involves
`a(1..m-1)`; the defining equation gives `a(m) = (m^(m + 1) - R) / m`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let R : ℤ := ∑ i ∈ Finset.Ico 1 m, (i : ℤ) * L.getD i 0 *
    ∑ j ∈ Finset.Icc 1 (m - i), (m : ℤ) ^ j * powCoeff (m - i) L j
  L ++ [((m : ℤ) ^ (m + 1) - R) / m]

/-- A375449: the power series `A(x) = ∑_{n ≥ 1} a(n) x^n` with `[x^n] x A'(x) / (1 - n A(x)) = n^(n+1)` for all
`n ≥ 1` (`a 0 = 0`; the offset of the OEIS entry is 1). -/
def a (n : ℕ) : ℤ := ((step^[n]) [0]).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 114 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1230 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 17541 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 310401 := by decide +kernel

/-- Conjecture (A375449 %C line): for `n > 1`, `a(n)` is odd iff `n` is of the form `2^k - 2` or `2^k - 1`
for some `k > 1`. Checked exactly for `n ≤ 110`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 < n) :
    a n % 2 = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n = 2 ^ k - 2 ∨ n = 2 ^ k - 1) := by
  sorry

end OeisA375449
