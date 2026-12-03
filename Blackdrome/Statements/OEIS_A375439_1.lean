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
# Conjectures associated with A375439

G.f. A(x) = x + x^2 + (2*A(x)^3 + A(x^3))/3.

*References:*
- [A375439](https://oeis.org/A375439)
-/

@[expose] public section

namespace OeisA375439

/-- State `[a(0), …, a(n-1)]` (with `a(0) = 0`); one step appends `a(n)` for `n ≥ 2`, from
`3 a(n) = 3[n = 2] + 2 [x^n] A(x)^3 + [3 ∣ n] a(n/3)`. -/
def step (L : List ℕ) : List ℕ :=
  let n := L.length
  let P3 := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if 1 ≤ i ∧ 1 ≤ j ∧ i + j < n then L.getD i 0 * L.getD j 0 * L.getD (n - i - j) 0 else 0
  L ++ [((if n = 2 then 3 else 0) + 2 * P3 + (if n % 3 = 0 then L.getD (n / 3) 0 else 0)) / 3]

/-- A375439: `A(x) = x + x² + (2 A(x)³ + A(x³))/3`, `a(0) = 0`, `a(1) = 1`. -/
def a (n : ℕ) : ℕ := ((step^[n - 1]) [0, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 20 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 48 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 117 := by decide +kernel

/-- Conjecture (A375439 %C line): `a(n)` is odd iff `n` is of the form `3^k` or `2 * 3^k` (`k ≥ 0`).
Checked exactly for `n ≤ 1200`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 1 ≤ n) :
    a n % 2 = 1 ↔ ∃ k : ℕ, n = 3 ^ k ∨ n = 2 * 3 ^ k := by
  sorry

end OeisA375439
