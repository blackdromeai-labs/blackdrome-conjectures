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
# Conjectures associated with A374571

Expansion of g.f. A(x) satisfying A(x) = A(x^2) - x*A(x^2)^2.

*References:*
- [A374571](https://oeis.org/A374571)
-/

@[expose] public section

namespace OeisA374571

/-- State `[a(0), …, a(n-1)]`; one step appends `a(n)`: `a(2m) = a(m)` and, for odd `n = 2h + 1`,
`a(n) = -∑_{i=0}^h a(i) a(h-i)`. (Coefficients of `A(x) = A(x²) - x A(x²)²`, `a(0) = 1`.) -/
def step (L : List ℤ) : List ℤ :=
  let n := L.length
  L ++ [if n % 2 = 0 then L.getD (n / 2) 0
        else -∑ i ∈ Finset.range ((n - 1) / 2 + 1), L.getD i 0 * L.getD ((n - 1) / 2 - i) 0]

/-- A374571: `A(x) = A(x²) - x A(x²)²` with `a(0) = 1`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = -6 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 0 := by decide +kernel

/-- Conjecture (A374571 %C line 1): for `n > 0`, `a(n)` is odd iff `n` is a fibbinary number
(binary expansion without two adjacent `1`s, i.e. `n &&& (n >>> 1) = 0`). Checked for `n ≤ 24000`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : a n % 2 = 1 ↔ n &&& (n >>> 1) = 0 := by
  sorry

/-- Conjecture (A374571 %C line 2): for `n > 0`, `a(n) = 0` iff `n = 11 * 2^k` or `n = 23 * 2^k`.
(Since `a(2m) = a(m)`, this says the only odd zeros are `a(11)` and `a(23)`.) Checked for `n ≤ 24000`. -/
@[category research open, AMS 11]
theorem a_eq_zero_iff (n : ℕ) (hn : 0 < n) :
    a n = 0 ↔ ∃ k : ℕ, n = 11 * 2 ^ k ∨ n = 23 * 2 ^ k := by
  sorry

end OeisA374571
