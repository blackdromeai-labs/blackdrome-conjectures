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
# Conjectures associated with A389472

G.f. satisfies A(x) = A(x^2 + x^3)/x^2 - 1.

*References:*
- [A389472](https://oeis.org/A389472)
-/

@[expose] public section

namespace OeisA389472

/-- State `[a(1), …, a(m-1)]` (starting from `[a(1), a(2)] = [1, 1]`); one step appends
`a(m) = ∑_k a(k) * binom(k, m+2-2k)` for `m ≥ 3` (coefficient of `x^(m+2)` in `A(x²+x³)`). -/
def step (L : List ℕ) : List ℕ :=
  let m := L.length + 1
  L ++ [∑ k ∈ Finset.Icc 1 ((m + 2) / 2), L.getD (k - 1) 0 * Nat.choose k (m + 2 - 2 * k)]

/-- A389472: `A(x) = A(x² + x³)/x² - 1` with `A(x) = x + x² + 2x³ + …`. (The functional equation leaves
`a(2)` free; the OEIS entry takes `a(1) = a(2) = 1`.) We set `a 0 = 0`. -/
def a (n : ℕ) : ℕ := ((step^[n]) [1, 1]).getD (n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 72 := by decide +kernel

/-- Conjecture (A389472 %C line 1): `a(2n-1)` is even for `n > 1`. Checked for `n < 750`. -/
@[category research solved, AMS 11]
theorem a_odd_index_even (n : ℕ) (hn : 1 < n) : 2 ∣ a (2 * n - 1) := by
  sorry

/-- Conjecture (A389472 %C line 2): `a(3n-1)` is divisible by 3 for `n > 1`. Checked for `n < 500`. -/
@[category research solved, AMS 11]
theorem a_three_index (n : ℕ) (hn : 1 < n) : 3 ∣ a (3 * n - 1) := by
  sorry

end OeisA389472
