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
# Conjectures associated with A227781

A227781: Least number of squares which add to -1 mod n: 0, 1, 2, 3, 1, 2, 2, 4, 2, 1, ...

*References:*
- [A227781](https://oeis.org/A227781)
-/

@[expose] public section

namespace OeisA227781

/-- `reach n k`: the residues mod `n` that are sums of `k` squares. -/
def reach (n : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => ((reach n k) ×ˢ (Finset.range n)).image (fun rx => (rx.1 + rx.2 ^ 2) % n)

/-- A227781: the least `k` such that a sum of `k` squares is `== -1 (mod n)` (offset 1; the search is bounded by 4,
which suffices by Lagrange's four-square theorem). -/
def a (n : ℕ) : ℕ := ((List.range 5).find? (fun k => (n - 1) % n ∈ reach n k)).getD 0

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 3 := by decide +kernel

/-- Conjecture (A227781 %C line): for `n >= 1`, `a(n) = 4` if and only if `8 | n`, and `a(n) = 3` if and only if
`n == 4 (mod 8)`. Checked for `n <= 400`. -/
@[category research solved, AMS 11]
theorem four_three (n : ℕ) (hn : 1 ≤ n) :
    (a n = 4 ↔ 8 ∣ n) ∧ (a n = 3 ↔ n % 8 = 4) := by
  sorry

end OeisA227781
