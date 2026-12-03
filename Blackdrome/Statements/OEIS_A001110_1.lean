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
# Conjectures associated with A001110

Square triangular numbers: a(n) = 34a(n-1) - a(n-2) + 2.

*References:*
- [A001110](https://oeis.org/A001110)
-/

@[expose] public section

namespace OeisA001110

/-- Pair `(a(n), a(n+1))` of square triangular numbers: `a(n+2) = 34 a(n+1) - a(n) + 2`. -/
def pr : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 => ((pr n).2, 34 * (pr n).2 + 2 - (pr n).1)

/-- A001110: square triangular numbers, `a(n) = 34 a(n-1) - a(n-2) + 2`, `a(0) = 0`, `a(1) = 1`. -/
def a (n : ℕ) : ℕ := (pr n).1

/-- Sum of the divisors. -/
def sigma1 (m : ℕ) : ℕ := ∑ d ∈ Nat.divisors m, d

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 36 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1225 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 41616 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1413721 := by decide +kernel

@[category test, AMS 11]
theorem sigma_a_3 : sigma1 (a 3) = 1767 := by decide +kernel

/-- Conjecture (A001110 %C line, I. N. Ianakiev, Sep 2014): for `n = 2k + 1` the term `a(n)` is deficient,
i.e. `σ(a(n)) < 2 a(n)`. (The even-index terms are divisible by 12, hence abundant.)
Checked by factoring `A001109(n)` for odd `n ≤ 129` (the entry says `k ≤ 43`). -/
@[category research solved, AMS 11]
theorem a_odd_index_deficient (k : ℕ) : sigma1 (a (2 * k + 1)) < 2 * a (2 * k + 1) := by
  sorry

end OeisA001110
