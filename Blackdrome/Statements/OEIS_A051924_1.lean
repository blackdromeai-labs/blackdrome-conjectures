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
# Conjectures associated with A051924

A051924: a(n) = binomial(2n,n) - binomial(2n-2,n-1): 1, 4, 14, 50, 182, 672, ...

*References:*
- [A051924](https://oeis.org/A051924)
-/

@[expose] public section

namespace OeisA051924

/-- A051924: `a n = C(2n,n) - C(2n-2,n-1)` (offset 1). -/
def a (n : ℕ) : ℕ := (2 * n).choose n - (2 * n - 2).choose (n - 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 50 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 182 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 672 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2508 := by decide +kernel

/-- Conjecture (Gary Detlefs, A051924 %C line, Feb 19 2013): for `n >= 1`, `a(n) mod n^2 = n + 2` if and only if `n` is an odd prime.
Checked for `n < 2500`. -/
@[category research solved, AMS 11]
theorem mod_sq_iff (n : ℕ) (hn : 1 ≤ n) :
    a n % n ^ 2 = n + 2 ↔ n.Prime ∧ Odd n := by
  sorry

end OeisA051924
