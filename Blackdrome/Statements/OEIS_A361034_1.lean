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
# Conjectures associated with A361034

a(n) = 2520*(4*n)!/(n!*(n+2)!^3): 315, 280, 3675, 116424, ...

*References:*
- [A361034](https://oeis.org/A361034)
-/

@[expose] public section

namespace OeisA361034

/-- A361034: `a(n) = 2520*(4n)!/(n!*(n+2)!^3)` (an integer). -/
def a (n : ℕ) : ℕ := 2520 * (4 * n).factorial / (n.factorial * (n + 2).factorial ^ 3)

@[category test, AMS 11]
theorem a_0 : a 0 = 315 := by decide +kernel
@[category test, AMS 11]
theorem a_1 : a 1 = 280 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 3675 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 116424 := by decide +kernel

/-- Conjecture (A361034, comment): `a(n)` is odd iff `n = 2^k - 2` for some `k`
(checked for `n < 600`). Stated as `n + 2 = 2^k`. -/
@[category research solved, AMS 11]
theorem odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k, n + 2 = 2 ^ k := by
  sorry

end OeisA361034
