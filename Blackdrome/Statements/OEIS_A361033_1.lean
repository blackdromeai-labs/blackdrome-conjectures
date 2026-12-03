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
# Conjectures associated with A361033

a(n) = 3*(4*n)!/(n!*(n+1)!^3).

*References:*
- [A361033](https://oeis.org/A361033)
-/

@[expose] public section

namespace OeisA361033

/-- A361033: `a(n) = 3 (4n)! / (n! ((n+1)!)^3)`. -/
def a (n : ℕ) : ℕ := 3 * (4 * n).factorial / (n.factorial * (n + 1).factorial ^ 3)

@[category test, AMS 11]
theorem a_0 : a 0 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 280 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 17325 := by decide +kernel

/-- Conjecture (A361033 %C line): `a(n)` is odd iff `n = 2^k - 1` for some `k ≥ 0` (stated as `n + 1 = 2^k`).
Checked for `n < 4·10^6` via Legendre's formula. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : a n % 2 = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

end OeisA361033
