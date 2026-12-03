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
# Conjectures associated with A000680

a(n) = (2n)!/2^n.

*References:*
- [A000680](https://oeis.org/A000680)
-/

@[expose] public section

namespace OeisA000680

/-- `A000680`: `a(n) = (2n)! / 2^n`. -/
def a (n : ℕ) : ℕ := (2 * n).factorial / 2 ^ n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 90 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2520 := by decide +kernel

/-- Conjecture (Werner Schulte, Oct 05 2025, OEIS A000680 comments): for `n > 0`,
`a(n) + 2^n` is a multiple of `2n + 1` if and only if `2n + 1` is prime.
Checked for all `n < 3000`. -/
@[category research solved, AMS 11]
theorem a000680_dvd_iff_prime (n : ℕ) (hn : 0 < n) :
    (2 * n + 1 ∣ a n + 2 ^ n) ↔ (2 * n + 1).Prime := by
  sorry

end OeisA000680
