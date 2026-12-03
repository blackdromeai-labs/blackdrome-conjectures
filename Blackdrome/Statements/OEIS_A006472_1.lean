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
# Conjectures associated with A006472

a(n) = n!*(n-1)!/2^(n-1): 1, 1, 3, 18, 180, ...

*References:*
- [A006472](https://oeis.org/A006472)
-/

@[expose] public section

namespace OeisA006472

/-- A006472: `a(n) = n! * (n-1)! / 2^(n-1)` (offset 1; the division is exact). -/
def a (n : ℕ) : ℕ := n.factorial * (n - 1).factorial / 2 ^ (n - 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 180 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2700 := by decide +kernel

/-- Conjecture (Werner Schulte, Oct 04 2020), A006472: for `n > 1`, `n` divides `2*a(n-1) + 4`
if and only if `n` is prime (checked here for `n <= 1500`). -/
@[category research solved, AMS 11]
theorem dvd_iff_prime (n : ℕ) (hn : 1 < n) : n ∣ 2 * a (n - 1) + 4 ↔ n.Prime := by
  sorry

end OeisA006472
