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
# Conjectures associated with A295432

a(n) = (12n)!(3n)!(2n)!/((6n)!(6n)!(4n)!n!): 1, 462, 579462, 825012300, ...

*References:*
- [A295432](https://oeis.org/A295432)
-/

@[expose] public section

namespace OeisA295432

/-- A295432 (offset 0): `a(n) = (12n)! (3n)! (2n)! / ((6n)! (6n)! (4n)! n!)` (an integer). -/
def a (n : ℕ) : ℕ :=
  (12 * n).factorial * (3 * n).factorial * (2 * n).factorial /
    ((6 * n).factorial * (6 * n).factorial * (4 * n).factorial * n.factorial)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_1 : a 1 = 462 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 579462 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 825012300 := by decide +kernel

/-- Conjecture (A295432 %F line): for `n ≥ 1`, `6 (6n + 1)(12n - 1)` divides `a(n)`.
Verified for `1 ≤ n < 1500`. -/
@[category research solved, AMS 11]
theorem dvd_a (n : ℕ) (hn : 1 ≤ n) : 6 * (6 * n + 1) * (12 * n - 1) ∣ a n := by
  sorry

end OeisA295432
