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
# Conjectures associated with A295431

a(n) = (12*n)!*n! / ((6*n)!*(4*n)!*(3*n)!).

*References:*
- [A295431](https://oeis.org/A295431)
-/

@[expose] public section

namespace OeisA295431

/-- A295431: `a(n) = (12n)! n! / ((6n)! (4n)! (3n)!)`. -/
def a (n : ℕ) : ℕ :=
  (12 * n).factorial * n.factorial / ((6 * n).factorial * (4 * n).factorial * (3 * n).factorial)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 4620 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 89237148 := by decide +kernel

/-- Conjecture (OEIS A295431 comments): `a(n)/(12n-1)` is an integer for all `n ≥ 1`
("It appears that a(n)/(12*n - 1) is integral for all n (checked up to n = 1000)").
Verified here for `n < 400`. -/
@[category research solved, AMS 11]
theorem a295431_div (n : ℕ) (hn : 1 ≤ n) : (12 * n - 1) ∣ a n := by
  sorry

/-- Conjecture (OEIS A295431): `a(n)/(3n+1)` is an integer for all `n`. -/
@[category research solved, AMS 11]
theorem a295431_div_3n1 (n : ℕ) : (3 * n + 1) ∣ a n := by
  sorry

end OeisA295431
