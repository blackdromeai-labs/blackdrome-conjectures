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
# Conjectures associated with A237930

a(n) = 3^(n+1) + (3^n-1)/2: 3, 10, 31, 94, 283, 850, ...

*References:*
- [A237930](https://oeis.org/A237930)
-/

@[expose] public section

namespace OeisA237930

/-- A237930 (offset 0): `a(n) = 3^(n+1) + (3^n - 1)/2`. -/
def a (n : ℕ) : ℕ := 3 ^ (n + 1) + (3 ^ n - 1) / 2

@[category test, AMS 11]
theorem a_0 : a 0 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 31 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 94 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 283 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 850 := by decide +kernel

/-- Conjecture (A237930 comment): no term `a(n)` has a prime factor `p` with
`p ≡ 11, 13, 23, 61, 71` or `73 (mod 84)`. Checked for all primes `p < 4 * 10^5`. -/
@[category research solved, AMS 11]
theorem no_prime_factor (n p : ℕ) (hp : p.Prime)
    (h : p % 84 = 11 ∨ p % 84 = 13 ∨ p % 84 = 23 ∨ p % 84 = 61 ∨ p % 84 = 71 ∨ p % 84 = 73) :
    ¬ p ∣ a n := by
  sorry

end OeisA237930
