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
# Conjectures associated with A292782

a(n) = E(2n, n)/2, E the Euler polynomial: 0, 1, 63, 6306, 990550, ...

*References:*
- [A292782](https://oeis.org/A292782)
-/

@[expose] public section

namespace OeisA292782

/-- A292782: `a(n) = E(2n,n)/2` (`E` the Euler polynomial), via the entry's formula
`a(n) = (-1)^n * (1^(2n) - 2^(2n) + ... + (-1)^n (n-1)^(2n))` (offset 1). -/
def a (n : ℕ) : ℤ := (-1) ^ n * ∑ k ∈ Finset.Ico 1 n, (-1) ^ (k + 1) * (k : ℤ) ^ (2 * n)

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 63 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 6306 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 990550 := by decide +kernel

/-- Conjecture (A292782, comment): for `n ≥ 2`, `a(n)` is divisible by `n(n-1)/2`; moreover for odd `n`,
`a(n)` is divisible by `n^2 (n-1)/2` (checked here for `n ≤ 1200`). -/
@[category research solved, AMS 11]
theorem dvd_choose (n : ℕ) (hn : 2 ≤ n) : ((n * (n - 1) / 2 : ℕ) : ℤ) ∣ a n := by
  sorry

@[category research solved, AMS 11]
theorem dvd_sq_of_odd (n : ℕ) (hn : 2 ≤ n) (ho : Odd n) : ((n ^ 2 * (n - 1) / 2 : ℕ) : ℤ) ∣ a n := by
  sorry

end OeisA292782
