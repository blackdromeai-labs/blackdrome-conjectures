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
# Conjectures associated with A038396

A038396: Concatenate first n even numbers in reverse order: 2, 42, 642, 8642, 108642, ...

*References:*
- [A038396](https://oeis.org/A038396)
-/

@[expose] public section

namespace OeisA038396

/-- A038396: `a(n)` is the concatenation `2n, 2n-2, ..., 4, 2` in decimal (offset 1; `a 0 = 0` is the empty concatenation). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * (n + 1) * 10 ^ (Nat.digits 10 (a n)).length + a n

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 642 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 8642 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 108642 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 12108642 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1412108642 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 161412108642 := by decide +kernel

/-- Conjecture (Smarandache, A038396 %C line, Michel Marcus, Mar 03 2014): `a(n)` is never a perfect power. -/
@[category research solved, AMS 11]
theorem not_perfect_power (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) (hk : 2 ≤ k) : a n ≠ m ^ k := by
  sorry

end OeisA038396
