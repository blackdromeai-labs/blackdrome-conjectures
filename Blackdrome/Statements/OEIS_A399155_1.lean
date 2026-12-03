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
# Conjectures associated with A399155

a(n) = f(n) - g(n): f = number of steps to reach 0 by repeatedly subtracting the smallest prime factor, g = same with the largest prime factor (offset 2).

*References:*
- [A399155](https://oeis.org/A399155)
-/

@[expose] public section

namespace OeisA399155

/-- Number of steps to reach `0` from `n` by repeatedly subtracting the smallest (`largest = false`) or
the largest (`largest = true`) prime factor of the current value (for the value `1` one subtracts `1`).
`fuel` is any bound on the number of steps; `n` is enough. -/
def steps (largest : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else 1 + steps largest fuel (n - (if largest then n.primeFactorsList.getLastD 1 else n.minFac))

/-- A399155 (offset 2): `a(n) = f(n) - g(n)`, where `f(n)` is the number of steps to reach `0` by
repeatedly subtracting the smallest prime factor of the current value, and `g(n)` the number of steps
subtracting the largest prime factor. -/
def a (n : ℕ) : ℤ := (steps false n n : ℤ) - (steps true n n : ℤ)

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 4 := by decide +kernel

/-- Conjecture (A399155 %C line): `a(n) ≥ 0` for all `n ≥ 2`, i.e. subtracting the largest prime factor
never takes more steps than subtracting the smallest. Verified for `2 ≤ n ≤ 10^8`. -/
@[category research solved, AMS 11]
theorem a_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ a n := by
  sorry

end OeisA399155
