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
# Conjectures associated with A289682

Catalan numbers read modulo 16: 1, 1, 2, 5, 14, 10, 4, 13, 6, 14, 12, 2, 12, 4, 8, 13, 6, 6, 12, 6, ...

*References:*
- [A289682](https://oeis.org/A289682)
-/

@[expose] public section

namespace OeisA289682

/-- A289682 (offset 0): the Catalan number `C(n) = binom(2n, n)/(n + 1)` modulo `16`. -/
def a (n : ℕ) : ℕ := (Nat.centralBinom n / (n + 1)) % 16

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : a 16 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : a 17 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_18 : a 18 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 6 := by decide +kernel

/-- Conjecture (A289682 %C line): `a(2^n - 1) = 13` and `a(2^n) = 6` for all `n ≥ 3`.
Verified exactly for `3 ≤ n ≤ 15` (and beyond, see hint). -/
@[category research solved, AMS 11]
theorem catalan_mod_sixteen (n : ℕ) (hn : 3 ≤ n) : a (2 ^ n - 1) = 13 ∧ a (2 ^ n) = 6 := by
  sorry

end OeisA289682
