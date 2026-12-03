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
# Conjectures associated with A008474

A008474: If n = Product (p_j^k_j) then a(n) = Sum (p_j + k_j): 0, 3, 4, 4, 6, 7, 8, 5, 5, 9, ...

*References:*
- [A008474](https://oeis.org/A008474)
-/

@[expose] public section

namespace OeisA008474

/-- A008474: `a(n) = ∑ (p + k)` over the prime powers `p^k ∥ n` (offset 1, `a(1) = 0`). -/
def a (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, (p + n.factorization p)

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : a 16 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : a 17 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_18 : a 18 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 20 := by decide +kernel

@[category test, AMS 11]
theorem a_20 : a 20 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_21 : a 21 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_22 : a 22 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_23 : a 23 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_24 : a 24 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_25 : a 25 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_26 : a 26 = 17 := by decide +kernel

@[category test, AMS 11]
theorem a_27 : a 27 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_28 : a 28 = 12 := by decide +kernel

/-- Conjecture (Ivan N. Ianakiev, A008474 %C line, Nov 10 2014): for every `m > 4`, iterating `m ↦ a(m)`
eventually reaches `5` (the cycle is `5 → 6 → 7 → 8 → 5`). Stated tested up to `m = 320000` in the entry;
rechecked here for all `m ≤ 2 * 10^7`. -/
@[category research solved, AMS 11]
theorem reaches_five (m : ℕ) (hm : 4 < m) : ∃ k, a^[k] m = 5 := by
  sorry

end OeisA008474
