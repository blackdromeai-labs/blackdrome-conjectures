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
# Conjectures associated with A014865

A014865: Numbers k that divide s(k), where s(1)=1, s(j)=15*s(j-1)+j: 1, 3, 5, 7, 15, 21, 35, 49, 55, 105, ...

*References:*
- [A014865](https://oeis.org/A014865)
-/

@[expose] public section

namespace OeisA014865

/-- `s 0 = 0`, `s 1 = 1`, `s j = 15 * s (j-1) + j`. -/
def s : ℕ → ℕ
  | 0 => 0
  | j + 1 => 15 * s j + (j + 1)

/-- A014865: numbers `k >= 1` that divide `s k`: 1, 3, 5, 7, 15, 21, 35, 49, 55, 105, ... -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ k ∣ s k

@[category test, AMS 11]
theorem isTerm_1 : IsTerm 1 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_3 : IsTerm 3 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_5 : IsTerm 5 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_7 : IsTerm 7 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_15 : IsTerm 15 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_21 : IsTerm 21 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_35 : IsTerm 35 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem isTerm_49 : IsTerm 49 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_2 : ¬ IsTerm 2 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_4 : ¬ IsTerm 4 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_6 : ¬ IsTerm 6 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_9 : ¬ IsTerm 9 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_11 : ¬ IsTerm 11 := by unfold IsTerm; decide +kernel

@[category test, AMS 11]
theorem not_isTerm_13 : ¬ IsTerm 13 := by unfold IsTerm; decide +kernel

/-- Conjecture (Harvey P. Dale, A014865 %C line, Dec 04 2020): all terms are odd, all terms greater than 7 are composite,
and all terms greater than 1 are divisible by 3, 5 or 7. Checked for `k <= 400000` (119 terms). -/
@[category research solved, AMS 11]
theorem isTerm_conj (k : ℕ) (hk : IsTerm k) :
    Odd k ∧ (7 < k → ¬ k.Prime) ∧ (1 < k → 3 ∣ k ∨ 5 ∣ k ∨ 7 ∣ k) := by
  sorry

end OeisA014865
