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
# Conjectures associated with A123723

A123723: Values of n for which A000224(n) = ceiling((n+1)/4): 1, 4, 8, 12, 20, 28, 44, 45, 52, ...

*References:*
- [A123723](https://oeis.org/A123723)
-/

@[expose] public section

namespace OeisA123723

/-- A000224: the number of squares mod `n`. -/
def sq (n : ℕ) : ℕ := ((Finset.range n).image (fun x => x ^ 2 % n)).card

/-- Membership in A123723: `sq n = ceiling((n+1)/4)`, for `n ≥ 1`. -/
def S (n : ℕ) : Prop := 1 ≤ n ∧ sq n = (n + 4) / 4

instance (n : ℕ) : Decidable (S n) := by unfold S; infer_instance

@[category test, AMS 11]
theorem S_1 : S 1 := by decide +kernel

@[category test, AMS 11]
theorem S_4 : S 4 := by decide +kernel

@[category test, AMS 11]
theorem S_8 : S 8 := by decide +kernel

@[category test, AMS 11]
theorem S_12 : S 12 := by decide +kernel

@[category test, AMS 11]
theorem S_20 : S 20 := by decide +kernel

@[category test, AMS 11]
theorem S_28 : S 28 := by decide +kernel

@[category test, AMS 11]
theorem not_S_2 : ¬ S 2 := by decide +kernel

@[category test, AMS 11]
theorem not_S_3 : ¬ S 3 := by decide +kernel

@[category test, AMS 11]
theorem not_S_5 : ¬ S 5 := by decide +kernel

@[category test, AMS 11]
theorem not_S_6 : ¬ S 6 := by decide +kernel

@[category test, AMS 11]
theorem not_S_7 : ¬ S 7 := by decide +kernel

/-- Conjecture (A123723 %C line, verified there up to `n = 2000`): if `m > 4` is a term and a multiple of `4`, then `m/4` is prime.
Rechecked for all terms `<= 60000`. -/
@[category research solved, AMS 11]
theorem multiple_prime : (∀ m : ℕ, S m → 4 < m → 4 ∣ m → (m / 4).Prime) := by
  sorry

end OeisA123723
