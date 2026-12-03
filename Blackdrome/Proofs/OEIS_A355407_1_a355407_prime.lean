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
import Blackdrome.Statements.OEIS_A355407_1

open OeisA355407 in
theorem solution : type_of% @_root_.OeisA355407.a355407_prime := by
  intro p hp
  have := Fact.mk hp
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  have key : ((a p : ℕ) : ZMod p) = -1 := by
    unfold a
    rw [Nat.cast_sum, Finset.sum_eq_single p]
    · have hfac : p.factorial / p = (p - 1).factorial := by
        rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.mul_div_cancel_left _ hp.pos]
      rw [hfac, Nat.sub_self]
      simp only [zero_add, Nat.choose_self, mul_one, Nat.cast_mul]
      rw [ZMod.wilsons_lemma, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow,
        ZMod.pow_card]
      norm_num
    · intro k hk hkp
      rw [Finset.mem_Icc] at hk
      have hklt : k < p := lt_of_le_of_ne hk.2 hkp
      have hdiv : k ∣ (p - 1).factorial := Nat.dvd_factorial hk.1 (by omega)
      have : p.factorial / k = p * ((p - 1).factorial / k) := by
        rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.mul_div_assoc _ hdiv]
      rw [this]
      simp
    · intro h
      exact absurd (Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩) h
  push_cast
  rw [key]
  ring
