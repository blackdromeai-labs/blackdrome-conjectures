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

public import Blackdrome.Statements.OEIS_A355414_1
import Blackdrome.Statements.OEIS_A355414_1

public theorem solution : type_of% @_root_.OeisA355414.a_prime := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have hp1 : 1 ≤ p := hp.one_lt.le
  unfold OeisA355414.a
  rw [Nat.cast_sum, Finset.sum_eq_single_of_mem p (Finset.mem_Icc.mpr ⟨hp1, le_rfl⟩)]
  · have h1 : p.factorial / p = (p - 1).factorial := by
      rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.mul_div_cancel_left _ hp.pos]
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    rw [h1, Nat.sub_self]
    push_cast [h2]
    rw [ZMod.wilsons_lemma, ZMod.pow_card]
    norm_num
  · intro k hk hkp
    rw [Finset.mem_Icc] at hk
    have hk' : k ∣ (p - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have : p ∣ p.factorial / k := by
      rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.mul_div_assoc _ hk']
      exact dvd_mul_right _ _
    rw [ZMod.natCast_eq_zero_iff]
    exact (this.mul_right _).mul_right _
