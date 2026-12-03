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
import Blackdrome.Statements.OEIS_A099237_1

namespace BdrA099237

theorem key (k j : ℕ) (hj0 : 0 < j) (hjk : j < 2 ^ k) :
    2 ^ k ∣ (2 ^ k * (2 ^ k - j)).choose j := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := j) (by omega)
  have hupos : 0 < u := hu.pos
  have hek : e < k := by
    by_contra h
    push Not at h
    have : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    have : 2 ^ e ≤ 2 ^ e * u := Nat.le_mul_of_pos_right _ hupos
    omega
  have hpk : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
    rw [← pow_add]; congr 1; omega
  set w := 2 ^ (k - e) - u with hw
  have hsub : 2 ^ k - 2 ^ e * u = 2 ^ e * w := by
    rw [hw, Nat.mul_sub, ← hpk]
  obtain ⟨j', hj'⟩ : ∃ j', 2 ^ e * u = j' + 1 := ⟨2 ^ e * u - 1, by omega⟩
  have hNpos : 0 < 2 ^ k * (2 ^ k - 2 ^ e * u) := by
    apply Nat.mul_pos (by positivity); omega
  obtain ⟨N', hN'⟩ : ∃ N', 2 ^ k * (2 ^ k - 2 ^ e * u) = N' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hNpos).symm⟩
  have hid := Nat.add_one_mul_choose_eq N' j'

  rw [← hN', ← hj', hsub] at hid
  set C := (2 ^ k * (2 ^ e * w)).choose (2 ^ e * u)
  have h2 : 2 ^ e * (u * C) = 2 ^ e * (2 ^ k * (w * N'.choose j')) := by
    calc 2 ^ e * (u * C) = C * (2 ^ e * u) := by ring
      _ = 2 ^ k * (2 ^ e * w) * N'.choose j' := hid.symm
      _ = 2 ^ e * (2 ^ k * (w * N'.choose j')) := by ring
  have h3 : u * C = 2 ^ k * (w * N'.choose j') := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have hcop : Nat.Coprime (2 ^ k) u :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hu)
  have hdvd : 2 ^ k ∣ u * C := ⟨_, h3⟩
  rw [hsub]
  exact hcop.dvd_of_dvd_mul_left hdvd

end BdrA099237

theorem solution : type_of% @_root_.OeisA099237.a_two_pow := by
  intro k
  unfold OeisA099237.a
  rw [Finset.sum_range_succ']
  have hd : 2 ^ k ∣ ∑ x ∈ Finset.range (2 ^ k), (2 ^ k * (2 ^ k - (x + 1))).choose (x + 1) := by
    apply Finset.dvd_sum
    intro x hx
    rw [Finset.mem_range] at hx
    rcases Nat.lt_or_ge (x + 1) (2 ^ k) with h | h
    · exact BdrA099237.key k (x + 1) (by omega) h
    · have : 2 ^ k - (x + 1) = 0 := by omega
      rw [this, Nat.mul_zero, Nat.choose_eq_zero_of_lt (by omega)]
      exact dvd_zero _
  obtain ⟨m, hm⟩ := hd
  rw [hm, Nat.sub_zero, Nat.choose_zero_right]
  unfold Nat.ModEq
  rw [Nat.mul_add_mod]
