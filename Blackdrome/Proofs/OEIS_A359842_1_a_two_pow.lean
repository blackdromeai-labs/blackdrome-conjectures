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
import Blackdrome.Statements.OEIS_A359842_1

lemma OeisA359842_key (k j : ℕ) (hk : 1 ≤ k) (hj : j ≤ 2 ^ k) :
    2 ^ (k - 1) ∣ (2 ^ k * j).choose (2 ^ k + j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Nat.choose_eq_zero_of_lt (Nat.two_pow_pos k)]
  have h := Nat.add_one_mul_choose_eq (2 ^ k * j - 1) (2 ^ k + j - 1)
  have e1 : 2 ^ k * j - 1 + 1 = 2 ^ k * j := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos k) hj0)
  have e2 : 2 ^ k + j - 1 + 1 = 2 ^ k + j := by omega
  rw [e1, e2] at h
  set C := (2 ^ k * j).choose (2 ^ k + j)
  set C' := (2 ^ k * j - 1).choose (2 ^ k + j - 1)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge j (2 ^ (t + 1)) with hlt | hge
  · obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0.ne'
    have hv : v < t + 1 := by
      have : 2 ^ v < 2 ^ (t + 1) :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ho.pos) hlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    obtain ⟨s, hs⟩ : ∃ s, t + 1 = v + s + 1 := ⟨t - v, by omega⟩
    rw [hs] at h
    have key : C * (2 ^ (s + 1) + o) = 2 ^ (v + s + 1) * o * C' := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos two_pos v)
      calc 2 ^ v * (C * (2 ^ (s + 1) + o)) = C * (2 ^ (v + s + 1) + 2 ^ v * o) := by ring
        _ = 2 ^ (v + s + 1) * (2 ^ v * o) * C' := h.symm
        _ = 2 ^ v * (2 ^ (v + s + 1) * o * C') := by ring
    have hodd : Odd (2 ^ (s + 1) + o) := (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_odd ho
    have hcop : Nat.Coprime (2 ^ (v + s + 1)) (2 ^ (s + 1) + o) :=
      (Nat.coprime_two_left.mpr hodd).pow_left _
    have hd : 2 ^ (v + s + 1) ∣ C := hcop.dvd_of_dvd_mul_right ⟨o * C', by rw [key]; ring⟩
    exact (pow_dvd_pow 2 (by omega)).trans hd
  · have hj : j = 2 ^ (t + 1) := le_antisymm hj hge
    subst hj
    refine ⟨C', ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (t + 2))
    calc C * 2 ^ (t + 2) = C * (2 ^ (t + 1) + 2 ^ (t + 1)) := by ring
      _ = 2 ^ (t + 1) * 2 ^ (t + 1) * C' := h.symm
      _ = 2 ^ t * C' * 2 ^ (t + 2) := by ring

theorem solution : type_of% @_root_.OeisA359842.a_two_pow := by
  intro k hk
  unfold OeisA359842.a
  apply (Nat.modEq_zero_iff_dvd).mpr
  apply Finset.dvd_sum
  intro j hj
  rw [Finset.mem_range] at hj
  exact OeisA359842_key k j (by omega) (by omega)
