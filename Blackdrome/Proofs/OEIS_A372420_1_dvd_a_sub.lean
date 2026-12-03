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
import Blackdrome.Statements.OEIS_A372420_1

lemma bd_central (p m : ℕ) [Fact p.Prime] (hm : p = 2 * m + 1) :
    ∀ k, k ≤ m → ((k.centralBinom : ℕ) : ZMod p) = (-4) ^ k * (m.choose k : ZMod p) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    apply mul_left_cancel₀ hne
    have h1 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have h2 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq m k)
    have h3 : (2 : ZMod p) * (m : ZMod p) + 1 = 0 := by
      have : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
        rw [← hm]; exact ZMod.natCast_self p
      simpa using this
    have hkm : k ≤ m := by omega
    simp only [Nat.cast_mul, Nat.cast_sub hkm] at h1 h2
    rw [h1, ih']
    push_cast at h2 ⊢
    linear_combination (-(-4 : ZMod p) ^ (k + 1)) * h2 +
      (2 * (-4 : ZMod p) ^ k * (m.choose k : ZMod p)) * h3

theorem solution : type_of% @_root_.OeisA372420.dvd_a_sub := by
  intro p hp h4
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    simpa using this
  have hferm : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2

  have hb : ((OeisA372420.b (p - 1) : ℕ) : ZMod p) = 1 := by
    unfold OeisA372420.b
    have hr : p - 1 + 1 = p := by omega
    rw [hr, Nat.cast_sum]
    have hsub : Finset.range (m + 1) ⊆ Finset.range p :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · have : ∀ k ∈ Finset.range (m + 1),
          ((2 ^ (p - 1 - k) * (2 * k).choose k : ℕ) : ZMod p)
            = (-2) ^ k * 1 ^ (m - k) * (m.choose k : ZMod p) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hc := bd_central p m hm k (by omega)
        rw [Nat.centralBinom_eq_two_mul_choose] at hc
        rw [Nat.cast_mul, hc, one_pow, mul_one, ← mul_assoc]
        congr 1
        have e : (2 : ZMod p) ^ (p - 1 - k) * 2 ^ k = 1 := by
          rw [← pow_add, show p - 1 - k + k = p - 1 by omega, hferm]
        have e4 : (-4 : ZMod p) ^ k = (-2) ^ k * 2 ^ k := by
          rw [← mul_pow]; norm_num
        push_cast
        rw [e4]
        linear_combination ((-2 : ZMod p) ^ k) * e
      rw [Finset.sum_congr rfl this, ← add_pow]
      have heven : Even m := ⟨p / 4, by omega⟩
      rw [show (-2 : ZMod p) + 1 = -1 by ring, heven.neg_one_pow]
    · intro k hk hk'
      rw [Finset.mem_range] at hk hk'
      have hd : p ∣ (2 * k).choose k :=
        hp.dvd_choose hk (by omega) (by omega)
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 hd, mul_zero]
  have hbp : OeisA372420.b p = 2 * OeisA372420.b (p - 1) + (2 * p).choose p := by
    unfold OeisA372420.b
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
      show p - 1 + 1 = p by omega, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← mul_assoc, ← pow_succ', show p - 1 - k + 1 = p - k by omega]
  have hcp : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p) (k := p)
    rw [Nat.mul_mod_left, Nat.mod_self, Nat.mul_div_cancel _ hp.pos, Nat.div_self hp.pos] at h
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
    simpa using h'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold OeisA372420.a
  rw [if_neg hp.ne_zero, hbp]
  push_cast [hb, hcp]
  ring
