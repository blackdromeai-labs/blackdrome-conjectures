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

public import Blackdrome.Statements.OEIS_A372239_1
import Blackdrome.Statements.OEIS_A372239_1

open Finset in
public theorem solution : type_of% @_root_.OeisA372239.dvd_a_sub := by
  intro p hp h4
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by omega⟩
  have hmeven : Even m := ⟨p / 4, by omega⟩
  have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
    have h : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hm]; exact ZMod.natCast_self p
    push_cast at h
    linear_combination h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have key : ∀ k, k ≤ m → ((2 * k).choose k : ZMod p) = (-4) ^ k * (m.choose k : ZMod p) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd (by omega) h
        omega
      have e1 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.succ_mul_centralBinom_succ k)
      have e2 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq m k)
      simp only [Nat.centralBinom_eq_two_mul_choose] at e1
      rw [Nat.cast_mul, Nat.cast_mul] at e1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m)] at e2
      apply mul_left_cancel₀ hne
      rw [e1, ih', pow_succ]
      push_cast at e2 ⊢
      linear_combination (4 * (-4 : ZMod p) ^ k) * e2
        + (2 * (-4 : ZMod p) ^ k * (m.choose k : ZMod p)) * h2m
  have hb : ((OeisA372239.b (p - 1) : ℕ) : ZMod p) = 1 := by
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    unfold OeisA372239.b
    rw [hp1, Nat.cast_sum]
    have hsub : range (m + 1) ⊆ range p := range_mono (by omega)
    rw [← sum_subset hsub]
    · have : ∀ k ∈ range (m + 1),
          ((2 ^ (p - 1 - k) * (2 * k).choose k : ℕ) : ZMod p)
            = (-2) ^ k * 1 ^ (m - k) * (m.choose k : ZMod p) := by
        intro k hk
        rw [mem_range] at hk
        have hk' : k ≤ m := by omega
        have hpow : (2 : ZMod p) ^ (p - 1 - k) * 2 ^ k = 1 := by
          rw [← pow_add, show p - 1 - k + k = p - 1 by omega]
          exact ZMod.pow_card_sub_one_eq_one h2
        rw [Nat.cast_mul, Nat.cast_pow, key k hk', Nat.cast_ofNat, one_pow, mul_one,
          show (-4 : ZMod p) = (-2) * 2 by ring, mul_pow]
        linear_combination ((-2 : ZMod p) ^ k * (m.choose k : ZMod p)) * hpow
      rw [sum_congr rfl this, ← add_pow]
      rw [show (-2 : ZMod p) + 1 = -1 by ring]
      exact hmeven.neg_one_pow
    · intro k hk hk'
      rw [mem_range] at hk hk'
      have : p ∣ (2 * k).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
      rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 this, mul_zero]
  have hc : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * p) (k := p)
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 h]
    have hp0 : 0 < p := hp.pos
    simp [Nat.mul_div_cancel _ hp0, Nat.div_self hp0]
  have hrec : OeisA372239.b p = 2 * OeisA372239.b (p - 1) + (2 * p).choose p := by
    have hp1 : p - 1 + 1 = p := by have := hp.two_le; omega
    unfold OeisA372239.b
    rw [sum_range_succ, hp1, mul_sum, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [← mul_assoc, ← pow_succ', show p - 1 - k + 1 = p - k by omega]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ha : OeisA372239.a p = OeisA372239.b p + 2 * OeisA372239.b (p - 1) := by
    unfold OeisA372239.a
    rw [if_neg hp.ne_zero]
  rw [ha, hrec]
  push_cast [hb, hc]
  ring
