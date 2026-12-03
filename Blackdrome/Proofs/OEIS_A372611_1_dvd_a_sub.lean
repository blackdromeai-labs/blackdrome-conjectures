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
import Blackdrome.Statements.OEIS_A372611_1

open Finset

namespace BdAux

open OeisA372611

lemma key (p n : ℕ) [Fact p.Prime] (hpn : p = 2 * n + 1) :
    ∀ k, k + 1 ≤ p → (((2 * k).choose k : ℕ) : ZMod p) = (-4) ^ k * ((n.choose k : ℕ) : ZMod p) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hunit : (((k + 1 : ℕ)) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    apply mul_left_cancel₀ hunit
    have h1 := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 := Nat.choose_succ_right_eq n k
    have h1' : (((k + 1 : ℕ)) : ZMod p) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ZMod p)
        = 2 * (2 * (k : ZMod p) + 1) * (((2 * k).choose k : ℕ) : ZMod p) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) h1
      push_cast at this ⊢
      linear_combination this
    have h2' : ((n.choose (k + 1) : ℕ) : ZMod p) * (((k + 1 : ℕ)) : ZMod p)
        = ((n.choose k : ℕ) : ZMod p) * (((n - k : ℕ)) : ZMod p) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, h2]
    rw [h1', ih]
    have hp0 : (2 * (n : ZMod p) + 1) = 0 := by
      have : (((2 * n + 1 : ℕ)) : ZMod p) = 0 := by rw [← hpn]; exact ZMod.natCast_self p
      push_cast at this; exact this
    have hc : (2 : ZMod p) * (2 * (k : ZMod p) + 1) * ((-4) ^ k * ((n.choose k : ℕ) : ZMod p))
        = (-4) ^ (k + 1) * (((n.choose k : ℕ) : ZMod p) * (((n - k : ℕ)) : ZMod p)) := by
      rcases le_or_gt k n with h | h
      · rw [Nat.cast_sub h]
        linear_combination (-4 : ZMod p) ^ k * ((n.choose k : ℕ) : ZMod p) * 2 * hp0
      · rw [Nat.choose_eq_zero_of_lt h]; simp
    rw [hc, ← h2']
    ring

lemma bsucc (q : ℕ) : b (q + 1) = 2 * b q + (2 * (q + 1)).choose (q + 1) := by
  unfold b
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show q + 1 - k = (q - k) + 1 by omega, pow_succ]; ring
  · simp

lemma main (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) : (p : ℤ) ∣ (a p : ℤ) - 7 := by
  have := Fact.mk hp
  obtain ⟨m, hm⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  have hp2 : p ≠ 0 := hp.ne_zero
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  have hb : (b p : ZMod p) = 2 * (b (p - 1) : ZMod p) + (((2 * p).choose p : ℕ) : ZMod p) := by
    have := bsucc (p - 1)
    rw [show p - 1 + 1 = p by omega] at this
    rw [this]; push_cast; ring
  have hc : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
    have := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * p) (k := p) (p := p))
    rw [← ZMod.natCast_eq_natCast_iff] at this
    rw [this]
    simp [Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos, Nat.div_self hp.pos]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hb' : (b (p - 1) : ZMod p) = 1 := by
    unfold b
    rw [show p - 1 + 1 = p by omega]
    push_cast
    have hterm : ∀ k ∈ range p, (2 : ZMod p) ^ (p - 1 - k) * (((2 * k).choose k : ℕ) : ZMod p)
        = (-2) ^ k * (((2 * m).choose k : ℕ) : ZMod p) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [key p (2 * m) (by omega) k (by omega)]
      have hf : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
      have : (2 : ZMod p) ^ (p - 1) = 2 ^ (p - 1 - k) * 2 ^ k := by
        rw [← pow_add]; congr 1; omega
      rw [this] at hf
      have e : ((-4 : ZMod p)) ^ k = (-2) ^ k * 2 ^ k := by
        rw [← mul_pow]; norm_num
      rw [e]
      linear_combination ((-2 : ZMod p) ^ k * (((2 * m).choose k : ℕ) : ZMod p)) * hf
    rw [Finset.sum_congr rfl hterm]
    rw [show range p = range ((2 * m + 1) + 2 * m) by congr 1; omega, Finset.sum_range_add]
    have hz : ∑ x ∈ range (2 * m), (-2 : ZMod p) ^ (2 * m + 1 + x)
        * (((2 * m).choose (2 * m + 1 + x) : ℕ) : ZMod p) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hz, add_zero]
    have := add_pow (-2 : ZMod p) 1 (2 * m)
    simp only [one_pow, mul_one] at this
    rw [← this]
    norm_num [pow_mul]
  unfold a
  rw [if_neg hp2]
  push_cast
  rw [hb, hc, hb']
  norm_num

end BdAux

theorem solution : type_of% @_root_.OeisA372611.dvd_a_sub := by
  intro p hp h4
  exact BdAux.main p hp h4
