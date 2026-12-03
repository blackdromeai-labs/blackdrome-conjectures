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
import Blackdrome.Statements.OEIS_A361033_1

open Nat Finset

namespace BdrSol

lemma s_two_mul (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * m)]
    simp

lemma s_pos (m : ℕ) (hm : m ≠ 0) : 0 < (Nat.digits 2 m).sum := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have := ih (m / 2) (by omega) (by omega)
      omega
    · omega

lemma s_eq_one (m : ℕ) : (Nat.digits 2 m).sum = 1 ↔ ∃ k, m = 2 ^ k := by
  constructor
  · induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hs
      have hm : m ≠ 0 := by
        rintro rfl
        simp at hs
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons] at hs
      rcases Nat.mod_two_eq_zero_or_one m with h | h
      · obtain ⟨k, hk⟩ := ih (m / 2) (by omega) (by omega)
        exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · have h0 : m / 2 = 0 := by
          by_contra hc
          have := s_pos _ hc
          omega
        exact ⟨0, by simp; omega⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', s_two_mul, ih]

lemma two_val (n : ℕ) :
    padicValNat 2 (3 * (4 * n)!) + 3 =
      padicValNat 2 (n ! * (n + 1)! ^ 3) + 3 * (Nat.digits 2 (n + 1)).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have L : ∀ m : ℕ, padicValNat 2 m ! + (Nat.digits 2 m).sum = m := by
    intro m
    have h := sub_one_mul_padicValNat_factorial (p := 2) m
    have h2 := Nat.digit_sum_le 2 m
    omega
  have h4 : (Nat.digits 2 (4 * n)).sum = (Nat.digits 2 n).sum := by
    rw [show 4 * n = 2 * (2 * n) by ring, s_two_mul, s_two_mul]
  have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [padicValNat.mul (by norm_num) (factorial_ne_zero _),
    padicValNat.mul (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _)),
    padicValNat.pow _ 3, h3]
  have a1 := L (4 * n)
  have a2 := L n
  have a3 := L (n + 1)
  omega

lemma term (n q : ℕ) (hq : 3 ≤ q) :
    4 * (n / q) + 3 * (if q ∣ n + 1 then 1 else 0) ≤ 4 * n / q + (if q = 3 then 1 else 0) := by
  have hq0 : 0 < q := by omega
  split_ifs with h h3 h3
  · obtain ⟨k, hk⟩ := h
    subst h3
    omega
  · obtain ⟨k, hk⟩ := h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hk
      · omega⟩
    rw [mul_add, mul_one] at hk
    have hn : n = q * j + (q - 1) := by omega
    have e1 : n / q = j := by
      rw [hn, Nat.mul_add_div hq0, Nat.div_eq_of_lt (by omega)]; rfl
    have e2 : 4 * j + 3 ≤ 4 * n / q := by
      rw [Nat.le_div_iff_mul_le hq0, hn]
      have : (4 * j + 3) * q = 4 * (q * j) + 3 * q := by ring
      omega
    omega
  · have : 4 * (n / q) ≤ 4 * n / q := Nat.mul_div_le_mul_div_assoc 4 n q
    omega
  · have : 4 * (n / q) ≤ 4 * n / q := Nat.mul_div_le_mul_div_assoc 4 n q
    omega

lemma odd_val (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    padicValNat p (n ! * (n + 1)! ^ 3) ≤ padicValNat p (3 * (4 * n)!) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set b := 4 * n + 4 with hb
  have hlog : ∀ m, m < b → Nat.log p m < b := fun m hm =>
    lt_of_le_of_lt (Nat.log_le_self _ _) hm
  have F : ∀ m, m < b → padicValNat p m ! = ∑ i ∈ Ico 1 b, m / p ^ i := fun m hm =>
    padicValNat_factorial (hlog m hm)
  have V : padicValNat p (n + 1) = ∑ i ∈ Ico 1 b, (if p ^ i ∣ n + 1 then 1 else 0) := by
    have h1 := F (n + 1) (by omega)
    have h2 := F n (by omega)
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (factorial_ne_zero _), h2] at h1
    simp only [Nat.succ_div] at h1
    rw [sum_add_distrib] at h1
    omega
  have T : ∑ i ∈ Ico 1 b, (if p ^ i = 3 then 1 else 0) ≤ padicValNat p 3 := by
    by_cases h : p = 3
    · subst h
      have : ∀ i, (3 ^ i = 3) ↔ i = 1 := fun i =>
        ⟨fun hi => Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3))
          (by simpa using hi), fun hi => by simp [hi]⟩
      simp only [this]
      rw [sum_ite_eq', padicValNat_self]
      split_ifs <;> omega
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      intro i _
      rw [if_neg]
      intro hi
      have hd : p ∣ 3 := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · simp [h0] at hi
        · exact hi ▸ dvd_pow_self p (by omega)
      exact h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd)
  have S := sum_le_sum (s := Ico 1 b) (fun i hi => term n (p ^ i) (by
    have : p ^ 1 ≤ p ^ i := Nat.pow_le_pow_right hp.pos (mem_Ico.1 hi).1
    simp at this
    omega))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← V, ← F n (by omega),
    ← F (4 * n) (by omega)] at S
  rw [padicValNat.mul (by norm_num) (factorial_ne_zero _),
    padicValNat.mul (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _)),
    padicValNat.pow _ 3, Nat.factorial_succ n,
    padicValNat.mul (by omega) (factorial_ne_zero _)]
  omega

lemma dvd (n : ℕ) : n ! * (n + 1)! ^ 3 ∣ 3 * (4 * n)! := by
  have hd : n ! * (n + 1)! ^ 3 ≠ 0 :=
    mul_ne_zero (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _))
  have hN : 3 * (4 * n)! ≠ 0 := mul_ne_zero (by norm_num) (factorial_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd hd hN]
  intro p hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  by_cases h : p = 2
  · subst h
    have h1 := two_val n
    have h2 := s_pos (n + 1) (by omega)
    omega
  · exact odd_val n p hp h

end BdrSol

theorem solution : type_of% @_root_.OeisA361033.a_odd_iff := by
  intro n
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : n ! * (n + 1)! ^ 3 ≠ 0 :=
    mul_ne_zero (factorial_ne_zero _) (pow_ne_zero _ (factorial_ne_zero _))
  obtain ⟨c, hc⟩ := BdrSol.dvd n
  have ha : OeisA361033.a n = c := by
    unfold OeisA361033.a
    rw [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact (mul_ne_zero (by norm_num) (factorial_ne_zero _) : 3 * (4 * n)! ≠ 0) hc
  have h1 := BdrSol.two_val n
  rw [hc, padicValNat.mul hd hc0] at h1
  have h2 := BdrSol.s_pos (n + 1) (by omega)
  rw [ha, ← BdrSol.s_eq_one]
  constructor
  · intro hodd
    have : padicValNat 2 c = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · intro hs
    have h0 : padicValNat 2 c = 0 := by omega
    rcases padicValNat.eq_zero_iff.1 h0 with h | h | h
    · omega
    · exact absurd h hc0
    · omega
