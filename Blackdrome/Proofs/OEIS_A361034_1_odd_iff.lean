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
import Blackdrome.Statements.OEIS_A361034_1

namespace BdrA361034

open Nat

lemma term_bound (n q c : ℕ) (hq2 : 2 ≤ q) (hq : 8 ≤ (c + 1) * q) :
    n / q + 3 * ((n + 2) / q) ≤ 4 * n / q + c := by
  have hq0 : 0 < q := by omega
  set A := n / q with hA
  set B := (n + 2) / q with hB
  have h1 : A * q ≤ n := Nat.div_mul_le_self n q
  have h2 : n < (A + 1) * q := by
    have := Nat.lt_div_mul_add (a := n) hq0
    rw [add_mul, one_mul]; exact this
  have h3 : B * q ≤ n + 2 := Nat.div_mul_le_self (n + 2) q
  have hAB : A ≤ B := Nat.div_le_div_right (by omega)
  have hBA : B ≤ A + 1 := by
    by_contra h
    have : (A + 2) * q ≤ B * q := Nat.mul_le_mul_right q (by omega)
    nlinarith
  have key : (A + 3 * B - c) * q ≤ 4 * n := by
    rcases Nat.eq_or_lt_of_le hBA with h | h
    · rw [h] at h3 ⊢
      rcases le_or_gt c (4 * A + 3) with hc | hc
      · have e : (A + 3 * (A + 1) - c) * q + (c + 1) * q = 4 * ((A + 1) * q) := by
          have : A + 3 * (A + 1) - c + (c + 1) = 4 * (A + 1) := by omega
          rw [← add_mul, this, mul_assoc]
        omega
      · have : A + 3 * (A + 1) - c = 0 := by omega
        rw [this, zero_mul]; omega
    · have : B = A := by omega
      rw [this]
      have : (A + 3 * A - c) ≤ 4 * A := by omega
      calc (A + 3 * A - c) * q ≤ 4 * A * q := Nat.mul_le_mul_right q this
        _ = 4 * (A * q) := by ring
        _ ≤ 4 * n := by omega
  have := (Nat.le_div_iff_mul_le hq0).2 key
  omega

lemma odd_prime_ineq (n p c : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hc : 8 ≤ (c + 1) * p) (hc2 : p ^ c ∣ 2520) :
    padicValNat p n ! + 3 * padicValNat p (n + 2)! ≤ padicValNat p 2520 + padicValNat p (4 * n)! := by
  have hcv : c ≤ padicValNat p 2520 := (padicValNat_dvd_iff_le (by norm_num)).1 hc2
  have p2 : 2 ≤ p := hp.out.two_le
  set b := 4 * n + 3
  have hb1 : log p n < b := lt_of_le_of_lt (Nat.log_le_self p n) (by omega)
  have hb2 : log p (n + 2) < b := lt_of_le_of_lt (Nat.log_le_self p _) (by omega)
  have hb3 : log p (4 * n) < b := lt_of_le_of_lt (Nat.log_le_self p _) (by omega)
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2, padicValNat_factorial hb3,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have h1 : (1 : ℕ) ∈ Finset.Ico 1 b := by simp [b]
  have hite : ∑ i ∈ Finset.Ico 1 b, (if i = 1 then c else 0) = c := by
    rw [Finset.sum_ite_eq']; simp [h1]
  have hsum : ∑ i ∈ Finset.Ico 1 b, (n / p ^ i + 3 * ((n + 2) / p ^ i)) ≤
      ∑ i ∈ Finset.Ico 1 b, 4 * n / p ^ i + c := by
    rw [← hite, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_Ico] at hi
    split_ifs with h
    · subst h; simpa using term_bound n p c p2 (by simpa using hc)
    · have : p ^ 2 ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h9 : 9 ≤ p ^ 2 := by nlinarith
      apply term_bound n (p ^ i) 0 (by omega) (by omega)
  omega

lemma digits_two_mul (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]

lemma digits_sum_one_iff (m : ℕ) : (Nat.digits 2 m).sum = 1 ↔ ∃ k, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
      intro k; positivity
    · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]
      have hm := Nat.div_add_mod m 2
      have hlt : m / 2 < m := Nat.div_lt_self h (by norm_num)
      constructor
      · intro hs
        rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
        · rw [h2] at hs
          obtain ⟨k, hk⟩ := (ih _ hlt).1 (by omega)
          exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · rw [h2] at hs
          have : (Nat.digits 2 (m / 2)).sum = 0 := by omega
          have hz : m / 2 = 0 := by
            by_contra hne
            have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero (hp := ⟨Nat.prime_two⟩) 2 hne
            rw [sub_one_mul_padicValNat_factorial] at this
            omega
          exact ⟨0, by omega⟩
      · rintro ⟨k, rfl⟩
        rcases k with _ | k
        · simp
        · have e1 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; simp
          have e2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; simp
          rw [e1, e2, (ih _ (by rw [← e2]; exact hlt)).2 ⟨k, rfl⟩]

theorem main (n : ℕ) : OeisA361034.a n % 2 = 1 ↔ ∃ k, n + 2 = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set D := n ! * (n + 2)! ^ 3 with hD
  set N := 2520 * (4 * n)! with hN
  have hD0 : D ≠ 0 := by positivity
  have hN0 : N ≠ 0 := by positivity

  have v2D : padicValNat 2 D = padicValNat 2 n ! + 3 * padicValNat 2 (n + 2)! := by
    rw [hD, padicValNat.mul (by positivity) (by positivity), padicValNat.pow]
  have v2N : padicValNat 2 N = padicValNat 2 2520 + padicValNat 2 (4 * n)! := by
    rw [hN, padicValNat.mul (by norm_num) (by positivity)]
  have v2520 : padicValNat 2 2520 = 3 := by
    rw [show (2520 : ℕ) = 2 ^ 3 * 315 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have f1 := sub_one_mul_padicValNat_factorial (p := 2) n
  have f2 := sub_one_mul_padicValNat_factorial (p := 2) (n + 2)
  have f3 := sub_one_mul_padicValNat_factorial (p := 2) (4 * n)
  have f4 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 2 (n := n + 2) (by omega)
  have s4 : (Nat.digits 2 (4 * n)).sum = (Nat.digits 2 n).sum := by
    rw [show 4 * n = 2 * (2 * n) by ring, digits_two_mul, digits_two_mul]
  have l1 := Nat.digit_sum_le 2 n
  have l2 := Nat.digit_sum_le 2 (n + 2)
  rw [s4] at f3
  simp only [show (2 : ℕ) - 1 = 1 from rfl, one_mul] at f1 f2 f3 f4

  have hdvd : D ∣ N := by
    rw [← Nat.factorization_prime_le_iff_dvd hD0 hN0]
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hp2 : p = 2
    · subst hp2
      rw [v2D, v2N]
      omega
    · rw [hD, hN, padicValNat.mul (by positivity) (by positivity), padicValNat.pow,
        padicValNat.mul (by norm_num) (by positivity)]
      have p2 := hp.two_le
      by_cases h3 : p = 3
      · subst h3; exact odd_prime_ineq n 3 2 le_rfl (by norm_num) (by norm_num)
      by_cases h5 : p = 5
      · subst h5; exact odd_prime_ineq n 5 1 (by norm_num) (by norm_num) (by norm_num)
      by_cases h7 : p = 7
      · subst h7; exact odd_prime_ineq n 7 1 (by norm_num) (by norm_num) (by norm_num)
      have : 8 ≤ p := by
        by_contra h
        interval_cases p <;> simp_all <;> norm_num at hp
      exact odd_prime_ineq n p 0 (by omega) (by omega) (by simp)
  obtain ⟨q, hq⟩ := hdvd
  have ha : OeisA361034.a n = q := by
    unfold OeisA361034.a
    rw [← hN, ← hD, hq, Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hD0)]
  rw [ha]
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hN0 hq
  have vq : padicValNat 2 N = padicValNat 2 D + padicValNat 2 q := by
    rw [hq, padicValNat.mul hD0 hq0]
  rw [← digits_sum_one_iff]
  have hodd : q % 2 = 1 ↔ padicValNat 2 q = 0 := by
    rw [padicValNat.eq_zero_iff]
    constructor
    · intro h; right; right; omega
    · rintro (h | h | h)
      · norm_num at h
      · exact absurd h hq0
      · omega
  rw [hodd]
  omega

end BdrA361034

theorem solution : type_of% @_root_.OeisA361034.odd_iff := by
  intro n
  exact BdrA361034.main n
