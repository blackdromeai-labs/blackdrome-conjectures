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
import Blackdrome.Statements.OEIS_A289682_1

open Nat Finset

lemma cb_double (M : ℕ) :
    centralBinom (2 * M) * ∏ i ∈ range M, (2 * i + 1)
      = centralBinom M * ∏ j ∈ Ico M (2 * M), (2 * j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := Nat.succ_mul_centralBinom_succ (2 * M + 1)
    have h2 := Nat.succ_mul_centralBinom_succ (2 * M)
    have h3 := Nat.succ_mul_centralBinom_succ M
    have hP : (2 * M + 1) * ∏ j ∈ Ico (M + 1) (2 * (M + 1)), (2 * j + 1)
        = (∏ j ∈ Ico M (2 * M), (2 * j + 1)) * (4 * M + 1) * (4 * M + 3) := by
      have e1 : ∏ j ∈ Ico M (2 * M + 2), (2 * j + 1)
          = (2 * M + 1) * ∏ j ∈ Ico (M + 1) (2 * M + 2), (2 * j + 1) :=
        Finset.prod_eq_prod_Ico_succ_bot (by omega) _
      have e2 : ∏ j ∈ Ico M (2 * M + 2), (2 * j + 1)
          = (∏ j ∈ Ico M (2 * M), (2 * j + 1)) * (4 * M + 1) * (4 * M + 3) := by
        rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
        ring_nf
      rw [show 2 * (M + 1) = 2 * M + 2 by ring, ← e1, e2]
    rw [Finset.prod_range_succ]
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring]
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring] at hP
    generalize ∏ i ∈ range M, (2 * i + 1) = Q at ih ⊢
    generalize ∏ j ∈ Ico M (2 * M), (2 * j + 1) = P at ih hP
    generalize ∏ j ∈ Ico (M + 1) (2 * M + 1 + 1), (2 * j + 1) = P' at hP ⊢
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (M + 1) * (2 * M + 2) * (2 * M + 1) by positivity)
    zify at *
    linear_combination ((M:ℤ)+1)*(2*M+1)^2*Q*h1 + ((M:ℤ)+1)*(2*M+1)*2*(4*M+3)*Q*h2
      + ((M:ℤ)+1)*(2*M+1)*4*(4*M+3)*(4*M+1)*ih - (2*(M:ℤ)+2)*(2*M+1)*P'*h3
      - 2*(2*(M:ℤ)+2)*(2*M+1)*(centralBinom M : ℤ)*hP

lemma cb_pow (n : ℕ) (hn : 3 ≤ n) : centralBinom (2 ^ n) % 32 = 6 := by
  induction n, hn using Nat.le_induction with
  | base => show centralBinom 8 % 32 = 6; decide +kernel
  | succ n hn ih =>
    obtain ⟨k, hk⟩ : 8 ∣ 2 ^ n := by
      rw [show 8 = 2 ^ 3 by rfl]; exact Nat.pow_dvd_pow 2 hn
    set M := 2 ^ n with hM
    have key := cb_double M
    rw [Finset.prod_Ico_eq_prod_range, show 2 * M - M = M by omega] at key
    have hodd : Odd (∏ i ∈ range M, (2 * i + 1)) :=
      Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
        (fun i _ => odd_two_mul_add_one i)
    have hcong : (∏ i ∈ range M, (2 * (M + i) + 1)) % 16 = (∏ i ∈ range M, (2 * i + 1)) % 16 := by
      rw [Finset.prod_nat_mod, Finset.prod_nat_mod (s := range M) (f := fun i => 2 * i + 1)]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      omega
    obtain ⟨c, hc⟩ : 2 ∣ centralBinom M := Nat.two_dvd_centralBinom_of_one_le Nat.one_le_two_pow
    rw [pow_succ, mul_comm]
    generalize ∏ i ∈ range M, (2 * (M + i) + 1) = B at key hcong
    generalize ∏ i ∈ range M, (2 * i + 1) = A at key hcong hodd
    generalize centralBinom (2 * M) = X at key ⊢
    rw [hc] at key ih

    have h32 : (32 : ℤ) ∣ (X - 2 * c) * A := by
      have : (16 : ℤ) ∣ (B : ℤ) - A := by
        have := Int.emod_emod_of_dvd
        omega
      have e : ((X : ℤ) - 2 * c) * A = 2 * c * ((B : ℤ) - A) := by
        have : (X : ℤ) * A = 2 * c * B := by exact_mod_cast key
        linarith
      rw [e]
      obtain ⟨t, ht⟩ := this
      exact ⟨c * t, by rw [ht]; ring⟩
    have hcop : IsCoprime (32 : ℤ) A := by
      rw [show (32 : ℤ) = 2 ^ 5 by norm_num]
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]
      obtain ⟨r, hr⟩ := hodd
      subst hr
      push_cast
      simp [Int.gcd_comm]
    have := hcop.dvd_of_dvd_mul_right h32
    omega

theorem solution : type_of% @_root_.OeisA289682.catalan_mod_sixteen := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · exact ⟨OeisA289682.a_7, OeisA289682.a_8⟩
  have h16 : 16 ∣ 2 ^ n := by
    rw [show 16 = 2 ^ 4 by rfl]; exact Nat.pow_dvd_pow 2 hn4
  have hge : 16 ≤ 2 ^ n := Nat.le_of_dvd (by positivity) h16
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ n = 16 * j + 16 := by
    obtain ⟨t, ht⟩ := h16; exact ⟨t - 1, by omega⟩
  have h6 := cb_pow n hn
  rw [hj] at h6
  rw [hj, show 16 * j + 16 - 1 = 16 * j + 15 by omega]
  simp only [OeisA289682.a]
  have h := Nat.succ_mul_centralBinom_succ (16 * j + 15)
  obtain ⟨c, hc⟩ := Nat.succ_dvd_centralBinom (16 * j + 15)
  obtain ⟨d, hd⟩ := Nat.succ_dvd_centralBinom (16 * j + 16)
  rw [hc] at h ⊢
  rw [hd] at h6 ⊢
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
  have h' : (16 * j + 16 + 1) * d = 2 * (2 * (16 * j + 15) + 1) * c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 16 * j + 15 + 1 by omega)
    rw [← hd]; rw [h]; ring
  ring_nf at h' h6
  omega
