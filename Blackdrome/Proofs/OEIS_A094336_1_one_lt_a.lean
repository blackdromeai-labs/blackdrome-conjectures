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
import Blackdrome.Statements.OEIS_A094336_1

open OeisA094336 Nat

def checkOne (n : ℕ) : Bool :=
  let P := (n * (n - 1) / 2 + 1).ascFactorial n
  (List.range 100).all fun b => !(Nat.beq b.factorial P)

lemma checkAll : ((List.range' 5 59).all checkOne) = true := by
  decide +kernel

lemma small_check (n : ℕ) (h1 : n < 64) (h2 : 4 < n) (b : ℕ) (hb : b < 100) :
    b.factorial ≠ (n * (n - 1) / 2 + 1).ascFactorial n := by
  intro h
  have hn : n ∈ List.range' 5 59 := by
    rw [List.mem_range'_1]; omega
  have h3 := List.all_eq_true.mp checkAll n hn
  have h4 := List.all_eq_true.mp h3 b (List.mem_range.mpr hb)
  rw [h, Nat.beq_refl] at h4
  exact Bool.false_ne_true h4

lemma eight_mul_le_two_pow (k : ℕ) (hk : 6 ≤ k) : 8 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

lemma eight_log_le (b : ℕ) (hb : 48 ≤ b) : 8 * Nat.log 2 b ≤ b := by
  rcases lt_or_ge (Nat.log 2 b) 6 with h | h
  · omega
  · exact (eight_mul_le_two_pow _ h).trans (Nat.pow_log_le_self 2 (by omega))

lemma two_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

lemma tri_pred (n : ℕ) (hn : 1 ≤ n) : tri (n - 1) = n * (n - 1) / 2 := by
  unfold tri
  rw [Nat.sub_add_cancel hn, mul_comm]

lemma tri_eq (n : ℕ) (hn : 1 ≤ n) : tri n = n * (n - 1) / 2 + n := by
  have h1 := two_tri n
  have h2 : n * (n + 1) = n * (n - 1) + 2 * n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  unfold tri
  omega

lemma prod_Ioc_asc (s k : ℕ) : ∏ i ∈ Finset.Ioc s (s + k), i = (s + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right s k), ih,
      Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

lemma not_factorial (n : ℕ) (hn : 4 < n) (b : ℕ) :
    b.factorial ≠ (n * (n - 1) / 2 + 1).ascFactorial n := by
  intro h
  set S := n * (n - 1) / 2 with hS
  have h2S : 2 * S = n * (n - 1) := two_tri n
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hT : S + n ≤ n * n := by
    have : n * (n - 1) + n = n * n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    omega

  have hch : (S + 1).ascFactorial n = n.factorial * (S + n).choose n :=
    Nat.ascFactorial_eq_factorial_mul_choose S n
  have hc0 : (S + n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hval : padicValNat 2 b.factorial
      = padicValNat 2 n.factorial + padicValNat 2 ((S + n).choose n) := by
    rw [h, hch, padicValNat.mul (Nat.factorial_ne_zero n) hc0]
  have hchoose : padicValNat 2 ((S + n).choose n) ≤ Nat.log 2 (S + n) := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.factorization_choose_le_log
  have hfn : padicValNat 2 n.factorial ≤ n := by
    have := sub_one_mul_padicValNat_factorial (p := 2) n
    omega
  have hfb : b ≤ padicValNat 2 b.factorial + (Nat.log 2 b + 1) := by
    have h1 := sub_one_mul_padicValNat_factorial (p := 2) b
    have h2 : (Nat.digits 2 b).sum ≤ Nat.log 2 b + 1 := by
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      have h3 := List.sum_le_card_nsmul (Nat.digits 2 b) 1 (fun x hx => by
        have := Nat.digits_lt_base (by norm_num : 1 < 2) hx
        omega)
      rw [Nat.length_digits 2 b (by norm_num) hb] at h3
      simpa using h3
    omega
  have hmain : b ≤ n + Nat.log 2 (S + n) + Nat.log 2 b + 1 := by omega
  rcases lt_or_ge n 64 with hsmall | hbig
  · have hlogT : Nat.log 2 (S + n) < 12 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have : n * n ≤ 63 * 63 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hb : b < 100 := by
      by_contra hb
      have := eight_log_le b (by omega)
      omega
    exact small_check n hsmall hn b hb h
  · set L := Nat.log 2 n with hL
    have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have h8L : 8 * L ≤ n := eight_log_le n (by omega)
    have hLn : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hnL : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlogT : Nat.log 2 (S + n) < 2 * L + 2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      calc S + n ≤ n * n := hT
        _ < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul'' hnL hnL
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; ring_nf
    have hb2n : b < 2 * n := by
      by_contra hb
      have := eight_log_le b (by omega)
      omega
    have hlogb : Nat.log 2 b < L + 2 := by
      apply Nat.log_lt_of_lt_pow' (by omega)
      rw [pow_succ]; omega
    have hbk : b ≤ n + (3 * L + 5) := by omega
    set k := 3 * L + 5 with hk
    have hkn : k ≤ n := by omega
    have h2n : n + k ≤ 2 ^ (L + 2) := by rw [pow_succ]; omega
    have hupper : b.factorial ≤ n ^ n * 2 ^ ((L + 2) * k) := by
      calc b.factorial ≤ (n + k).factorial := Nat.factorial_le hbk
        _ = n.factorial * (n + 1).ascFactorial k := (Nat.factorial_mul_ascFactorial n k).symm
        _ ≤ n ^ n * (n + k) ^ k :=
            Nat.mul_le_mul (Nat.factorial_le_pow n) (Nat.ascFactorial_le_pow_add n k)
        _ ≤ n ^ n * (2 ^ (L + 2)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2n k)
        _ = n ^ n * 2 ^ ((L + 2) * k) := by rw [← pow_mul]
    have hexp : (L + 2) * k ≤ (L - 2) * n := by
      obtain ⟨M, hM⟩ : ∃ M, L = M + 6 := ⟨L - 6, by omega⟩
      have e : L - 2 = M + 4 := by omega
      have h1 : (M + 4) * (8 * L) ≤ (M + 4) * n := Nat.mul_le_mul_left _ h8L
      rw [e]
      refine le_trans ?_ h1
      rw [hk, hM]
      nlinarith
    have hSlow : n * 2 ^ (L - 2) ≤ S := by
      have e : 2 ^ L = 4 * 2 ^ (L - 2) := by
        conv_lhs => rw [show L = (L - 2) + 2 by omega]
        rw [pow_add]; ring
      have h1 : 2 * 2 ^ (L - 2) ≤ n - 1 := by
        have : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
        omega
      have h2 : n * (2 * 2 ^ (L - 2)) ≤ n * (n - 1) := Nat.mul_le_mul_left _ h1
      have h3 : n * (2 * 2 ^ (L - 2)) = 2 * (n * 2 ^ (L - 2)) := by ring
      omega
    have hlt : b.factorial < (S + 1).ascFactorial n := by
      calc b.factorial ≤ n ^ n * 2 ^ ((L + 2) * k) := hupper
        _ ≤ n ^ n * 2 ^ ((L - 2) * n) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
        _ = (n * 2 ^ (L - 2)) ^ n := by rw [mul_pow, ← pow_mul]
        _ ≤ S ^ n := Nat.pow_le_pow_left hSlow n
        _ < (S + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (S + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial (S + 1) n
    omega

theorem solution : type_of% @_root_.OeisA094336.one_lt_a := by
  intro n hn
  have hP : prodNext n = (n * (n - 1) / 2 + 1).ascFactorial n := by
    unfold prodNext
    rw [tri_pred n (by omega), tri_eq n (by omega), prod_Ioc_asc]
  have hpos : 0 < prodNext n := by
    rw [hP]; exact Nat.ascFactorial_pos _ _
  unfold a
  set b := Nat.findGreatest (fun b => b.factorial ∣ prodNext n) (tri n) with hb
  have hdvd : b.factorial ∣ prodNext n :=
    Nat.findGreatest_spec (P := fun b => b.factorial ∣ prodNext n) (m := 0) (Nat.zero_le _)
      (by simp)
  have hne : b.factorial ≠ prodNext n := by
    rw [hP]; exact not_factorial n hn b
  have hlt : b.factorial < prodNext n := lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hne
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Nat.mul_div_cancel_left _ (Nat.factorial_pos b)]
  rw [hc] at hlt
  exact lt_of_mul_lt_mul_left (by simpa using hlt) (Nat.zero_le b.factorial)
