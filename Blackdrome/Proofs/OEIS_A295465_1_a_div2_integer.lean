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
import Blackdrome.Statements.OEIS_A295465_1

open Nat

lemma split60 (k j n Q : ℕ) (hQ : 0 < Q) (h : k * j = 60) :
    k * n / Q = k * (n / Q) + (60 * (n % Q) / Q) / j := by
  have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have h1 : (60 * (n % Q) / Q) / j = k * (n % Q) / Q := by
    rw [Nat.div_div_eq_div_mul, ← h, Nat.mul_comm k j, Nat.mul_assoc,
      Nat.mul_comm Q j, Nat.mul_div_mul_left _ _ hj]
  rw [h1]
  conv_lhs => rw [← Nat.div_add_mod n Q]
  rw [Nat.mul_add, show k * (Q * (n / Q)) = Q * (k * (n / Q)) by ring,
    Nat.mul_add_div hQ]

lemma s_lt (n Q : ℕ) (hQ : 0 < Q) : 60 * (n % Q) / Q < 60 := by
  rw [Nat.div_lt_iff_lt_mul hQ]
  have := Nat.mod_lt n hQ
  omega

lemma floor_even (n Q : ℕ) (hQ : 0 < Q) :
    15 * n / Q + 12 * n / Q + 10 * n / Q + 1 * n / Q ≤ 30 * n / Q + 5 * n / Q + 3 * n / Q := by
  rw [split60 15 4 n Q hQ rfl, split60 12 5 n Q hQ rfl, split60 10 6 n Q hQ rfl,
    split60 1 60 n Q hQ rfl, split60 30 2 n Q hQ rfl, split60 5 12 n Q hQ rfl,
    split60 3 20 n Q hQ rfl]
  have key : ∀ s < 60, s / 4 + s / 5 + s / 6 + s / 60 ≤ s / 2 + s / 12 + s / 20 := by decide
  have := key _ (s_lt n Q hQ)
  omega

lemma floor_odd (n Q : ℕ) (hQ : 0 < Q) :
    12 * n / Q + 2 * n / Q + 5 * n / Q + 3 * n / Q ≤ 6 * n / Q + 15 * n / Q + 1 * n / Q := by
  rw [split60 12 5 n Q hQ rfl, split60 2 30 n Q hQ rfl, split60 5 12 n Q hQ rfl,
    split60 3 20 n Q hQ rfl, split60 6 10 n Q hQ rfl, split60 15 4 n Q hQ rfl,
    split60 1 60 n Q hQ rfl]
  have key : ∀ s < 60, s / 5 + s / 30 + s / 12 + s / 20 ≤ s / 10 + s / 4 + s / 60 := by decide
  have := key _ (s_lt n Q hQ)
  omega

lemma dvd_even (m : ℕ) :
    (15*m)! * (12*m)! * (10*m)! * (m)! ∣ (30*m)! * (5*m)! * (3*m)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  haveI := Fact.mk hp
  simp only [Nat.factorization_def _ hp]
  repeat rw [padicValNat.mul (by positivity) (by positivity)]
  set b := 30 * m + 1 with hb
  have e : ∀ x, x ≤ 30 * m → padicValNat p x ! = ∑ i ∈ Finset.Ico 1 b, x / p ^ i := by
    intro x hx
    apply padicValNat_factorial
    exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
  rw [e (15*m) (by omega), e (12*m) (by omega), e (10*m) (by omega), e m (by omega),
    e (30*m) (by omega), e (5*m) (by omega), e (3*m) (by omega)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := floor_even m (p ^ i) (pow_pos hp.pos i)
  simpa only [one_mul] using this

lemma half_div (a q : ℕ) (ha : Odd a) : (a - 1) / 2 / q = a / (2 * q) := by
  obtain ⟨t, ht⟩ := ha
  subst ht
  rw [Nat.div_div_eq_div_mul, Nat.add_sub_cancel, Nat.succ_div, if_neg, Nat.add_zero]
  intro h
  have : 2 ∣ 2 * t + 1 := dvd_trans (dvd_mul_right 2 q) h
  omega

lemma val_two_le (x : ℕ) : padicValNat 2 x ! ≤ x := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) x
  omega

lemma dvd_odd (n A B C D : ℕ) (hn : Odd n) (hA : 2 * A + 1 = 15 * n) (hB : 2 * B + 1 = n)
    (hC : 2 * C + 1 = 5 * n) (hD : 2 * D + 1 = 3 * n) :
    (6*n)! * n ! * C ! * D ! ∣ 2^(8*n) * (3*n)! * A ! * B ! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  haveI := Fact.mk hp
  simp only [Nat.factorization_def _ hp]
  repeat rw [padicValNat.mul (by positivity) (by positivity)]
  by_cases h2 : p = 2
  · subst h2
    rw [padicValNat.prime_pow]
    have h6 : padicValNat 2 (6*n)! = padicValNat 2 (3*n)! + 3*n := by
      rw [show 6 * n = 2 * (3 * n) by ring]
      exact padicValNat_factorial_mul (3*n)
    have := val_two_le n
    have := val_two_le C
    have := val_two_le D
    omega
  · have hodd : Odd p := hp.odd_of_ne_two h2
    set b := 15 * n + 1 with hb
    have e : ∀ x, x ≤ 15 * n → padicValNat p x ! = ∑ i ∈ Finset.Ico 1 b, x / p ^ i := by
      intro x hx
      apply padicValNat_factorial
      exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
    rw [e (6*n) (by omega), e n (by omega), e C (by omega), e D (by omega),
      e (3*n) (by omega), e A (by omega), e B (by omega)]
    refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 < p ^ i := pow_pos hp.pos i
    have key := floor_odd n (2 * p ^ i) (by omega)
    have hA' : A / p ^ i = 15 * n / (2 * p ^ i) := by
      rw [← half_div (15*n) _ (Odd.mul (by decide : Odd _) hn)]
      congr 1; omega
    have hB' : B / p ^ i = 1 * n / (2 * p ^ i) := by
      rw [one_mul, ← half_div n _ hn]
      congr 1; omega
    have hC' : C / p ^ i = 5 * n / (2 * p ^ i) := by
      rw [← half_div (5*n) _ (Odd.mul (by decide : Odd _) hn)]
      congr 1; omega
    have hD' : D / p ^ i = 3 * n / (2 * p ^ i) := by
      rw [← half_div (3*n) _ (Odd.mul (by decide : Odd _) hn)]
      congr 1; omega
    have scale : ∀ k, 2 * k * n / (2 * p ^ i) = k * n / p ^ i := by
      intro k
      rw [Nat.mul_assoc, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    have h12 : 12 * n / (2 * p ^ i) = 6 * n / p ^ i := scale 6
    have h2' : 2 * n / (2 * p ^ i) = n / p ^ i := by simpa using scale 1
    have h6' : 6 * n / (2 * p ^ i) = 3 * n / p ^ i := scale 3
    rw [hA', hB', hC', hD']
    omega

lemma fact_nat (m : ℕ) : OeisA295465.fact (m : ℝ) = (m ! : ℝ) := by
  unfold OeisA295465.fact
  exact Real.Gamma_nat_eq_factorial m

lemma fact_half (m : ℕ) : OeisA295465.fact (((2*m+1 : ℕ) : ℝ)/2)
    = ((2*m+1)! : ℝ) * Real.sqrt Real.pi / (2^(2*m+1) * (m ! : ℝ)) := by
  unfold OeisA295465.fact
  induction m with
  | zero =>
    rw [Real.Gamma_add_one (by norm_num)]
    norm_num [Real.Gamma_one_half_eq]
    ring
  | succ m ih =>
    rw [Real.Gamma_add_one (by positivity)]
    have : (((2*(m+1)+1 : ℕ)) : ℝ)/2 = ((2*m+1 : ℕ) : ℝ)/2 + 1 := by push_cast; ring
    rw [this, ih]
    have f1 : (2*(m+1)+1)! = (2*m+3) * ((2*m+2) * (2*m+1)!) := by
      rw [show 2*(m+1)+1 = (2*m+1)+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [f1, Nat.factorial_succ m, show 2*(m+1)+1 = (2*m+1)+2 by ring, pow_add]
    have : (m ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem solution : type_of% @_root_.OeisA295465.a_div2_integer := by
  intro n
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn
  · obtain ⟨z, hz⟩ := dvd_even m
    refine ⟨(z : ℤ), ?_⟩
    have h1 : (15*(n : ℝ)) = ((30*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h2 : (5*(n : ℝ)/2) = ((5*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h3 : (3*(n : ℝ)/2) = ((3*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h4 : (15*(n : ℝ)/2) = ((15*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h5 : (6*(n : ℝ)) = ((12*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h6 : (5*(n : ℝ)) = ((10*m : ℕ) : ℝ) := by subst hm; push_cast; ring
    have h7 : ((n : ℝ)/2) = ((m : ℕ) : ℝ) := by subst hm; push_cast; ring
    rw [h2, h3, h4, h7, h1, h5, h6]
    simp only [fact_nat]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun x : ℕ => (x : ℝ)) hz
    push_cast at this ⊢
    linear_combination this
  · have hodd := hn
    obtain ⟨t, ht⟩ := hn
    obtain ⟨A, hA⟩ : ∃ A, A = 15*t+7 := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = 5*t+2 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = 3*t+1 := ⟨_, rfl⟩
    have eA : 2 * A + 1 = 15 * n := by omega
    have eB : 2 * t + 1 = n := by omega
    have eC : 2 * C + 1 = 5 * n := by omega
    have eD : 2 * D + 1 = 3 * n := by omega
    obtain ⟨z, hz⟩ := dvd_odd n A t C D hodd eA eB eC eD
    refine ⟨(z : ℤ), ?_⟩
    have h2 : (5*(n : ℝ)/2) = ((2*C+1 : ℕ) : ℝ)/2 := by rw [eC]; push_cast; ring
    have h3 : (3*(n : ℝ)/2) = ((2*D+1 : ℕ) : ℝ)/2 := by rw [eD]; push_cast; ring
    have h4 : (15*(n : ℝ)/2) = ((2*A+1 : ℕ) : ℝ)/2 := by rw [eA]; push_cast; ring
    have h7 : ((n : ℝ)/2) = ((2*t+1 : ℕ) : ℝ)/2 := by rw [eB]
    have h1 : (15*(n : ℝ)) = ((15*n : ℕ) : ℝ) := by push_cast; ring
    have h5 : (6*(n : ℝ)) = ((6*n : ℕ) : ℝ) := by push_cast; ring
    have h6 : (5*(n : ℝ)) = ((5*n : ℕ) : ℝ) := by push_cast; ring
    rw [h2, h3, h4, h7, h1, h5, h6]
    simp only [fact_half, fact_nat]
    rw [eA, eB, eC, eD, div_eq_iff (by positivity)]
    have hz' := congrArg (fun x : ℕ => (x : ℝ)) hz
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz'
    rw [Int.cast_natCast]
    have hzz : (z : ℝ) = 2^(8*n) * ((3*n)! : ℝ) * (A ! : ℝ) * (t ! : ℝ)
        / (((6*n)! : ℝ) * (n ! : ℝ) * (C ! : ℝ) * (D ! : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination -hz'
    have p8 : (2:ℝ)^(15*n) = 2^(8*n) * 2^(5*n) * 2^(3*n) / 2^n := by
      rw [eq_div_iff (by positivity)]
      simp only [← pow_add]; congr 1; omega
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [hzz, p8]
    generalize ((15*n)! : ℝ) = x1
    have : ((6*n)! : ℝ) ≠ 0 := by positivity
    have : ((5*n)! : ℝ) ≠ 0 := by positivity
    field_simp
