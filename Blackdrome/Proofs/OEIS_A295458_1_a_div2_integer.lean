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
import Blackdrome.Statements.OEIS_A295458_1

open Nat

lemma scale (c d r Q : ℕ) (h : d * c = 120) (hd : 0 < d) : c * r / Q = (120 * r / Q) / d := by
  rw [Nat.div_div_eq_div_mul, ← h, Nat.mul_comm Q d, Nat.mul_assoc, Nat.mul_div_mul_left _ _ hd]

lemma red (c N Q : ℕ) (hQ : 0 < Q) : c * N / Q = c * (N / Q) + c * (N % Q) / Q := by
  conv_lhs => rw [← Nat.div_add_mod N Q]
  rw [Nat.mul_add, show c * (Q * (N / Q)) = Q * (c * (N / Q)) by ring, Nat.mul_add_div hQ]

lemma key_h (N Q : ℕ) (hQ : 0 < Q) :
    5 * N / Q + 8 * N / Q + 6 * N / Q ≤ 15 * N / Q + 4 * N / Q := by
  rw [red 5 N Q hQ, red 8 N Q hQ, red 6 N Q hQ, red 15 N Q hQ, red 4 N Q hQ]
  have hr : N % Q < Q := Nat.mod_lt _ hQ
  rw [scale 5 24 _ _ (by norm_num) (by norm_num), scale 8 15 _ _ (by norm_num) (by norm_num),
    scale 6 20 _ _ (by norm_num) (by norm_num), scale 15 8 _ _ (by norm_num) (by norm_num),
    scale 4 30 _ _ (by norm_num) (by norm_num)]
  have ht : 120 * (N % Q) / Q < 120 := by
    rw [Nat.div_lt_iff_lt_mul hQ]; omega
  generalize 120 * (N % Q) / Q = t at ht ⊢
  have f : ∀ t < 120, t / 24 + t / 15 + t / 20 ≤ t / 8 + t / 30 := by decide
  have := f t ht
  omega

lemma key_g (N Q : ℕ) (hQ : 0 < Q) :
    15 * N / Q + 10 * N / Q + 8 * N / Q + 6 * N / Q ≤ 30 * N / Q + 5 * N / Q + 4 * N / Q := by
  rw [red 15 N Q hQ, red 10 N Q hQ, red 8 N Q hQ, red 6 N Q hQ, red 30 N Q hQ, red 5 N Q hQ,
    red 4 N Q hQ]
  have hr : N % Q < Q := Nat.mod_lt _ hQ
  rw [scale 15 8 _ _ (by norm_num) (by norm_num), scale 10 12 _ _ (by norm_num) (by norm_num),
    scale 8 15 _ _ (by norm_num) (by norm_num), scale 6 20 _ _ (by norm_num) (by norm_num),
    scale 30 4 _ _ (by norm_num) (by norm_num), scale 5 24 _ _ (by norm_num) (by norm_num),
    scale 4 30 _ _ (by norm_num) (by norm_num)]
  have ht : 120 * (N % Q) / Q < 120 := by
    rw [Nat.div_lt_iff_lt_mul hQ]; omega
  generalize 120 * (N % Q) / Q = t at ht ⊢
  have f : ∀ t < 120, t / 8 + t / 12 + t / 15 + t / 20 ≤ t / 4 + t / 24 + t / 30 := by decide
  have := f t ht
  omega

lemma dvd_of (A B : ℕ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ p, p.Prime → A.factorization p ≤ B.factorization p) : A ∣ B := by
  rw [← Nat.factorization_le_iff_dvd hA hB, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma legendre (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, padicValNat_factorial hb]

lemma even_dvd (m : ℕ) :
    (15*m)! * (10*m)! * (8*m)! * (6*m)! ∣ (30*m)! * (5*m)! * (4*m)! := by
  apply dvd_of
  · positivity
  · positivity
  intro p hp
  have hb : ∀ k ≤ 30 * m, Nat.log p k < Nat.log p (30*m) + 1 := fun k hk =>
    Nat.lt_succ_of_le (Nat.log_mono_right hk)
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  rw [legendre p (15*m) _ hp (hb _ (by omega)), legendre p (10*m) _ hp (hb _ (by omega)),
    legendre p (8*m) _ hp (hb _ (by omega)), legendre p (6*m) _ hp (hb _ (by omega)),
    legendre p (30*m) _ hp (hb _ (by omega)), legendre p (5*m) _ hp (hb _ (by omega)),
    legendre p (4*m) _ hp (hb _ (by omega))]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact key_g m (p^i) (pow_pos hp.pos _)

lemma two_bound (k : ℕ) : (k !).factorization 2 ≤ k := by
  have := Nat.factorization_factorial_le_div_pred Nat.prime_two k
  simpa using this

lemma odd_dvd (m : ℕ) :
    (5*m+2)! * (4*(2*m+1))! * (3*(2*m+1))! ∣
      2^(10*(2*m+1)) * (15*m+7)! * (2*(2*m+1))! := by
  apply dvd_of
  · positivity
  · positivity
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  by_cases h2 : p = 2
  · subst h2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h1 := two_bound (5*m+2)
    have h3 := two_bound (4*(2*m+1))
    have h4 := two_bound (3*(2*m+1))
    omega
  have h0 : (2^(10*(2*m+1))).factorization p = 0 := by
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne h2]
  rw [h0, Nat.zero_add]
  have hb : ∀ k ≤ 30 * m + 15, Nat.log p k < Nat.log p (30*m+15) + 1 := fun k hk =>
    Nat.lt_succ_of_le (Nat.log_mono_right hk)
  rw [legendre p (5*m+2) _ hp (hb _ (by omega)), legendre p (4*(2*m+1)) _ hp (hb _ (by omega)),
    legendre p (3*(2*m+1)) _ hp (hb _ (by omega)), legendre p (15*m+7) _ hp (hb _ (by omega)),
    legendre p (2*(2*m+1)) _ hp (hb _ (by omega))]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hq : 0 < p^i := pow_pos hp.pos _
  have k := key_h (2*m+1) (2 * p^i) (by omega)
  have e1 : (5*m+2) / p^i = 5 * (2*m+1) / (2 * p^i) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have e2 : (15*m+7) / p^i = 15 * (2*m+1) / (2 * p^i) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have e3 : 4 * (2*m+1) / p^i = 8 * (2*m+1) / (2 * p^i) := by
    rw [show 8 * (2*m+1) = 2 * (4 * (2*m+1)) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have e4 : 3 * (2*m+1) / p^i = 6 * (2*m+1) / (2 * p^i) := by
    rw [show 6 * (2*m+1) = 2 * (3 * (2*m+1)) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  have e5 : 2 * (2*m+1) / p^i = 4 * (2*m+1) / (2 * p^i) := by
    rw [show 4 * (2*m+1) = 2 * (2 * (2*m+1)) by ring, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
  rw [e1, e2, e3, e4, e5]
  exact k

lemma gamma_half (k : ℕ) :
    Real.Gamma ((k:ℝ) + 1/2 + 1) = ((2*k+1)! : ℝ) * Real.sqrt Real.pi / (2 * 4^k * (k ! : ℝ)) := by
  induction k with
  | zero =>
    rw [Real.Gamma_add_one (by norm_num)]
    norm_num [Real.Gamma_one_half_eq]
    ring
  | succ k ih =>
    rw [show ((k+1 : ℕ):ℝ) + 1/2 + 1 = ((k:ℝ) + 1/2 + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih,
      show 2*(k+1)+1 = (2*k+1) + 1 + 1 by ring, Nat.factorial_succ (2*k+1+1),
      Nat.factorial_succ (2*k+1), Nat.factorial_succ k, pow_succ]
    have : (k ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma fact_nat (x : ℝ) (k : ℕ) (h : x = k) : OeisA295458.fact x = (k ! : ℝ) := by
  rw [OeisA295458.fact, h, Real.Gamma_nat_eq_factorial]

theorem solution : type_of% @_root_.OeisA295458.a_div2_integer := by
  intro n
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨z, hz⟩ := even_dvd m
    refine ⟨(z : ℤ), ?_⟩
    rw [fact_nat _ (30*m) (by push_cast; ring), fact_nat _ (5*m) (by push_cast; ring),
      fact_nat _ (4*m) (by push_cast; ring), fact_nat _ (15*m) (by push_cast; ring),
      fact_nat (5 * _) (10*m) (by push_cast; ring), fact_nat (4 * _) (8*m) (by push_cast; ring),
      fact_nat (3 * _) (6*m) (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun k : ℕ => (k : ℝ)) hz
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨z, hz⟩ := odd_dvd m
    refine ⟨(z : ℤ), ?_⟩
    have hA : OeisA295458.fact (5 * ((2*m+1 : ℕ) : ℝ) / 2)
        = ((5*(2*m+1))! : ℝ) * Real.sqrt Real.pi / (2 * 4^(5*m+2) * ((5*m+2)! : ℝ)) := by
      rw [OeisA295458.fact, show 5 * ((2*m+1 : ℕ) : ℝ) / 2 + 1 = ((5*m+2 : ℕ) : ℝ) + 1/2 + 1 by
        push_cast; ring, gamma_half, show 2*(5*m+2)+1 = 5*(2*m+1) by ring]
    have hB : OeisA295458.fact (15 * ((2*m+1 : ℕ) : ℝ) / 2)
        = ((15*(2*m+1))! : ℝ) * Real.sqrt Real.pi / (2 * 4^(15*m+7) * ((15*m+7)! : ℝ)) := by
      rw [OeisA295458.fact, show 15 * ((2*m+1 : ℕ) : ℝ) / 2 + 1 = ((15*m+7 : ℕ) : ℝ) + 1/2 + 1 by
        push_cast; ring, gamma_half, show 2*(15*m+7)+1 = 15*(2*m+1) by ring]
    rw [hA, hB, fact_nat (15 * _) (15*(2*m+1)) (by push_cast; ring),
      fact_nat (2 * _) (2*(2*m+1)) (by push_cast; ring),
      fact_nat (5 * _) (5*(2*m+1)) (by push_cast; ring),
      fact_nat (4 * _) (4*(2*m+1)) (by push_cast; ring),
      fact_nat (3 * _) (3*(2*m+1)) (by push_cast; ring)]
    have h4 : (4:ℝ)^(15*m+7) = 4^(5*m+2) * 2^(10*(2*m+1)) := by
      rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    have hz' := congrArg (fun k : ℕ => (k : ℝ)) hz
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz'
    have hs : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [h4]
    have : ((15*(2*m+1))! : ℝ) ≠ 0 := by positivity
    have : ((5*(2*m+1))! : ℝ) ≠ 0 := by positivity
    have : ((4*(2*m+1))! : ℝ) ≠ 0 := by positivity
    have : ((3*(2*m+1))! : ℝ) ≠ 0 := by positivity
    have : ((5*m+2)! : ℝ) ≠ 0 := by positivity
    have : ((15*m+7)! : ℝ) ≠ 0 := by positivity
    rw [Int.cast_natCast, div_eq_iff (by positivity)]
    field_simp
    linear_combination hz'
