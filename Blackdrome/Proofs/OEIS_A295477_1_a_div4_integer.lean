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

public import Blackdrome.Statements.OEIS_A295477_1
import Blackdrome.Statements.OEIS_A295477_1

open Finset
open scoped Nat

namespace BdrA295

lemma gamma_shift (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    Real.Gamma (x + m + 1) = Real.Gamma (x + 1) * ∏ k ∈ Icc 1 m, (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ← mul_assoc, ← ih]
    have h : x + ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.Gamma_add_one h, mul_comm]
    congr 2
    push_cast; ring

lemma count_bound (n q : ℕ) (hq : 0 < q) (hc : Nat.Coprime q 4) :
    ((Icc 1 n).filter (fun k => q ∣ n + 4*k)).card + 3*n/q + 2*n/q ≤ 6*n/q := by
  obtain ⟨a, s, hs, hn⟩ : ∃ a s, s < q ∧ n = q * a + s :=
    ⟨n / q, n % q, Nat.mod_lt _ hq, (Nat.div_add_mod n q).symm⟩
  have hdiv : ∀ c, c * n / q = c * a + c * s / q := by
    intro c
    have : c * n = c * s + q * (c * a) := by rw [hn]; ring
    rw [this, Nat.add_mul_div_left _ _ hq, add_comm]
  have key : ∀ b, (∀ k ∈ (Icc 1 n).filter (fun k => q ∣ n + 4*k), (k-1)/q < b) →
      ((Icc 1 n).filter (fun k => q ∣ n + 4*k)).card ≤ b := by
    intro b hb
    have := card_le_card_of_injOn (fun k => (k-1)/q) (t := range b)
      (s := (Icc 1 n).filter (fun k => q ∣ n + 4*k))
      (fun k hk => by simpa using hb k hk) (by
        intro x hx y hy hxy
        simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        have hmod : n + 4*x ≡ n + 4*y [MOD q] := by
          rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hx.2, Nat.mod_eq_zero_of_dvd hy.2]
        have h2 : x ≡ y [MOD q] :=
          Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' n hmod)
        have h3 : x - 1 ≡ y - 1 [MOD q] := by
          apply Nat.ModEq.add_right_cancel' 1
          rwa [Nat.sub_add_cancel hx.1.1, Nat.sub_add_cancel hy.1.1]
        have e1 := Nat.div_add_mod (x-1) q
        have e2 := Nat.div_add_mod (y-1) q
        unfold Nat.ModEq at h3
        rw [hxy, h3] at e1
        omega)
    simpa using this
  have hlt : ∀ k ∈ (Icc 1 n).filter (fun k => q ∣ n + 4*k), (k-1)/q < a+1 := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    rw [Nat.div_lt_iff_lt_mul hq]
    have : (a+1)*q = q*a + q := by ring
    omega
  rw [hdiv 3, hdiv 2, hdiv 6]
  by_cases h6 : 6 * s < q
  · have hcard : ((Icc 1 n).filter (fun k => q ∣ n + 4*k)).card ≤ a := by
      apply key
      intro k hk
      have h1 := hlt k hk
      simp only [mem_filter, mem_Icc] at hk
      by_contra hcon
      have he : (k-1)/q = a := by omega
      have hge : a * q ≤ k - 1 := he ▸ Nat.div_mul_le_self (k-1) q
      rw [mul_comm] at hge
      obtain ⟨j, hj⟩ : ∃ j, k = q*a + j := ⟨k - q*a, by omega⟩
      have hj1 : 1 ≤ j := by omega
      have hj2 : j ≤ s := by omega
      have hd : q ∣ q * (5*a) + (s + 4*j) := by
        have : n + 4*k = q * (5*a) + (s + 4*j) := by rw [hn, hj]; ring
        rw [← this]; exact hk.2
      have hd' : q ∣ s + 4*j := (Nat.dvd_add_right (dvd_mul_right _ _)).1 hd
      have := Nat.le_of_dvd (by omega) hd'
      omega
    have h3 : 3*s/q = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : 2*s/q = 0 := Nat.div_eq_of_lt (by omega)
    generalize ((Icc 1 n).filter (fun k => q ∣ n + 4*k)).card = C at hcard ⊢
    have := Nat.zero_le (6*s/q)
    omega
  · have hcard := key (a+1) hlt
    have main : 1 + 3*s/q + 2*s/q ≤ 6*s/q := by
      rw [Nat.le_div_iff_mul_le hq]
      have u3 := Nat.div_mul_le_self (3*s) q
      have u2 := Nat.div_mul_le_self (2*s) q
      have l3 : 3*s/q < 3 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
      have l2 : 2*s/q < 2 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
      have c3 : ∀ t, t ≤ 3*s/q → t * q ≤ 3*s := fun t ht =>
        (Nat.le_div_iff_mul_le hq).1 ht
      have c2 : ∀ t, t ≤ 2*s/q → t * q ≤ 2*s := fun t ht =>
        (Nat.le_div_iff_mul_le hq).1 ht
      interval_cases h : 3*s/q <;> interval_cases h' : 2*s/q <;> omega
    generalize ((Icc 1 n).filter (fun k => q ∣ n + 4*k)).card = C at hcard ⊢
    have := Nat.zero_le (6*s/q)
    omega

lemma dvd_main (n : ℕ) :
    (∏ k ∈ Icc 1 n, (n + 4*k)) * ((3*n)! * (2*n)!) ∣ 4^n * (6*n)! := by
  have hP : (∏ k ∈ Icc 1 n, (n + 4*k)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k hk
    simp only [mem_Icc] at hk
    omega
  have h3 := Nat.factorial_ne_zero (3*n)
  have h2 := Nat.factorial_ne_zero (2*n)
  have h6 := Nat.factorial_ne_zero (6*n)
  have h4 : (4:ℕ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [← Nat.factorization_prime_le_iff_dvd (mul_ne_zero hP (mul_ne_zero h3 h2))
    (mul_ne_zero h4 h6)]
  intro p hp
  rw [Nat.factorization_mul hP (mul_ne_zero h3 h2), Nat.factorization_mul h3 h2,
    Nat.factorization_mul h4 h6]
  simp only [Finsupp.add_apply]
  by_cases hp2 : p = 2
  · subst hp2
    have e4 : (4^n : ℕ).factorization 2 = 2*n := by
      have : (4:ℕ)^n = 2^(2*n) := by rw [pow_mul]; norm_num
      rw [this, Nat.factorization_pow_self Nat.prime_two]
    have e6 : (6*n)!.factorization 2 = (3*n)!.factorization 2 + 3*n := by
      have : 6*n = 2*(3*n) := by ring
      rw [this, Nat.factorization_factorial_mul Nat.prime_two]
    have e2 : (2*n)!.factorization 2 = (Nat.factorial n).factorization 2 + n := by
      rw [Nat.factorization_factorial_mul Nat.prime_two]
    have vb : ∀ m : ℕ, (Nat.factorial m).factorization 2 ≤ m := by
      intro m
      rw [Nat.factorization_def _ Nat.prime_two]
      have := sub_one_mul_padicValNat_factorial (p := 2) m
      omega
    have bn : (Nat.factorial n).factorization 2 ≤ n := vb n
    have main : (∏ k ∈ Icc 1 n, (n + 4*k)).factorization 2 + (Nat.factorial n).factorization 2 ≤ 4*n := by
      have hne : ∀ k ∈ Icc 1 n, n + 4*k ≠ 0 := by
        intro k hk
        simp only [mem_Icc] at hk
        omega
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rcases Nat.even_or_odd m with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hni : n = 4*i := by omega
          have hprod : (∏ k ∈ Icc 1 n, (n + 4*k)) = 4^n * ∏ k ∈ Icc 1 n, (i + k) := by
            have : ∀ k ∈ Icc 1 n, n + 4*k = 4 * (i+k) := fun k _ => by omega
            rw [prod_congr rfl this, prod_mul_distrib, prod_const, Nat.card_Icc]
            simp
          have hfac : ∀ m, i ! * ∏ k ∈ Icc 1 m, (i + k) = (i+m)! := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih, ← add_assoc,
                Nat.factorial_succ (i+m), mul_comm]
          have hQ : (∏ k ∈ Icc 1 n, (i + k)) ≠ 0 := by
            rw [prod_ne_zero_iff]
            intro k hk
            simp only [mem_Icc] at hk
            omega
          have f1 := congrArg (fun t : ℕ => t.factorization 2) (hfac n)
          rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hQ, Finsupp.add_apply] at f1
          have f2 : (Nat.factorial n).factorization 2 = (Nat.factorial i).factorization 2 + 3*i := by
            have a1 : n = 2*(2*i) := by omega
            rw [a1, Nat.factorization_factorial_mul Nat.prime_two,
              Nat.factorization_factorial_mul Nat.prime_two]
            omega
          have b5 : (i+n)!.factorization 2 ≤ i + n := vb (i+n)
          rw [hprod, Nat.factorization_mul h4 hQ, Finsupp.add_apply, e4]
          omega
        · have : (∏ k ∈ Icc 1 n, (n + 4*k)).factorization 2 = n := by
            rw [Nat.factorization_prod_apply hne]
            have : ∀ k ∈ Icc 1 n, (n + 4*k).factorization 2 = 1 := by
              intro k _
              have a1 : n + 4*k = 2 * (2*(i+k)+1) := by omega
              rw [a1, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
                Nat.Prime.factorization_self Nat.prime_two,
                Nat.factorization_eq_zero_of_not_dvd (by omega)]
            rw [sum_congr rfl this]
            simp
          omega
      · have : (∏ k ∈ Icc 1 n, (n + 4*k)).factorization 2 = 0 := by
          rw [Nat.factorization_prod_apply hne]
          apply sum_eq_zero
          intro k _
          exact Nat.factorization_eq_zero_of_not_dvd (by omega)
        omega
    omega
  · have hne : ∀ k ∈ Icc 1 n, n + 4*k ≠ 0 := by
      intro k hk
      simp only [mem_Icc] at hk
      omega
    set b := 6*n + 1 with hb
    have hlog : ∀ m, m ≤ 5*n ∨ m ≤ 6*n → Nat.log p m < b := by
      intro m hm
      have := Nat.log_le_self p m
      omega
    have eP : (∏ k ∈ Icc 1 n, (n + 4*k)).factorization p
        = ∑ i ∈ Ico 1 b, ((Icc 1 n).filter (fun k => p^i ∣ n + 4*k)).card := by
      rw [Nat.factorization_prod_apply hne]
      have : ∀ k ∈ Icc 1 n, (n+4*k).factorization p
          = ∑ i ∈ Ico 1 b, if p^i ∣ n+4*k then 1 else 0 := by
        intro k hk
        rw [sum_boole]
        have hk' := mem_Icc.1 hk
        rw [Nat.factorization_def _ hp]
        haveI : Fact p.Prime := ⟨hp⟩
        have hset : (Ico 1 b).filter (fun i => p^i ∣ n+4*k)
            = Ico 1 (padicValNat p (n+4*k) + 1) := by
          ext i
          simp only [mem_filter, mem_Ico]
          rw [padicValNat_dvd_iff_le (hne k hk)]
          have : padicValNat p (n+4*k) < b := by
            have h1 := padicValNat_le_nat_log (p := p) (n+4*k)
            have h2 := hlog (n+4*k) (Or.inl (by omega))
            omega
          omega
        rw [hset]
        simp
      rw [sum_congr rfl this, sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_boole]
      simp
    rw [eP, Nat.factorization_factorial hp (hlog (3*n) (Or.inr (by omega))),
      Nat.factorization_factorial hp (hlog (2*n) (Or.inr (by omega))),
      Nat.factorization_factorial hp (hlog (6*n) (Or.inr le_rfl)),
      ← sum_add_distrib, ← sum_add_distrib]
    refine le_trans (sum_le_sum fun i _ => ?_) (Nat.le_add_left _ _)
    have hc : Nat.Coprime (p^i) 4 := by
      have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
      have h := Nat.Coprime.pow i 2 this
      simpa using h
    have := count_bound n (p^i) (pow_pos hp.pos i) hc
    omega

end BdrA295

public theorem solution : type_of% @_root_.OeisA295477.a_div4_integer := by
  intro n
  obtain ⟨z, hz⟩ := BdrA295.dvd_main n
  refine ⟨(z : ℤ), ?_⟩
  unfold OeisA295477.fact
  have g1 : Real.Gamma (6*(n:ℝ)+1) = ((6*n)! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have g2 : Real.Gamma (3*(n:ℝ)+1) = ((3*n)! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have g3 : Real.Gamma (2*(n:ℝ)+1) = ((2*n)! : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]; push_cast; ring_nf
  have g5 : Real.Gamma (5*(n:ℝ)/4+1)
      = Real.Gamma ((n:ℝ)/4+1) * (((∏ k ∈ Icc 1 n, (n + 4*k) : ℕ) : ℝ) / 4^n) := by
    have h := BdrA295.gamma_shift ((n:ℝ)/4) (by positivity) n
    have a1 : (n:ℝ)/4 + n + 1 = 5*(n:ℝ)/4+1 := by ring
    rw [a1] at h
    rw [h]
    congr 1
    have a2 : ∀ k ∈ Icc 1 n, (n:ℝ)/4 + k = ((n + 4*k : ℕ) : ℝ) / 4 := by
      intro k _; push_cast; ring
    rw [prod_congr rfl a2, prod_div_distrib, prod_const, Nat.card_Icc, Nat.cast_prod]
    simp
  rw [g1, g2, g3, g5]
  have hg : Real.Gamma ((n:ℝ)/4+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hP : (((∏ k ∈ Icc 1 n, (n + 4*k) : ℕ)) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, prod_ne_zero_iff]
    intro k hk
    simp only [mem_Icc] at hk
    omega
  generalize (∏ k ∈ Icc 1 n, (n + 4*k)) = P at hz hP ⊢
  have h3 : (((3*n)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (((2*n)! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  generalize (3*n)! = A at hz h3 ⊢
  generalize (2*n)! = B at hz h2 ⊢
  generalize (6*n)! = C at hz ⊢
  have hz' : (4:ℝ)^n * C = P * (A * B) * z := by exact_mod_cast hz
  rw [Int.cast_natCast, div_eq_iff (by
    exact mul_ne_zero (mul_ne_zero h3 h2) (mul_ne_zero hg (div_ne_zero hP (by positivity))))]
  field_simp
  linear_combination hz'
