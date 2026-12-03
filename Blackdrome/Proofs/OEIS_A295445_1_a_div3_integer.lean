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
import Blackdrome.Statements.OEIS_A295445_1

open Finset Nat

namespace BdA295

def P (n : ℕ) : ℕ := ∏ k ∈ Icc 1 n, (2*n+3*k)

lemma P_ne (n : ℕ) : P n ≠ 0 := by
  unfold P
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  rw [Finset.mem_Icc] at hk
  omega

lemma key1 (n q : ℕ) (hq : 0 < q) (h3 : Nat.Coprime q 3) :
    ((Icc 1 n).filter (fun k => q ∣ 2*n+3*k)).card + 3*n/q + 2*n/q ≤ 6*n/q := by
  obtain ⟨a, b, hb, hn⟩ : ∃ a b, b < q ∧ n = b + a*q :=
    ⟨n/q, n%q, Nat.mod_lt _ hq, (Nat.mod_add_div' n q).symm⟩
  have uniq : ∀ k k', q ∣ 2*n+3*k → q ∣ 2*n+3*k' → k ≤ k' → q ∣ k' - k := by
    intro k k' h h' hle
    have : q ∣ 3 * (k' - k) := by
      have := Nat.dvd_sub h' h
      have e : 2*n+3*k' - (2*n+3*k) = 3*(k'-k) := by omega
      rwa [e] at this
    exact h3.dvd_of_dvd_mul_left this
  have hsplit : (Icc 1 n).filter (fun k => q ∣ 2*n+3*k) ⊆
      (Icc 1 b).filter (fun k => q ∣ 2*n+3*k) ∪ (Ioc b n).filter (fun k => q ∣ 2*n+3*k) := by
    intro k hk
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc] at hk ⊢
    by_cases h : k ≤ b
    · exact Or.inl ⟨⟨hk.1.1, h⟩, hk.2⟩
    · exact Or.inr ⟨⟨by omega, hk.1.2⟩, hk.2⟩
  have h2 : ((Ioc b n).filter (fun k => q ∣ 2*n+3*k)).card ≤ a := by
    have := Finset.card_le_card_of_injOn (s := (Ioc b n).filter (fun k => q ∣ 2*n+3*k))
      (t := range a) (fun k => (k-b-1)/q) (by
        intro k hk
        simp only [coe_filter, mem_Ioc, Set.mem_setOf_eq] at hk
        simp only [coe_range, Set.mem_Iio]
        rw [Nat.div_lt_iff_lt_mul hq]
        omega) (by
        intro k hk k' hk' he
        simp only [coe_filter, mem_Ioc, Set.mem_setOf_eq] at hk hk'
        simp only at he
        have aux : ∀ x y, b < x → b < y → q ∣ 2*n+3*x → q ∣ 2*n+3*y → x ≤ y →
            (x-b-1)/q = (y-b-1)/q → x = y := by
          intro x y hx hy dx dy hle he
          have hd := uniq x y dx dy hle
          have m1 := Nat.div_add_mod (x-b-1) q
          have m2 := Nat.div_add_mod (y-b-1) q
          have l1 := Nat.mod_lt (x-b-1) hq
          have l2 := Nat.mod_lt (y-b-1) hq
          rw [he] at m1
          have : y - x < q := by omega
          have := Nat.eq_zero_of_dvd_of_lt hd this
          omega
        rcases le_total k k' with hle | hle
        · exact aux k k' hk.1.1 hk'.1.1 hk.2 hk'.2 hle he
        · exact (aux k' k hk'.1.1 hk.1.1 hk'.2 hk.2 hle he.symm).symm)
    simpa using this
  have h1 : ((Icc 1 b).filter (fun k => q ∣ 2*n+3*k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k hk k' hk'
    simp only [mem_filter, mem_Icc] at hk hk'
    rcases le_total k k' with hle | hle
    · have := Nat.eq_zero_of_dvd_of_lt (uniq k k' hk.2 hk'.2 hle) (by omega)
      omega
    · have := Nat.eq_zero_of_dvd_of_lt (uniq k' k hk'.2 hk.2 hle) (by omega)
      omega
  have h1' : q > 5*b → ((Icc 1 b).filter (fun k => q ∣ 2*n+3*k)).card = 0 := by
    intro h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk hd
    rw [mem_Icc] at hk
    have e : 2*n+3*k = (2*b+3*k) + q*(2*a) := by rw [hn]; ring
    rw [e, Nat.dvd_add_left (dvd_mul_right _ _)] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have d : ∀ c, c*n/q = c*b/q + c*a := by
    intro c
    have e : c*n = c*b + (c*a)*q := by rw [hn]; ring
    rw [e, Nat.add_mul_div_right _ _ hq]
  rw [d 3, d 2, d 6]
  have fin : ((Icc 1 b).filter (fun k => q ∣ 2*n+3*k)).card + 3*b/q + 2*b/q ≤ 6*b/q := by
    have base : 3*b/q + 2*b/q ≤ 6*b/q := by
      have : 3*b/q + 2*b/q ≤ (3*b+2*b)/q := Nat.div_add_div_le_add_div ..
      exact this.trans (Nat.div_le_div_right (by omega))
    by_cases h : q > 5*b
    · rw [h1' h]; omega
    · have : 3*b/q + 2*b/q + 1 ≤ 6*b/q := by
        have u3 : 3*b/q < 3 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
        have u2 : 2*b/q < 2 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
        have l3 := Nat.div_mul_le_self (3*b) q
        have l2 := Nat.div_mul_le_self (2*b) q
        rw [Nat.le_div_iff_mul_le hq]
        interval_cases h3b : 3*b/q <;> interval_cases h2b : 2*b/q <;> omega
      omega
  omega

lemma key2 (m q : ℕ) (hq : 0 < q) :
    9*m/q + 6*m/q + 5*m/q ≤ 18*m/q + 2*m/q := by
  obtain ⟨a, b, hb, hn⟩ : ∃ a b, b < q ∧ m = b + a*q :=
    ⟨m/q, m%q, Nat.mod_lt _ hq, (Nat.mod_add_div' m q).symm⟩
  have d : ∀ c, c*m/q = c*b/q + c*a := by
    intro c
    have e : c*m = c*b + (c*a)*q := by rw [hn]; ring
    rw [e, Nat.add_mul_div_right _ _ hq]
  rw [d 9, d 6, d 5, d 18, d 2]
  have f : ∀ c e, 0 < e → c * e = 90 → c*b/q = (90*b/q)/e := by
    intro c e he h
    rw [Nat.div_div_eq_div_mul, ← h]
    have : c*e*b = e*(c*b) := by ring
    rw [this, mul_comm q e, Nat.mul_div_mul_left _ _ he]
  rw [f 9 10 (by norm_num) (by norm_num), f 6 15 (by norm_num) (by norm_num),
    f 5 18 (by norm_num) (by norm_num), f 18 5 (by norm_num) (by norm_num),
    f 2 45 (by norm_num) (by norm_num)]
  have ht : 90*b/q < 90 := by rw [Nat.div_lt_iff_lt_mul hq]; omega
  have : ∀ t < 90, t/10 + t/15 + t/18 ≤ t/5 + t/45 := by decide
  have := this _ ht
  omega

lemma main_dvd (n : ℕ) : (3*n)! * (2*n)! * P n ∣ (6*n)! * 3^n := by
  have hD : (3*n)! * (2*n)! * P n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (P_ne n)
  have hN : (6*n)! * 3^n ≠ 0 := mul_ne_zero (factorial_ne_zero _) (pow_ne_zero _ (by norm_num))
  rw [← Nat.factorization_prime_le_iff_dvd hD hN]
  intro p hp
  set B := 18*n + 1 + P n with hB
  have fac : ∀ x, x ≤ 18*n → (x)!.factorization p = ∑ i ∈ Ico 1 B, x / p^i := by
    intro x hx
    apply Nat.factorization_factorial hp
    exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
  by_cases h3 : p = 3 ∧ 3 ∣ n
  · obtain ⟨_, m, hm⟩ := h3
    have hP : P n * (2*m)! = 3^n * (5*m)! := by
      have e1 : P n = 3^n * ∏ k ∈ Icc 1 n, (2*m+k) := by
        have : P n = ∏ k ∈ Icc 1 n, (3 * (2*m+k)) := by
          unfold P
          apply prod_congr rfl
          intro k _
          omega
        rw [this, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      have e2 : ∀ j, (2*m)! * ∏ k ∈ Icc 1 j, (2*m+k) = (2*m+j)! := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih,
            show 2*m+(j+1) = (2*m+j)+1 by omega, Nat.factorial_succ (2*m+j), mul_comm]
      have e3 := e2 n
      rw [show 2*m+n = 5*m by omega] at e3
      rw [e1, ← e3]; ring
    have big : (9*m)! * (6*m)! * (5*m)! ∣ (18*m)! * (2*m)! := by
      have a1 : (9*m)! * (6*m)! * (5*m)! ≠ 0 :=
        mul_ne_zero (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _)
      have a2 : (18*m)! * (2*m)! ≠ 0 := mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)
      rw [← Nat.factorization_prime_le_iff_dvd a1 a2]
      intro r hr
      have fac' : ∀ x, x ≤ 18*n → (x)!.factorization r = ∑ i ∈ Ico 1 B, x / r^i := by
        intro x hx
        apply Nat.factorization_factorial hr
        exact lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
      rw [Nat.factorization_mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _),
        Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
        Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
      rw [fac' (9*m) (by omega), fac' (6*m) (by omega), fac' (5*m) (by omega),
        fac' (18*m) (by omega), fac' (2*m) (by omega)]
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      exact key2 m _ (pow_pos hr.pos _)
    have goal : (3*n)! * (2*n)! * P n ∣ (6*n)! * 3^n := by
      apply Nat.dvd_of_mul_dvd_mul_right (factorial_pos (2*m))
      have l : (3*n)! * (2*n)! * P n * (2*m)! = (9*m)! * (6*m)! * (5*m)! * 3^n := by
        rw [mul_assoc, hP, show 3*n = 9*m by omega, show 2*n = 6*m by omega]; ring
      have r : (6*n)! * 3^n * (2*m)! = (18*m)! * (2*m)! * 3^n := by
        rw [show 6*n = 18*m by omega]; ring
      rw [l, r]
      exact mul_dvd_mul_right big _
    exact (Nat.factorization_prime_le_iff_dvd hD hN).mpr goal p hp
  · rw [Nat.factorization_mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (P_ne n),
      Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
      Nat.factorization_mul (factorial_ne_zero _) (pow_ne_zero _ (by norm_num))]
    simp only [Finsupp.add_apply]
    by_cases hp3 : p = 3
    · have hn3 : ¬ 3 ∣ n := fun h => h3 ⟨hp3, h⟩
      have z : (P n).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        unfold P at hd
        obtain ⟨k, _, hk⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
        rw [hp3] at hk
        omega
      have dv : (3*n)! * (2*n)! ∣ (6*n)! :=
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
          (Nat.factorial_dvd_factorial (by omega))
      have := (Nat.factorization_prime_le_iff_dvd
        (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _)).mpr dv p hp
      rw [Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _)] at this
      simp only [Finsupp.add_apply] at this
      omega
    · have hPf : (P n).factorization p
          = ∑ i ∈ Ico 1 B, ((Icc 1 n).filter (fun k => p^i ∣ 2*n+3*k)).card := by
        have ne : ∀ k ∈ Icc 1 n, 2*n+3*k ≠ 0 := by
          intro k hk; rw [mem_Icc] at hk; omega
        have each : ∀ k ∈ Icc 1 n, (2*n+3*k).factorization p
            = ∑ i ∈ Ico 1 B, if p^i ∣ 2*n+3*k then 1 else 0 := by
          intro k hk
          have hle : 2*n+3*k ≤ P n := by
            apply Nat.le_of_dvd (Nat.pos_of_ne_zero (P_ne n))
            exact dvd_prod_of_mem (fun k => 2*n+3*k) hk
          rw [← Finset.card_filter]
          have : (Ico 1 B).filter (fun i => p^i ∣ 2*n+3*k)
              = Ico 1 ((2*n+3*k).factorization p + 1) := by
            ext i
            simp only [mem_filter, mem_Ico]
            rw [hp.pow_dvd_iff_le_factorization (ne k hk)]
            have := Nat.factorization_lt p (ne k hk)
            omega
          rw [this, Nat.card_Ico, Nat.add_sub_cancel]
        unfold P
        rw [Nat.factorization_prod_apply ne]
        unfold P at each
        rw [sum_congr rfl each, sum_comm]
        apply sum_congr rfl
        intro i _
        rw [Finset.card_filter]
      rw [fac (3*n) (by omega), fac (2*n) (by omega), fac (6*n) (by omega), hPf]
      refine le_trans ?_ (Nat.le_add_right _ _)
      simp only [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have cop : Nat.Coprime (p^i) 3 :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)
      have := key1 n (p^i) (pow_pos hp.pos _) cop
      omega

end BdA295

open BdA295 in
theorem solution : type_of% @_root_.OeisA295445.a_div3_integer := by
  intro n
  obtain ⟨z, hz⟩ := main_dvd n
  refine ⟨(z:ℤ), ?_⟩
  have G : ∀ x : ℝ, 0 ≤ x → ∀ j : ℕ,
      Real.Gamma (x + j + 1) = Real.Gamma (x+1) * ∏ k ∈ Finset.Icc 1 j, (x + k) := by
    intro x hx j
    induction j with
    | zero => simp
    | succ j ih =>
      have hne : x + (j:ℝ) + 1 ≠ 0 := by positivity
      rw [Finset.prod_Icc_succ_top (by omega)]
      push_cast
      rw [show x + ((j:ℝ)+1) + 1 = (x + j + 1) + 1 by ring, Real.Gamma_add_one hne, ih]
      ring
  have h5 : Real.Gamma (5*(n:ℝ)/3 + 1) = Real.Gamma (2*(n:ℝ)/3+1) * ((P n : ℝ) / 3^n) := by
    have := G (2*(n:ℝ)/3) (by positivity) n
    rw [show 2*(n:ℝ)/3 + n + 1 = 5*(n:ℝ)/3 + 1 by ring] at this
    rw [this]
    congr 1
    have : ∀ k ∈ Finset.Icc 1 n, (2*(n:ℝ)/3 + k) = ((2*n+3*k : ℕ) : ℝ) / 3 := by
      intro k _; push_cast; ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
    unfold P
    rw [Nat.cast_prod]
  have fn : ∀ c : ℕ, OeisA295445.fact ((c:ℝ)*(n:ℝ)) = ((c*n)! : ℝ) := by
    intro c
    unfold OeisA295445.fact
    rw [← Nat.cast_mul, Real.Gamma_nat_eq_factorial]
  have f6 := fn 6
  have f3 := fn 3
  have f2 := fn 2
  push_cast [Nat.cast_ofNat] at f6 f3 f2
  rw [f6, f3, f2]
  unfold OeisA295445.fact
  rw [h5]
  have g : Real.Gamma (2*(n:ℝ)/3+1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have p0 : (P n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P_ne n)
  have a3 : ((3*n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero _)
  have a2 : ((2*n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_ne_zero _)
  have hzR : ((6*n)! : ℝ) * 3^n = ((3*n)! : ℝ) * ((2*n)! : ℝ) * (P n : ℝ) * z := by
    exact_mod_cast hz
  rw [Int.cast_natCast]
  field_simp
  linear_combination hzR
