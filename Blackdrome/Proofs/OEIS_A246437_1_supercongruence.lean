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
import Blackdrome.Statements.OEIS_A246437_1

namespace BdrA246437

open Finset OeisA246437

def U (p c : ℕ) : ℕ := ∏ j ∈ (range (p * c)).filter (fun j => ¬ p ∣ j), j

lemma U_succ (p m : ℕ) (hp : 0 < p) : U p (m + 1) = U p m * ∏ i ∈ range (p - 1), (p * m + (i + 1)) := by
  unfold U
  rw [prod_filter, prod_filter, show p * (m+1) = p * m + p by ring, prod_range_add]
  congr 1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [prod_range_succ', Nat.add_sub_cancel]
  have h0 : (q+1) ∣ (q+1) * m + 0 := by simp
  rw [if_neg (not_not.mpr h0), mul_one]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [if_pos]
  rw [Nat.dvd_add_right (dvd_mul_right _ _)]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma fact_eq (p m : ℕ) (hp : 0 < p) : (p * m).factorial = p ^ m * m.factorial * U p m := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    have h : (p * (m+1)).factorial = (p*m).factorial * ∏ i ∈ range p, (p * m + (i+1)) := by
      have h' : ∀ q, (p*m+q).factorial = (p*m).factorial * ∏ i ∈ range q, (p*m+(i+1)) := by
        intro q
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [← add_assoc, Nat.factorial_succ, ihq, prod_range_succ]
          ring
      rw [show p * (m+1) = p * m + p by ring]
      exact h' p
    have h2 : ∏ i ∈ range p, (p * m + (i+1))
        = (∏ i ∈ range (p-1), (p * m + (i+1))) * (p * (m+1)) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [prod_range_succ, Nat.add_sub_cancel]
      ring
    rw [h, h2, ih, U_succ p m hp, Nat.factorial_succ, pow_succ]
    ring

lemma choose_U (p a b : ℕ) (hp : 0 < p) (hab : b ≤ a) :
    (p*a).choose (p*b) * (U p b * U p (a-b)) = a.choose b * U p a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hab)
  rw [← Nat.mul_sub, fact_eq p a hp, fact_eq p b hp, fact_eq p (a-b) hp] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hab
  have hpow : p ^ a = p ^ b * p ^ (a-b) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < p ^ a * b.factorial * (a-b).factorial := by
    have := Nat.factorial_pos b
    have := Nat.factorial_pos (a-b)
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ a * b.factorial * (a-b).factorial * ((p*a).choose (p*b) * (U p b * U p (a-b)))
      = (p*a).choose (p*b) * (p ^ b * b.factorial * U p b)
          * (p ^ (a-b) * (a-b).factorial * U p (a-b)) := by rw [hpow]; ring
    _ = p ^ a * a.factorial * U p a := h1
    _ = _ := by rw [← h2]; ring

lemma prod_sq_zero {R : Type*} [CommRing R] (t : R) (ht : t * t = 0) (S : Finset ℕ) (w : ℕ → R) :
    ∏ j ∈ S, (1 + t * w j) = 1 + t * ∑ j ∈ S, w j := by
  induction S using Finset.induction with
  | empty => simp
  | insert x S hx ih =>
    rw [prod_insert hx, sum_insert hx, ih]
    linear_combination (w x * ∑ j ∈ S, w j) * ht

lemma U_cong (p a b s : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (hab : b ≤ a)
    (ha : p ^ s ∣ a) (hb : p ^ s ∣ b) :
    ((p : ℤ) ^ (2*s+2)) ∣ (U p a : ℤ) - (U p b : ℤ) * (U p (a-b) : ℤ) := by
  have key : (U p a : ZMod (p^(2*s+2))) = (U p b : ZMod (p^(2*s+2))) * (U p (a-b) : ZMod (p^(2*s+2))) := by
    set c := a - b with hc
    have hcd : p ^ s ∣ c := Nat.dvd_sub ha hb
    set S := (range (p * c)).filter (fun j => ¬ p ∣ j) with hS
    have hsplit : U p a = U p b * ∏ j ∈ S, (p * b + j) := by
      unfold U
      rw [hS, prod_filter, prod_filter, prod_filter,
        show p * a = p * b + p * c by rw [← mul_add]; congr 1; omega, prod_range_add]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      simp only [Nat.dvd_add_right (dvd_mul_right p b)]
    have hunit : ∀ j, ¬ p ∣ j → (j : ZMod (p^(2*s+2))) * (j : ZMod (p^(2*s+2)))⁻¹ = 1 := by
      intro j hj
      apply ZMod.coe_mul_inv_eq_one
      exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.mpr hj).symm)
    have hzero : ∀ x : ℕ, p^(2*s+2) ∣ x → (x : ZMod (p^(2*s+2))) = 0 := fun x hx =>
      (ZMod.natCast_eq_zero_iff _ _).mpr hx
    set t : ZMod (p^(2*s+2)) := ((p * b : ℕ) : ZMod (p^(2*s+2))) with ht
    have htt : t * t = 0 := by
      rw [ht, ← Nat.cast_mul]
      apply hzero
      obtain ⟨b', hb'⟩ := hb
      exact ⟨b' * b', by rw [hb']; ring⟩
    set w : ℕ → ZMod (p^(2*s+2)) := fun j => (j : ZMod (p^(2*s+2)))⁻¹ with hw
    have hsum : t * ∑ j ∈ S, w j = 0 := by
      have hmem : ∀ j ∈ S, p * c - j ∈ S ∧ j ≤ p * c := by
        intro j hj
        rw [hS, mem_filter, mem_range] at hj
        have hj0 : j ≠ 0 := fun h => hj.2 (h ▸ dvd_zero p)
        refine ⟨?_, hj.1.le⟩
        rw [hS, mem_filter, mem_range]
        refine ⟨by omega, fun h => hj.2 ?_⟩
        have := Nat.dvd_sub (dvd_mul_right p c) h
        rwa [Nat.sub_sub_self hj.1.le] at this
      have hrefl : ∑ j ∈ S, w (p * c - j) = ∑ j ∈ S, w j := by
        refine sum_nbij' (fun j => p * c - j) (fun j => p * c - j) ?_ ?_ ?_ ?_ ?_
        · exact fun j hj => (hmem j hj).1
        · exact fun j hj => (hmem j hj).1
        · exact fun j hj => Nat.sub_sub_self (hmem j hj).2
        · exact fun j hj => Nat.sub_sub_self (hmem j hj).2
        · exact fun j _ => rfl
      have h2 : (2 : ZMod (p^(2*s+2))) * (t * ∑ j ∈ S, w j) = 0 := by
        have : (2 : ZMod (p^(2*s+2))) * (t * ∑ j ∈ S, w j)
            = ∑ j ∈ S, t * (w j + w (p * c - j)) := by
          rw [← mul_sum, sum_add_distrib, hrefl]; ring
        rw [this]
        refine sum_eq_zero fun j hj => ?_
        have hj1 : ¬ p ∣ j := (mem_filter.mp hj).2
        have hj2 : ¬ p ∣ p * c - j := (mem_filter.mp (hmem j hj).1).2
        have e1 := hunit j hj1
        have e2 := hunit _ hj2
        have hadd : w j + w (p * c - j) = ((p * c : ℕ) : ZMod (p^(2*s+2))) * (w j * w (p*c - j)) := by
          have : ((p * c : ℕ) : ZMod (p^(2*s+2))) = (j : ZMod (p^(2*s+2))) + ((p*c - j : ℕ) : ZMod (p^(2*s+2))) := by
            rw [← Nat.cast_add, Nat.add_sub_cancel' (hmem j hj).2]
          rw [this]
          simp only [hw]
          linear_combination (-(((p*c-j : ℕ) : ZMod (p^(2*s+2)))⁻¹)) * e1
            - ((j : ZMod (p^(2*s+2)))⁻¹) * e2
        have htc : t * ((p * c : ℕ) : ZMod (p^(2*s+2))) = 0 := by
          rw [ht, ← Nat.cast_mul]
          apply hzero
          obtain ⟨b', hb'⟩ := hb
          obtain ⟨c', hc'⟩ := hcd
          exact ⟨b' * c', by rw [hb', hc']; ring⟩
        rw [hadd, ← mul_assoc, htc, zero_mul]
      have h2u : ((2 : ℕ) : ZMod (p^(2*s+2))) * ((2:ℕ) : ZMod (p^(2*s+2)))⁻¹ = 1 := by
        apply hunit
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega
      rw [Nat.cast_ofNat] at h2u
      linear_combination ((2 : ZMod (p^(2*s+2)))⁻¹) * h2 - (t * ∑ j ∈ S, w j) * h2u
    have hprod : ∏ j ∈ S, ((p * b + j : ℕ) : ZMod (p^(2*s+2))) = (U p c : ZMod (p^(2*s+2))) := by
      have : ∀ j ∈ S, ((p * b + j : ℕ) : ZMod (p^(2*s+2))) = (j : ZMod (p^(2*s+2))) * (1 + t * w j) := by
        intro j hj
        have e1 := hunit j (mem_filter.mp hj).2
        rw [Nat.cast_add, ← ht]
        simp only [hw]
        linear_combination (-t) * e1
      rw [prod_congr rfl this, prod_mul_distrib, prod_sq_zero t htt, hsum, add_zero, mul_one]
      unfold U
      rw [← hS, Nat.cast_prod]
    rw [hsplit, Nat.cast_mul, Nat.cast_prod, hprod]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((U p a : ℤ) - (U p b : ℤ) * (U p (a-b) : ℤ)) (p^(2*s+2))).mp
    (by push_cast; rw [key, sub_self])
  exact_mod_cast this

lemma tri_coeff (n : ℕ) : tri n = ((1 + Polynomial.X + Polynomial.X^2 : Polynomial ℤ)^n).coeff n := by
  have h : (1 + Polynomial.X + Polynomial.X^2 : Polynomial ℤ)^n
      = ∑ m ∈ range (n+1), (Polynomial.X^m * (1 + Polynomial.X)^m) * Polynomial.C (n.choose m : ℤ) := by
    rw [show (1 + Polynomial.X + Polynomial.X^2 : Polynomial ℤ)
      = Polynomial.X * (1 + Polynomial.X) + 1 by ring, add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, mul_pow, map_natCast]
  rw [h, Polynomial.finset_sum_coeff]
  have h2 : ∀ m ∈ range (n+1), ((Polynomial.X^m * (1 + Polynomial.X)^m) * Polynomial.C (n.choose m : ℤ)
      : Polynomial ℤ).coeff n = (n.choose m : ℤ) * (m.choose (n-m) : ℤ) := by
    intro m hm
    rw [mem_range] at hm
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_mul', if_pos (by omega),
      Polynomial.coeff_one_add_X_pow, mul_comm]
  rw [sum_congr rfl h2, ← sum_range_reflect]
  unfold tri
  symm
  rw [← sum_subset (s₁ := range (n/2+1)) (range_mono (by omega))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have e1 : n + 1 - 1 - j = n - j := by omega
    have e2 : n - (n - j) = j := by omega
    rw [e1, e2]
    have := Nat.choose_mul (n := n) (k := 2*j) (s := j) (by omega)
    have e3 : 2 * j - j = j := by omega
    rw [e3] at this
    have e4 : n.choose (n-j) = n.choose j := Nat.choose_symm (by omega)
    have e5 : (n-j).choose j * n.choose j = n.choose (2*j) * (2*j).choose j := by
      rw [this, mul_comm]
    rw [e4]
    exact_mod_cast (mul_comm _ _).trans e5
  · intro j hj hj'
    rw [mem_range] at hj hj'
    have : (n + 1 - 1 - j).choose (n - (n + 1 - 1 - j)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; simp

def T (n j : ℕ) : ℤ := (-1)^j * (n.choose j : ℤ) * ((2*n - 3*j - 1).choose (n - 3*j) : ℤ)

lemma tri_alt (n : ℕ) (hn : 0 < n) : tri n = ∑ j ∈ range (n/3+1), T n j := by
  rw [tri_coeff]
  obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  set G : PowerSeries ℤ := (PowerSeries.invOneSubPow ℤ n).val with hG
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ)^n * G = 1 := by
    rw [hG, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ n).inv_val
  have hGc : ∀ m, PowerSeries.coeff m G = ((d+m).choose d : ℤ) := by
    intro m
    rw [hG, hd, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  have hfac : ((1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries ℤ))^n
      = (1 - PowerSeries.X^3)^n * G := by
    have : (1 - PowerSeries.X^3 : PowerSeries ℤ)
        = (1 + PowerSeries.X + PowerSeries.X^2) * (1 - PowerSeries.X) := by ring
    rw [this, mul_pow, mul_assoc, hinv, mul_one]
  have hcoe : (((1 + Polynomial.X + Polynomial.X^2 : Polynomial ℤ)^n).coeff n)
      = PowerSeries.coeff n (((1 + PowerSeries.X + PowerSeries.X^2 : PowerSeries ℤ))^n) := by
    rw [← Polynomial.coeff_coe]
    push_cast
    rfl
  have hexp : (1 - PowerSeries.X^3 : PowerSeries ℤ)^n
      = ∑ j ∈ range (n+1), PowerSeries.C ((-1)^j * (n.choose j : ℤ)) * PowerSeries.X^(3*j) := by
    rw [show (1 - PowerSeries.X^3 : PowerSeries ℤ) = -PowerSeries.X^3 + 1 by ring, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hcoe, hfac, hexp, sum_mul, map_sum]
  symm
  rw [← sum_subset (s₁ := range (n/3+1)) (s₂ := range (n+1)) (range_mono (by omega))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega), hGc]
    unfold T
    have e : (d + (n - 3*j)).choose d = (2*n - 3*j - 1).choose (n - 3*j) := by
      rw [Nat.choose_symm_add]
      congr 1
      omega
    rw [e]
  · intro j _ hj'
    rw [mem_range] at hj'
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]

lemma cancel_pow (p r e x y : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) (hr : r ≤ e)
    (h : p^e ∣ (p^r * x) * y) : p^(e-r) ∣ y := by
  have h1 : p^r * p^(e-r) ∣ p^r * (x * y) := by
    rw [← pow_add, Nat.add_sub_cancel' hr, ← mul_assoc]; exact h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r) h1
  exact (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hx)).dvd_of_dvd_mul_left h2

lemma absorb (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    m * (m-1).choose (N-1) = N * m.choose N := by
  have := Nat.add_one_mul_choose_eq (m-1) (N-1)
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hN] at this
  rw [this, mul_comm]

lemma absorb' (N j : ℕ) (hN : 0 < N) (hj : 3*j ≤ N) :
    (2*N-3*j) * (2*N-3*j-1).choose (N-3*j) = N * (2*N-3*j).choose N := by
  have e : (2*N-3*j-1).choose (N-3*j) = (2*N-3*j-1).choose (N-1) :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e, absorb _ _ (by omega) hN]

lemma bad_term (p k n j : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (hn : 0 < n)
    (hj : 3*j ≤ n * p^k) (hpj : ¬ p ∣ j) : (p:ℤ)^(2*k) ∣ T (n*p^k) j := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  set N := n * p^k with hN
  have hN0 : 0 < N := Nat.mul_pos hn (pow_pos hp.pos k)
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => hpj (h ▸ dvd_zero p)
  have hpN : p^k ∣ N := dvd_mul_left _ _
  have h1 : p^k ∣ N.choose j := by
    have h : p^k ∣ (p^0 * j) * N.choose j := by
      rw [pow_zero, one_mul, ← absorb N j hN0 hj0]
      exact hpN.mul_right _
    simpa using cancel_pow p 0 k j _ hp hpj (Nat.zero_le _) h
  have h2 : p^k ∣ (2*N-3*j-1).choose (N-3*j) := by
    have hnd : ¬ p ∣ 2*N-3*j := by
      intro h
      have hpN' : p ∣ 2*N := (dvd_trans (dvd_pow_self p (by omega)) hpN).mul_left 2
      have h3 : p ∣ 3*j := by
        have := Nat.dvd_sub hpN' h
        rwa [Nat.sub_sub_self (by omega)] at this
      rcases hp.dvd_mul.mp h3 with h4 | h4
      · have := Nat.le_of_dvd (by norm_num) h4; omega
      · exact hpj h4
    have h : p^k ∣ (p^0 * (2*N-3*j)) * (2*N-3*j-1).choose (N-3*j) := by
      rw [pow_zero, one_mul, absorb' N j hN0 hj]
      exact hpN.mul_right _
    simpa using cancel_pow p 0 k _ _ hp hnd (Nat.zero_le _) h
  unfold T
  rw [two_mul, pow_add]
  exact mul_dvd_mul (Dvd.dvd.mul_left (by exact_mod_cast h1) _) (by exact_mod_cast h2)

lemma good_term (p k M i : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (hk : 0 < k) (hM : 0 < M)
    (hpM : p^(k-1) ∣ M) (hi : 3*i ≤ M) : (p:ℤ)^(2*k) ∣ T (p*M) (p*i) - T M i := by
  obtain ⟨s, hs, hsi, hA, hB⟩ : ∃ s, s ≤ k-1 ∧ p^s ∣ i ∧ p^(k-1-s) ∣ M.choose i ∧
      p^(k-1-s) ∣ (2*M-3*i-1).choose (M-3*i) := by
    by_cases h : p^(k-1) ∣ i
    · exact ⟨k-1, le_rfl, h, by simp, by simp⟩
    · have hi0 : i ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
      obtain ⟨r, i', hi', hir⟩ : ∃ r i', ¬ p ∣ i' ∧ i = p^r * i' :=
        ⟨i.factorization p, i / p^(i.factorization p), Nat.not_dvd_ordCompl hp hi0,
          (Nat.ordProj_mul_ordCompl_eq_self i p).symm⟩
      have hr : r < k-1 := by
        by_contra hc
        exact h (hir ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)
      refine ⟨r, hr.le, hir ▸ dvd_mul_right _ _, ?_, ?_⟩
      · apply cancel_pow p r (k-1) i' _ hp hi' hr.le
        rw [← hir, ← absorb M i hM (Nat.pos_of_ne_zero hi0)]
        exact hpM.mul_right _
      · obtain ⟨M', hM'⟩ : p^r ∣ M := dvd_trans (pow_dvd_pow p hr.le) hpM
        have hpM' : p ∣ M' := by
          have : p^r * p ∣ p^r * M' := by
            rw [← pow_succ, ← hM']; exact dvd_trans (pow_dvd_pow p (by omega)) hpM
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r) this
        have hm : 2*M - 3*i = p^r * (2*M' - 3*i') := by
          rw [Nat.mul_sub, hM', hir]; congr 1 <;> ring
        have hle : 3*i' ≤ M' := by
          have : p^r * (3*i') ≤ p^r * M' := by
            rw [← hM', show p^r * (3*i') = 3 * (p^r * i') by ring, ← hir]; exact hi
          exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos r)
        have hnd : ¬ p ∣ 2*M' - 3*i' := by
          intro h
          have h3 : p ∣ 3*i' := by
            have := Nat.dvd_sub (hpM'.mul_left 2) h
            rwa [Nat.sub_sub_self (by omega)] at this
          rcases hp.dvd_mul.mp h3 with h4 | h4
          · have := Nat.le_of_dvd (by norm_num) h4; omega
          · exact hi' h4
        apply cancel_pow p r (k-1) _ _ hp hnd hr.le
        rw [← hm, absorb' M i hM hi]
        exact hpM.mul_right _
  have hsM : p^s ∣ M := dvd_trans (pow_dvd_pow p hs) hpM
  set m := 2*M - 3*i with hm
  have hm0 : 0 < m := by omega
  have hMm : M ≤ m := by omega
  have hiM : i ≤ M := by omega
  have hsm : p^s ∣ m := Nat.dvd_sub (hsM.mul_left 2) (hsi.mul_left 3)
  have c1 := choose_U p M i hp.pos hiM
  have c2 := choose_U p m M hp.pos hMm
  have d1 := U_cong p M i s hp hp3 hiM hsM hsi
  have d2 := U_cong p m M s hp hp3 hMm hsm hsM
  have epm : 2*(p*M) - 3*(p*i) = p*m := by
    rw [hm, Nat.mul_sub]; congr 1 <;> ring
  have a1 := absorb' (p*M) (p*i) (Nat.mul_pos hp.pos hM)
    (by rw [show 3*(p*i) = p*(3*i) by ring]; exact Nat.mul_le_mul_left p hi)
  rw [epm] at a1
  have a2 := absorb' M i hM hi
  rw [← hm] at a2
  set B' := (p*m-1).choose (p*M - 3*(p*i)) with hB'
  set B := (m-1).choose (M-3*i) with hBd
  have a1' : m * B' = M * (p*m).choose (p*M) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc, a1, mul_assoc]
  set V1 := U p i * U p (M-i) with hV1
  set V2 := U p M * U p (m-M) with hV2
  have main : (((p*M).choose (p*i) : ℤ) * B' - (M.choose i : ℤ) * B) * ((V1:ℤ) * V2)
      = ((M.choose i : ℤ) * B) * ((U p M : ℤ) * U p m - (V1:ℤ) * V2) := by
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by exact_mod_cast hm0.ne')
    have z1 : ((p*M).choose (p*i) : ℤ) * V1 = (M.choose i : ℤ) * U p M := by exact_mod_cast c1
    have z2 : ((p*m).choose (p*M) : ℤ) * V2 = (m.choose M : ℤ) * U p m := by exact_mod_cast c2
    have z3 : (m:ℤ) * B' = M * (p*m).choose (p*M) := by exact_mod_cast a1'
    have z4 : (m:ℤ) * B = M * m.choose M := by exact_mod_cast a2
    linear_combination (((p*M).choose (p*i) : ℤ) * V1 * V2) * z3
      + ((M:ℤ) * (p*m).choose (p*M) * V2) * z1
      + ((M:ℤ) * (M.choose i) * U p M) * z2
      - ((M.choose i : ℤ) * U p M * U p m) * z4
  have hdiff : (p:ℤ)^(2*s+2) ∣ (U p M : ℤ) * U p m - (V1:ℤ) * V2 := by
    have : (U p M : ℤ) * U p m - (V1:ℤ) * V2
        = ((U p M : ℤ) - (U p i : ℤ) * U p (M-i)) * U p m
          + (V1:ℤ) * ((U p m : ℤ) - (U p M : ℤ) * U p (m-M)) := by
      rw [hV1, hV2]; push_cast; ring
    rw [this]
    exact dvd_add (d1.mul_right _) (d2.mul_left _)
  have hAB : (p:ℤ)^(2*(k-1-s)) ∣ (M.choose i : ℤ) * B := by
    rw [two_mul, pow_add]
    exact mul_dvd_mul (by exact_mod_cast hA) (by exact_mod_cast hB)
  have htot : (p:ℤ)^(2*k) ∣ (((p*M).choose (p*i) : ℤ) * B' - (M.choose i : ℤ) * B) * ((V1:ℤ) * V2) := by
    rw [main, show 2*k = 2*(k-1-s) + (2*s+2) by omega, pow_add]
    exact mul_dvd_mul hAB hdiff
  have hU : ∀ c, ¬ p ∣ U p c := by
    intro c h
    unfold U at h
    obtain ⟨j, hj, hd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h
    exact (mem_filter.mp hj).2 hd
  have hcop : IsCoprime ((p:ℤ)^(2*k)) ((V1:ℤ) * V2) := by
    have : Nat.Coprime (p^(2*k)) (V1 * V2) := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd, hV1, hV2]
      simp only [hp.dvd_mul, not_or]
      exact ⟨⟨hU _, hU _⟩, hU _, hU _⟩
    have := Nat.isCoprime_iff_coprime.mpr this
    push_cast at this ⊢
    exact this
  have hfin := hcop.dvd_of_dvd_mul_right htot
  have hsign : (-1:ℤ)^(p*i) = (-1)^i := by
    rw [pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
  have : T (p*M) (p*i) - T M i
      = (-1)^i * (((p*M).choose (p*i) : ℤ) * B' - (M.choose i : ℤ) * B) := by
    unfold T
    rw [hsign, epm, ← hm, ← hB', ← hBd]
    ring
  rw [this]
  exact hfin.mul_left _

lemma tri_cong (p : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (p:ℤ)^(2*k) ∣ tri (n * p^k) - tri (n * p^(k-1)) := by
  set M := n * p^(k-1) with hMd
  have hM : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hNM : n * p^k = p * M := by
    have : p^k = p * p^(k-1) := by rw [← pow_succ']; congr 1; omega
    rw [hMd, this]; ring
  have hN : 0 < n * p^k := Nat.mul_pos hn (pow_pos hp.pos _)
  rw [tri_alt _ hN, tri_alt _ hM,
    ← sum_filter_add_sum_filter_not (range (n*p^k/3+1)) (fun j => p ∣ j)]
  have himg : (range (n*p^k/3+1)).filter (fun j => p ∣ j) = (range (M/3+1)).image (fun i => p*i) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      have : p * (3*i) ≤ p * M := by
        rw [← hNM, show p * (3*i) = 3 * (p*i) by ring]; omega
      have := Nat.le_of_mul_le_mul_left this hp.pos
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      have : p * (3*i) ≤ p * M := Nat.mul_le_mul_left p (by omega)
      rw [← hNM, show p * (3*i) = 3 * (p*i) by ring] at this
      omega
  rw [himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), add_sub_right_comm,
    ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun i hi => ?_) (dvd_sum fun j hj => ?_)
  · rw [mem_range] at hi
    rw [hNM]
    exact good_term p k M i hp hp3 hk hM (dvd_mul_left _ _) (by omega)
  · rw [mem_filter, mem_range] at hj
    exact bad_term p k n j hp hp3 hn (by omega) hj.2

lemma tri_odd (n : ℕ) : (2:ℤ) ∣ (-1)^n + tri n := by
  have h1 : (2:ℤ) ∣ tri n - 1 := by
    unfold tri
    rw [sum_range_succ']
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine dvd_sum fun i _ => Dvd.dvd.mul_left ?_ _
    have := Nat.two_dvd_centralBinom_of_one_le (n := i+1) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    exact_mod_cast this
  have h2 : (2:ℤ) ∣ (-1)^n + 1 := by
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] <;> norm_num
  have := dvd_add h1 h2
  rwa [show tri n - 1 + ((-1)^n + 1) = (-1)^n + tri n by ring] at this

end BdrA246437

open BdrA246437 OeisA246437 in
theorem solution : type_of% @_root_.OeisA246437.supercongruence := by
  intro p hp hp3 n k hn hk
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have h := tri_cong p hp hp3 n k hn hk
  have hodd := hp.odd_of_ne_two (by omega)
  have hsign : (-1:ℤ)^(n*p^k) = (-1)^(n*p^(k-1)) := by
    rw [pow_mul', pow_mul', (hodd.pow).neg_one_pow, (hodd.pow).neg_one_pow]
  have e1 := Int.mul_ediv_cancel' (tri_odd (n*p^k))
  have e2 := Int.mul_ediv_cancel' (tri_odd (n*p^(k-1)))
  have h2 : (p:ℤ)^(2*k) ∣ 2 * (a (n*p^k) - a (n*p^(k-1))) := by
    have : 2 * (a (n*p^k) - a (n*p^(k-1))) = tri (n*p^k) - tri (n*p^(k-1)) := by
      unfold a
      rw [mul_sub, e1, e2, hsign]; ring
    rw [this]; exact h
  have hcop : IsCoprime ((p:ℤ)^(2*k)) 2 := by
    have : Nat.Coprime (p^(2*k)) 2 := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have := Nat.isCoprime_iff_coprime.mpr this
    push_cast at this
    exact this
  exact hcop.dvd_of_dvd_mul_left h2
