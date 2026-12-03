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

import Blackdrome.Statements.OEIS_A373312_1

public import Blackdrome.Statements.OEIS_A373312_1

open PowerSeries OeisA373312

namespace BdrSol

noncomputable def U (s : ℕ) : ℤ⟦X⟧ := invOfUnit (1 - X ^ s) 1

lemma U_mul (s : ℕ) (hs : 1 ≤ s) : (1 - X ^ s : ℤ⟦X⟧) * U s = 1 := by
  apply mul_invOfUnit
  have : s ≠ 0 := by omega
  simp [this]

def Rep (D : ℕ) (q : List ℤ) (Q : ℤ⟦X⟧) : Prop := ∀ i ≤ D, q.getD i 0 = coeff i Q

lemma getD_map_range (D i : ℕ) (f : ℕ → ℤ) (h : i ≤ D) :
    ((List.range (D + 1)).map f).getD i 0 = f i := by
  have h' : i < D + 1 := by omega
  simp [List.getD_eq_getElem?_getD, h']

lemma rep_divOne (D s : ℕ) (hs : 1 ≤ s) (q : List ℤ) (Q : ℤ⟦X⟧) (h : Rep D q Q) :
    Rep D (divOne D s q) (Q * U s) := by
  let R : ℤ⟦X⟧ := mk fun i => ∑ j ∈ Finset.range (i / s + 1), coeff (i - s * j) Q
  have hR : R * (1 - X ^ s) = Q := by
    ext i
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
    simp only [R, coeff_mk]
    split_ifs with hi
    · have hd : i / s = (i - s) / s + 1 := Nat.div_eq_sub_div hs hi
      rw [Finset.sum_range_succ' _ (i / s), hd]
      have : ∀ j, i - s * (j + 1) = i - s - s * j := by
        intro j; rw [Nat.mul_add, mul_one]; omega
      simp only [this, mul_zero, Nat.sub_zero]
      ring
    · have : i / s = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
  have hR' : R = Q * U s := by
    rw [← hR, mul_assoc, U_mul s hs, mul_one]
  intro i hi
  rw [← hR']
  unfold divOne
  rw [getD_map_range D i _ hi]
  simp only [R, coeff_mk]
  exact Finset.sum_congr rfl fun j _ => h _ (by omega)

lemma rep_inner (D s : ℕ) (hs : 1 ≤ s) (q : List ℤ) (Q : ℤ⟦X⟧) (h : Rep D q Q) (m : ℕ) :
    Rep D ((List.range m).foldl (fun r _ => divOne D s r) q) (Q * U s ^ m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, pow_succ, ← mul_assoc]
    exact rep_divOne D s hs _ _ ih

lemma rep_prodInv (D n : ℕ) :
    Rep D (prodInv D n) (∏ k ∈ Finset.range n, U (2 ^ k) ^ (2 * n)) := by
  unfold prodInv
  generalize hm : 2 * n = m
  have key : ∀ t, Rep D ((List.range t).foldl
      (fun q k => (List.range m).foldl (fun r _ => divOne D (2 ^ k) r) q)
      ((List.range (D + 1)).map fun i => if i = 0 then 1 else 0))
      (∏ k ∈ Finset.range t, U (2 ^ k) ^ m) := by
    intro t
    induction t with
    | zero =>
      intro i hi
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.prod_empty]
      rw [getD_map_range D i _ hi, coeff_one]
    | succ t ih =>
      rw [List.range_succ (n := t), List.foldl_append, Finset.prod_range_succ]
      exact rep_inner D (2 ^ t) Nat.one_le_two_pow _ _ ih m
  exact key n

noncomputable def b (f : ℤ⟦X⟧) (n : ℕ) : ℤ :=
  (if n = 1 then 1 else 0) - ∑ m : Fin n, b f m.1 * coeff n (f ^ m.1)
termination_by n
decreasing_by exact m.2

lemma coeff_X_mul_pow_self (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) (n : ℕ) :
    coeff n ((X * g) ^ n) = 1 := by
  rw [mul_pow]
  have := coeff_X_pow_mul (g ^ n) n 0
  rw [zero_add] at this
  rw [this, coeff_zero_eq_constantCoeff_apply, map_pow, hg, one_pow]

lemma b_spec (g : ℤ⟦X⟧) (hg : constantCoeff g = 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), b (X * g) m * coeff n ((X * g) ^ m) = if n = 1 then 1 else 0 := by
  rw [Finset.sum_range_succ, coeff_X_mul_pow_self g hg, mul_one]
  conv_lhs => arg 2; rw [b]
  rw [Fin.sum_univ_eq_sum_range (fun m => b (X * g) m * coeff n ((X * g) ^ m))]
  ring

lemma lagrange (g h : ℤ⟦X⟧) (hg : constantCoeff g = 1) (hgh : g * h = 1) (n : ℕ) (hn : 1 ≤ n) :
    coeff (n - 1) (h ^ n) = n * b (X * g) n := by
  set f := X * g with hf
  have hpow : ∀ k, g ^ k * h ^ k = 1 := fun k => by rw [← mul_pow, hgh, one_pow]

  have h1 : ∀ i < n, coeff i (∑ m ∈ Finset.range (n + 1),
      C (b f m) * (d⁄dX ℤ) (f ^ m)) = coeff i (1 : ℤ⟦X⟧) := by
    intro i hi
    have e : ∑ m ∈ Finset.range (n + 1), b f m * coeff (i + 1) (f ^ m)
        = if i + 1 = 1 then 1 else 0 := by
      rw [← b_spec g hg (i + 1)]
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      · intro x _ hx
        simp only [Finset.mem_range] at hx
        rw [← hf, mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [map_sum]
    simp only [coeff_C_mul, coeff_derivative, ← mul_assoc]
    rw [← Finset.sum_mul, e, coeff_one]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [if_neg (by omega), if_neg hi0, zero_mul]
  have h2 : coeff (n - 1) (h ^ n) = coeff (n - 1) ((∑ m ∈ Finset.range (n + 1),
      C (b f m) * (d⁄dX ℤ) (f ^ m)) * h ^ n) := by
    conv_lhs => rw [← one_mul (h ^ n)]
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [h1 p.1 (by omega)]
  rw [h2, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single n]
  ·
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [mul_assoc, coeff_C_mul, derivative_pow]
    have : ((k + 1 : ℕ) : ℤ⟦X⟧) * f ^ (k + 1 - 1) * (d⁄dX ℤ) f * h ^ (k + 1)
        = C ((k + 1 : ℕ) : ℤ) * (X ^ k * ((d⁄dX ℤ) f * h)) := by
      rw [map_natCast, Nat.add_sub_cancel, hf, mul_pow, pow_succ h]
      linear_combination (((k + 1 : ℕ) : ℤ⟦X⟧) * X ^ k * (d⁄dX ℤ) (X * g) * h) * hpow k
    rw [this, coeff_C_mul, Nat.add_sub_cancel]
    have e := coeff_X_pow_mul ((d⁄dX ℤ) f * h) k 0
    rw [zero_add] at e
    rw [e, coeff_zero_eq_constantCoeff_apply, map_mul]
    have hh : constantCoeff h = 1 := by
      have := congrArg constantCoeff hgh
      simpa [hg] using this
    have hd : constantCoeff ((d⁄dX ℤ) f) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, hf, coeff_succ_X_mul]
      simp [hg]
    rw [hh, hd]; ring
  · intro m hm hmn
    simp only [Finset.mem_range] at hm
    have hmn' : m < n := by omega
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, n = k + 1 + (j + 1) := ⟨n - k - 2, by omega⟩
    rw [mul_assoc, coeff_C_mul, derivative_pow]
    have : ((k + 1 : ℕ) : ℤ⟦X⟧) * f ^ (k + 1 - 1) * (d⁄dX ℤ) f * h ^ n
        = C ((k + 1 : ℕ) : ℤ) * (X ^ k * (h ^ (j + 1) + X * ((d⁄dX ℤ) g * h ^ (j + 2)))) := by
      have hd : (d⁄dX ℤ) f = g + X * (d⁄dX ℤ) g := by
        rw [hf, Derivation.leibniz, derivative_X]
        simp only [smul_eq_mul]; ring
      rw [map_natCast, Nat.add_sub_cancel, hd, hf, mul_pow,
        show h ^ n = h ^ k * h ^ (j + 2) by rw [← pow_add]; congr 1; omega,
        show h ^ (j + 1) = g * h ^ (j + 2) by
          rw [pow_succ' h (j + 1), ← mul_assoc, hgh, one_mul]]
      linear_combination (((k + 1 : ℕ) : ℤ⟦X⟧) * X ^ k * (g + X * (d⁄dX ℤ) g) * h ^ (j + 2)) * hpow k
    rw [this, coeff_C_mul]
    have e := coeff_X_pow_mul (h ^ (j + 1) + X * ((d⁄dX ℤ) g * h ^ (j + 2))) k (j + 1)
    rw [show n - 1 = j + 1 + k by omega, e, map_add, coeff_succ_X_mul]
    have dh : (d⁄dX ℤ) h = - ((d⁄dX ℤ) g * h ^ 2) := by
      have := congrArg (d⁄dX ℤ) hgh
      rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
      simp only [smul_eq_mul] at this
      linear_combination h * this - (d⁄dX ℤ) h * hgh
    have dp : (d⁄dX ℤ) (h ^ (j + 1))
        = - (C ((j + 1 : ℕ) : ℤ) * ((d⁄dX ℤ) g * h ^ (j + 2))) := by
      rw [derivative_pow, dh, map_natCast, Nat.add_sub_cancel]; ring
    have c := congrArg (coeff j) dp
    rw [coeff_derivative, map_neg, coeff_C_mul] at c
    have : coeff (j + 1) (h ^ (j + 1)) + coeff j ((d⁄dX ℤ) g * h ^ (j + 2)) = 0 := by
      have h0 : ((j : ℤ) + 1) * (coeff (j + 1) (h ^ (j + 1))
          + coeff j ((d⁄dX ℤ) g * h ^ (j + 2))) = 0 := by
        push_cast at c
        linear_combination c
      rcases mul_eq_zero.mp h0 with h3 | h3
      · omega
      · exact h3
    rw [this]; simp
  · intro hn'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn'

def P (m : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ m + 1 = 2 ^ k

open Classical in
noncomputable def c (m : ℕ) : ZMod 2 := if P m then 1 else 0

lemma P_even (i : ℕ) : ¬ P (2 * i) := by
  rintro ⟨k, hk, h⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ] at h; omega

lemma P_odd (i : ℕ) : P (2 * i + 1) ↔ i = 0 ∨ P i := by
  constructor
  · rintro ⟨k, hk, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ] at h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · left; simp at h; omega
    · right; exact ⟨j, hj, by omega⟩
  · rintro (rfl | ⟨k, hk, h⟩)
    · exact ⟨1, le_rfl, by norm_num⟩
    · exact ⟨k + 1, by omega, by rw [pow_succ]; omega⟩

lemma P_zero : ¬ P 0 := by simpa using P_even 0

open Classical in
lemma c_rec : (mk c : (ZMod 2)⟦X⟧) = X + X * (mk c) ^ 2 := by
  have sq : (mk c : (ZMod 2)⟦X⟧) ^ 2 = expand 2 two_ne_zero (mk c) := by
    have := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero (f := mk c)
    rw [ZMod.frobenius_zmod] at this
    exact this.symm
  rw [sq]
  ext m
  rcases m with _ | m
  · simp [c, P_zero]
  rw [map_add, coeff_succ_X_mul, coeff_mk, coeff_X]
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [coeff_expand_mul, coeff_mk]
    have e : c (2 * i + 1) = if i = 0 ∨ P i then 1 else 0 := by
      unfold c; exact if_congr (P_odd i) rfl rfl
    rw [e]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [c, P_zero]
    · have h1 : i ≠ 0 := by omega
      have h2 : 2 * i + 1 ≠ 1 := by omega
      simp [c, h1]
  · rw [coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]
    have : ¬ P (2 * i + 1 + 1) := by
      have := P_even (i + 1)
      rwa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
    simp [c, this]

lemma tele (N : ℕ) : (1 + X ^ 2) * ∏ k ∈ Finset.range N, ((1 - X ^ (2 ^ k)) ^ 2 : (ZMod 2)⟦X⟧)
    = 1 + X ^ (2 ^ (N + 1)) := by
  have two : (2 : (ZMod 2)⟦X⟧) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have h := congrArg (C : ZMod 2 →+* (ZMod 2)⟦X⟧) this
    rwa [map_ofNat, map_zero] at h
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have e : (X : (ZMod 2)⟦X⟧) ^ (2 ^ (N + 1 + 1)) = (X ^ (2 ^ (N + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    have e2 : ((X : (ZMod 2)⟦X⟧) ^ (2 ^ N)) ^ 2 = X ^ (2 ^ (N + 1)) := by
      rw [← pow_mul, ← pow_succ]
    rw [e, sub_sq, e2]
    linear_combination (-(X ^ (2 ^ N)) - X ^ (2 ^ N) * X ^ (2 ^ (N + 1))
      + (X ^ (2 ^ (N + 1)) : (ZMod 2)⟦X⟧)) * two

lemma b_parity (n : ℕ) :
    ∀ m ≤ n, ((b (X * ∏ k ∈ Finset.range n, (1 - X ^ (2 ^ k)) ^ 2) m : ℤ) : ZMod 2) = c m := by
  set g : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, (1 - X ^ (2 ^ k)) ^ 2 with hgdef
  have hg : constantCoeff g = 1 := by
    rw [hgdef, map_prod]
    apply Finset.prod_eq_one
    intro k _
    simp
  set φ := Int.castRingHom (ZMod 2) with hφ
  set f : (ZMod 2)⟦X⟧ := map φ (X * g) with hfdef
  have hf0 : constantCoeff f = 0 := by
    rw [hfdef, map_mul, map_X]; simp
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf0
  set D := subst f (mk c : (ZMod 2)⟦X⟧) with hD
  have hDrec : D = f + f * D ^ 2 := by
    have := congrArg (substAlgHom hs) c_rec
    rw [map_add, map_mul, map_pow, substAlgHom_X, coe_substAlgHom] at this
    exact this
  have hft : f * (1 + X ^ 2) = X * (1 + X ^ (2 ^ (n + 1))) := by
    rw [← tele n, hfdef, map_mul, map_X, hgdef, map_prod]
    simp only [map_pow, map_sub, map_one, map_X]
    ring
  have two : (2 : (ZMod 2)⟦X⟧) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have h := congrArg (C : ZMod 2 →+* (ZMod 2)⟦X⟧) this
    rwa [map_ofNat, map_zero] at h
  have hdiff : (D - X) * (1 - f * (D + X)) = X ^ (2 ^ (n + 1) + 1) := by
    rw [pow_succ]
    linear_combination hDrec + hft
  have hD0 : constantCoeff D = 0 := by
    have := congrArg constantCoeff hDrec
    simpa [hf0] using this
  have hdvd : X ^ (n + 1) ∣ D - X := by
    have hu : IsUnit (1 - f * (D + X)) := by
      rw [isUnit_iff_constantCoeff]
      simp [hf0]
    rw [← hu.dvd_mul_right, hdiff]
    apply pow_dvd_pow
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  have hC : ∀ j ≤ n, ∑ m ∈ Finset.range (j + 1), c m * coeff j (f ^ m)
      = if j = 1 then 1 else 0 := by
    intro j hj
    have h1 : coeff j D = coeff j (X : (ZMod 2)⟦X⟧) := by
      have := (X_pow_dvd_iff.mp hdvd) j (by omega)
      rwa [map_sub, sub_eq_zero] at this
    rw [coeff_X] at h1
    rw [← h1, hD, coeff_subst' hs]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1))]
    · simp
    · intro d hd
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hcon
      apply hd
      have : coeff j (f ^ d) = 0 := by
        have hx : X ∣ f := X_dvd_iff.mpr hf0
        exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx d) j (by omega)
      simp [this]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have h1 := congrArg φ (b_spec g hg m)
    rw [map_sum] at h1
    have h2 := hC m hm
    have e : ∀ d, φ (coeff m ((X * g) ^ d)) = coeff m (f ^ d) := by
      intro d
      rw [hfdef, ← map_pow, coeff_map]
    simp only [map_mul, e] at h1
    have h3 : φ (if m = 1 then 1 else 0) = if m = 1 then 1 else 0 := by
      split_ifs <;> simp
    rw [h3, ← h2, Finset.sum_range_succ, Finset.sum_range_succ] at h1
    have h4 : ∑ d ∈ Finset.range m, φ (b (X * g) d) * coeff m (f ^ d)
        = ∑ d ∈ Finset.range m, c d * coeff m (f ^ d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_range] at hd
      rw [← ih d hd (by omega)]
      rfl
    rw [h4] at h1
    have h5 : coeff m (f ^ m) = 1 := by
      rw [← e, coeff_X_mul_pow_self g hg, map_one]
    rw [h5, mul_one, mul_one] at h1
    exact add_left_cancel h1

end BdrSol

open BdrSol in
public theorem solution : type_of% @_root_.OeisA373312.a_odd_iff := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro h
      have : a 0 = 0 := by simp [a]
      rw [this] at h; simp at h
    · intro h; exact absurd h P_zero
  set g : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, (1 - X ^ (2 ^ k)) ^ 2 with hgdef
  set h : ℤ⟦X⟧ := ∏ k ∈ Finset.range n, U (2 ^ k) ^ 2 with hhdef
  have hg : constantCoeff g = 1 := by
    rw [hgdef, map_prod]
    apply Finset.prod_eq_one
    intro k _
    simp
  have hgh : g * h = 1 := by
    rw [hgdef, hhdef, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k _
    rw [← mul_pow, U_mul _ Nat.one_le_two_pow, one_pow]
  have hp : h ^ n = ∏ k ∈ Finset.range n, U (2 ^ k) ^ (2 * n) := by
    rw [hhdef, ← Finset.prod_pow]
    simp only [← pow_mul]
  have ha : a n = b (X * g) n := by
    unfold a
    rw [rep_prodInv (n - 1) n (n - 1) le_rfl, ← hp, lagrange g h hg hgh n hn]
    exact Int.mul_ediv_cancel_left _ (by omega)
  have hb := b_parity n n le_rfl
  rw [← hgdef, ← ha] at hb
  change a n % 2 = 1 ↔ P n
  have key : ((a n : ℤ) : ZMod 2) = 1 ↔ a n % 2 = 1 := by
    have h := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    rw [Int.cast_one] at h
    exact h
  rw [← key, hb]
  unfold c
  split_ifs with hP
  · simp [hP]
  · simp [hP]
