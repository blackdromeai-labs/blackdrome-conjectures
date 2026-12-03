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
import Blackdrome.Statements.OEIS_A397356_1

open PowerSeries OeisA397356

namespace BdrSol

lemma deriv_zpow (U : (PowerSeries ℤ)ˣ) (e : ℤ) :
    (U : PowerSeries ℤ) * d⁄dX ℤ ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      = (e : PowerSeries ℤ) * d⁄dX ℤ (U : PowerSeries ℤ) * ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    push_cast at ih ⊢
    linear_combination (U : PowerSeries ℤ) * ih
  | pred i ih =>
    have h : U ^ (-(i : ℤ)) = U ^ (-(i : ℤ) - 1) * U := by
      rw [← zpow_add_one]; congr 1; ring
    rw [h, Units.val_mul, Derivation.leibniz] at ih
    simp only [smul_eq_mul] at ih
    apply U.isUnit.mul_left_cancel
    push_cast at ih ⊢
    linear_combination ih

lemma miller (U : (PowerSeries ℤ)ˣ) (B : List ℤ) (hB : ∀ i, coeff i (U : PowerSeries ℤ) = B.getD i 0)
    (h0 : B.getD 0 0 = 1) (e : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0
        * coeff (k + 1 - i) ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
    = ((k + 1 : ℕ) : ℤ) * coeff (k+1) ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  set Q : PowerSeries ℤ := ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) with hQ
  have h := congrArg (coeff k) (deriv_zpow U e)
  rw [← hQ] at h
  have hc : (e : PowerSeries ℤ) = C e := by simp
  rw [hc, mul_assoc, coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [coeff_derivative, hB] at h
  have e1 : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (k+1), f i = ∑ i ∈ Finset.range (k+1), f (i+1) := by
    intro f
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  have e2 : ∑ i ∈ Finset.range (k+1), B.getD i 0 * (coeff (k - i + 1) Q * (((k - i : ℕ) : ℤ) + 1))
      = (∑ i ∈ Finset.range (k+1), B.getD (i+1) 0 * (((k - i : ℕ) : ℤ)) * coeff (k - i) Q)
        + ((k + 1 : ℕ) : ℤ) * coeff (k+1) Q := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i => B.getD (i+1) 0 * (((k - i : ℕ) : ℤ)) * coeff (k - i) Q)]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, h0, one_mul, Nat.sub_zero]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have : k - (i+1) + 1 = k - i := by omega
      have h2 : (((k - (i+1) : ℕ)) : ℤ) + 1 = ((k - i : ℕ) : ℤ) := by exact_mod_cast this
      rw [this, h2]; ring
    · push_cast; ring
  rw [e2, Finset.mul_sum] at h
  rw [e1]
  have : ∑ i ∈ Finset.range (k+1), (e * ((i+1 : ℕ) : ℤ) - ((k + 1 - (i+1) : ℕ) : ℤ)) * B.getD (i+1) 0
        * coeff (k + 1 - (i+1)) Q
      = (∑ i ∈ Finset.range (k+1), e * (B.getD (i + 1) 0 * ((i:ℤ) + 1) * coeff (k - i) Q))
        - ∑ i ∈ Finset.range (k+1), B.getD (i+1) 0 * (((k - i : ℕ) : ℤ)) * coeff (k - i) Q := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have : k + 1 - (i+1) = k - i := by omega
    rw [this]; push_cast; ring
  rw [this, ← h]; ring

lemma powCoeffZ_eq (U : (PowerSeries ℤ)ˣ) (B : List ℤ) (hB : ∀ i, coeff i (U : PowerSeries ℤ) = B.getD i 0)
    (h0 : B.getD 0 0 = 1) (e : ℤ) (d : ℕ) :
    powCoeffZ B e d = coeff d ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  set Q : PowerSeries ℤ := ((U ^ e : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) with hQ
  have hU : constantCoeff (U : PowerSeries ℤ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hB, h0]
  have hQ0 : coeff 0 Q = 1 := by
    have : Units.map (constantCoeff (R := ℤ)).toMonoidHom U = 1 := by
      ext; simpa using hU
    have h2 : Units.map (constantCoeff (R := ℤ)).toMonoidHom (U ^ e) = 1 := by
      rw [map_zpow, this, one_zpow]
    have h3 := congrArg Units.val h2
    rw [map_zpow] at h2
    rw [coeff_zero_eq_constantCoeff_apply]
    simpa only [Units.coe_map, Units.val_one, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] using h3
  have key : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1] = (List.range (d+1)).map (fun j => coeff j Q) := by
    intro d
    induction d with
    | zero => simp [-coeff_zero_eq_constantCoeff, hQ0]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.range_succ (n := d+1), List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have : (∑ i ∈ Finset.Icc 1 (d + 1),
          (e * (i : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0
            * ((List.range (d+1)).map (fun j => coeff j Q)).getD (d + 1 - i) 0)
          = ((d + 1 : ℕ) : ℤ) * coeff (d+1) Q := by
        rw [← miller U B hB h0 e d]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        have hg : ((List.range (d+1)).map (fun j => coeff j Q)).getD (d + 1 - i) 0
            = coeff (d + 1 - i) Q := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]; rfl
        rw [hg]
      rw [this]
      exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold powCoeffZ
  rw [key d, List.getD_eq_getElem _ _ (by simp)]
  simp

def L (m : ℕ) : List ℤ := step^[m] [1, 1]

lemma L_succ (m : ℕ) : L (m+1) = step (L m) := by
  unfold L; rw [Function.iterate_succ_apply']

lemma step_eq (l : List ℤ) : step l = l ++ [powCoeffZ (l ++ [0]) (-((l.length : ℤ) ^ 2)) l.length
    - powCoeffZ (l ++ [0]) (-((l.length : ℤ) ^ 2 - 1)) l.length] := rfl

lemma L_len (m : ℕ) : (L m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ, step_eq, List.length_append, ih]; rfl

lemma L_get (m i : ℕ) (hi : i < m + 2) : (L m).getD i 0 = a i := by
  induction m with
  | zero =>
    interval_cases i
    · exact a_0.symm
    · rfl
  | succ m ih =>
    by_cases h : i < m + 2
    · rw [L_succ, step_eq, List.getD_append _ _ _ _ (by rw [L_len]; exact h)]
      exact ih h
    · have : i = m + 2 := by omega
      subst this
      unfold a
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]; rfl

abbrev S := PowerSeries (ZMod 2)

lemma coeff_sq (f : S) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  have h2 : ∀ x : ZMod 2, x * x = x := by decide
  have hc : (2 : S) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have := congrArg (C (R := ZMod 2)) this
    simpa [map_ofNat] using this

  have key : ∀ N : ℕ, ∀ k < N, coeff k (f^2) = if 2 ∣ k then coeff (k/2) f else 0 := by
    intro N k hk
    have hP : coeff k (f^2) = coeff k (((trunc N f : Polynomial (ZMod 2)) : S)^2) := by
      rw [sq, sq, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_trunc, coeff_trunc,
        if_pos (by omega), if_pos (by omega)]
    rw [hP, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
      Polynomial.coeff_expand (by norm_num)]
    split_ifs with hd
    · rw [coeff_trunc, if_pos (by omega)]
    · rfl
  exact key (n+1) n (by omega)

lemma coeff_pow_two_pow (f : S) (r k : ℕ) (h : ¬ 2^r ∣ k) : coeff k (f^(2^r)) = 0 := by
  induction r generalizing k with
  | zero => simp at h
  | succ r ih =>
    rw [pow_succ, pow_mul, coeff_sq]
    split_ifs with hd
    · apply ih
      intro hh
      apply h
      obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by norm_num)] at hh
      rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left 2 hh
    · rfl

open Classical in
noncomputable def B : S := mk fun k => if ∃ j : ℕ, k + 1 = 2 ^ j then 1 else 0

lemma two0 : (2 : S) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  have := congrArg (C (R := ZMod 2)) this
  simpa [map_ofNat] using this

lemma B_eq : B = 1 + X * B^2 := by
  ext n
  cases n with
  | zero =>
    have : ∃ j : ℕ, 0 + 1 = 2 ^ j := ⟨0, rfl⟩
    rw [map_add, coeff_zero_X_mul, add_zero, coeff_one, if_pos rfl]
    simp only [B, coeff_mk]
    exact if_pos this
  | succ m =>
    rw [map_add, coeff_succ_X_mul, coeff_sq, coeff_one, if_neg (by omega), zero_add]
    simp only [B, coeff_mk]
    by_cases hm : 2 ∣ m
    · rw [if_pos hm]
      obtain ⟨q, rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      have : (∃ j : ℕ, 2 * q + 1 + 1 = 2 ^ j) ↔ (∃ j : ℕ, q + 1 = 2 ^ j) := by
        constructor
        · rintro ⟨j, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
        · rintro ⟨j, hj⟩
          exact ⟨j+1, by rw [pow_succ]; omega⟩
      classical exact if_congr this rfl rfl
    · rw [if_neg hm, if_neg]
      rintro ⟨j, hj⟩
      cases j with
      | zero => simp at hj
      | succ j => rw [pow_succ] at hj; omega

noncomputable def F : S := 1 + X * B

lemma FB : F * B = 1 := by
  unfold F
  linear_combination (-1 : S) * B_eq + (B - 1) * two0

lemma F_sq : F^2 = F + X := by
  unfold F
  linear_combination (X : S) * B_eq + (X^2 * B^2) * two0

lemma main_coeff (n : ℕ) (hn : 2 ≤ n) : coeff n (F^(n^2)) = coeff n (F^(n^2-1)) := by
  have h4 : 4 ≤ n^2 := by nlinarith
  have h1 : F^(n^2) = F^(n^2-1) + X * F^(n^2-2) := by
    have e1 : n^2 = (n^2-2) + 2 := by omega
    have e2 : n^2 - 1 = (n^2-2) + 1 := by omega
    rw [e2]
    conv_lhs => rw [e1]
    rw [pow_add, pow_add, F_sq]; ring
  rw [h1, map_add]
  suffices coeff n (X * F^(n^2-2)) = 0 by rw [this, add_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [coeff_succ_X_mul]
  rcases Nat.even_or_odd' m with ⟨j, hj | hj⟩
  ·
    subst hj
    have hj1 : 1 ≤ j := by omega
    set M := 2 * (j * (j+1)) - 1 with hM
    have hpos : 1 ≤ j * (j+1) := by nlinarith
    have hsq : (2*j+1)^2 = 4 * (j*(j+1)) + 1 := by ring
    have e1 : (2*j+1)^2 - 2 = M * 2 + 1 := by omega
    have e2 : M * 2 + 2 = (2 * (j * (j+1))) * 2 := by omega
    have h3 : coeff (2*j) (F^((2*j+1)^2-2)) = coeff (2*j) (F^(M*2+2)) := by
      have : F^(M*2+2) = F^((2*j+1)^2-2) + X * (F^M)^2 := by
        rw [e1, ← pow_mul, pow_add, F_sq, pow_succ]; ring
      rw [this, map_add]
      have : coeff (2*j) (X * (F^M)^2) = 0 := by
        obtain ⟨i, hi⟩ : ∃ i, 2 * j = i + 1 := ⟨2*j-1, by omega⟩
        rw [hi, coeff_succ_X_mul, coeff_sq, if_neg (by omega)]
      rw [this, add_zero]
    rw [h3, e2, pow_mul, coeff_sq, if_pos (dvd_mul_right 2 j),
      Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    obtain ⟨s, t, ht, hjt⟩ := Nat.exists_eq_two_pow_mul_odd (n := j) (by omega)
    have : 2 * (j * (j+1)) = (t * (j+1)) * 2^(s+1) := by
      rw [pow_succ]
      calc 2 * (j * (j+1)) = 2 * ((2^s * t) * (j+1)) := by rw [← hjt]
        _ = _ := by ring
    rw [this, pow_mul]
    apply coeff_pow_two_pow
    intro hd
    rw [hjt, pow_succ] at hd
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^s) hd
    exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr this)
  ·
    subst hj
    have hsq : (2*j+1+1)^2 = 4 * (j+1)^2 := by ring
    have hpos : 1 ≤ (j+1)^2 := Nat.one_le_pow _ _ (by omega)
    have e1 : (2*j+1+1)^2 - 2 = (2*(j+1)^2 - 1) * 2 := by omega
    rw [e1, pow_mul, coeff_sq, if_neg (by omega)]

lemma perturb (G H : S) (n m : ℕ) (hn : 1 ≤ n) :
    coeff n ((G + X^n * H)^m) = coeff n (G^m) + (m : ZMod 2) * constantCoeff (G^(m-1) * H) := by
  have : ∀ m : ℕ, ∃ K : S, (G + X^n * H)^m = G^m + (m : S) * G^(m-1) * (X^n * H) + X^(2*n) * K := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * (G + X^n * H) + (m : S) * G^(m-1) * H^2, ?_⟩
      have hG : (m : S) * G^(m-1) * G = (m : S) * G^m := by
        cases m with
        | zero => simp
        | succ m => simp [pow_succ, mul_assoc]
      rw [pow_succ, hK, Nat.add_sub_cancel, two_mul, pow_add]
      push_cast
      linear_combination (X^n * H) * hG
  obtain ⟨K, hK⟩ := this m
  rw [hK, map_add, map_add]
  have h1 : coeff n (X^(2*n) * K) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  have h2 : (m : S) * G^(m-1) * (X^n * H) = X^n * (C (m : ZMod 2) * (G^(m-1) * H)) := by
    rw [map_natCast]; ring
  rw [h1, add_zero, h2, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C]

lemma mod2 (n : ℕ) : ((a n : ℤ) : ZMod 2) = coeff n B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n < 2
  · interval_cases n
    · rw [a_0]; simp only [B, coeff_mk]; rw [if_pos ⟨0, rfl⟩]; simp
    · rw [a_1]; simp only [B, coeff_mk]; rw [if_pos ⟨1, rfl⟩]; simp
  push Not at hn
  set l := L (n-2) with hl
  have hlen : l.length = n := by rw [hl, L_len]; omega
  have han : a n = powCoeffZ (l ++ [0]) (-((n : ℤ) ^ 2)) n
      - powCoeffZ (l ++ [0]) (-((n : ℤ) ^ 2 - 1)) n := by
    have h1 : (L (n-1)).getD n 0 = a n := L_get (n-1) n (by omega)
    have h2 : L (n-1) = step l := by
      rw [hl, ← L_succ]; congr 1; omega
    rw [← h1, h2, step_eq, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  set A := l ++ [0] with hA
  have hAi : ∀ i < n, A.getD i 0 = a i := by
    intro i hi
    rw [hA, List.getD_append _ _ _ _ (by omega), hl, L_get _ _ (by omega)]
  have hAn : A.getD n 0 = 0 := by
    rw [hA, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]; rfl
  have h0 : A.getD 0 0 = 1 := by rw [hAi 0 (by omega), a_0]
  set P : PowerSeries ℤ := mk fun i => A.getD i 0 with hP
  have hPu : IsUnit P := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, hP, coeff_mk, h0]
    exact isUnit_one
  obtain ⟨U, hU⟩ := hPu
  have hB : ∀ i, coeff i (U : PowerSeries ℤ) = A.getD i 0 := by
    intro i; rw [hU, hP, coeff_mk]
  set φ := Int.castRingHom (ZMod 2) with hφ
  set V : Sˣ := Units.map (PowerSeries.map φ).toMonoidHom U with hV
  have hpc : ∀ m : ℕ, ((powCoeffZ A (-(m:ℤ)) n : ℤ) : ZMod 2) = coeff n (((V⁻¹ : Sˣ) : S)^m) := by
    intro m
    rw [powCoeffZ_eq U A hB h0]
    have : ((V⁻¹ : Sˣ) : S)^m = PowerSeries.map φ ((U ^ (-(m:ℤ)) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
      have h : (V⁻¹)^m = Units.map (PowerSeries.map φ).toMonoidHom (U ^ (-(m:ℤ))) := by
        rw [map_zpow, ← hV, zpow_neg, zpow_natCast, inv_pow]
      have := congrArg Units.val h
      simpa using this
    rw [this, coeff_map]; rfl
  set c := coeff n B with hc
  have hdvd : X^n ∣ (B - (V : S) - C c * X^n) * 1 := by
    rw [mul_one, X_pow_dvd_iff]
    intro i hi
    have : coeff i (V : S) = coeff i B := by
      simp only [hV, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coeff_map, hB]
      rw [hAi i hi]; exact ih i hi
    rw [map_sub, map_sub, this, sub_self, coeff_C_mul, coeff_X_pow, if_neg (by omega)]
    simp
  have hdvd2 : X^(n+1) ∣ B - (V : S) - C c * X^n := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [mul_one, X_pow_dvd_iff] at hdvd; exact hdvd i hi
    · have : coeff i (V : S) = 0 := by
        simp only [hV, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coeff_map, hB]
        rw [hAn]; simp
      rw [map_sub, map_sub, this, coeff_C_mul, coeff_X_pow, if_pos rfl, ← hc]; ring
  obtain ⟨R, hR⟩ := hdvd2
  set H : S := ((V⁻¹ : Sˣ) : S) * F * (C c + X * R) with hH
  have hVi : ((V⁻¹ : Sˣ) : S) = F + X^n * H := by
    have hv : ((V⁻¹ : Sˣ) : S) * (V : S) = 1 := V.inv_mul
    have hBV : B - (V : S) = X^n * (C c + X * R) := by
      rw [pow_succ] at hR; linear_combination hR
    rw [hH]
    linear_combination (((V⁻¹ : Sˣ) : S) * F) * hBV - ((V⁻¹ : Sˣ) : S) * FB + F * hv
  have hH0 : constantCoeff H = c := by
    have hF : constantCoeff F = 1 := by simp [F]
    have hB0 : constantCoeff B = 1 := by
      rw [B_eq]; simp
    have hV0 : constantCoeff ((V⁻¹ : Sˣ) : S) = 1 := by
      have := congrArg constantCoeff hVi
      rw [map_add, map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul, add_zero, hF] at this
      exact this
    rw [hH]; simp [hF, hV0]
  have hcoef : ∀ m : ℕ, coeff n (((V⁻¹ : Sˣ) : S)^m) = coeff n (F^m) + (m : ZMod 2) * c := by
    intro m
    rw [hVi, perturb F H n m (by omega)]
    have hF : constantCoeff F = 1 := by simp [F]
    rw [map_mul constantCoeff, map_pow constantCoeff, hF, one_pow, one_mul, hH0]
  have h4 : 4 ≤ n^2 := by nlinarith
  have e1 : (-((n : ℤ) ^ 2)) = -((n^2 : ℕ) : ℤ) := by push_cast; ring
  have e2 : (-((n : ℤ) ^ 2 - 1)) = -((n^2 - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [han, e1, e2, Int.cast_sub, hpc, hpc, hcoef, hcoef, main_coeff n hn,
    Nat.cast_sub (by omega : 1 ≤ n^2)]
  push_cast; ring

end BdrSol

theorem solution : type_of% @_root_.OeisA397356.a_odd_iff := by
  intro n
  have h := BdrSol.mod2 n
  rw [BdrSol.B, coeff_mk] at h
  have h2 : a n % 2 = 1 ↔ ((a n : ℤ) : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  rw [h2, h]
  split_ifs with hh
  · simp [hh]
  · simp [hh]
