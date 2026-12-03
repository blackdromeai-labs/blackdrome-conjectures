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
import Blackdrome.Statements.OEIS_A389540_1

open PowerSeries OeisA389540

namespace BdA

noncomputable def F : PowerSeries ℤ := mk fc
noncomputable def G : PowerSeries ℤ := mk fun i => fc (i + 1)
noncomputable def h : PowerSeries ℤ := mk fun d => (invT d).getD d 0

lemma fc0 : fc 0 = 0 := by simp [fc]
lemma fc1 : fc 1 = 1 := by decide
lemma fc2 : fc 2 = 1 := by decide +kernel

lemma F_eq : F = X * G := by
  ext n
  cases n with
  | zero => simp [F, fc0]
  | succ n => simp [F, G, coeff_succ_X_mul]

lemma invT_length (d : ℕ) : (invT d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [invT, ih]

lemma invT_getD (d i : ℕ) (hi : i ≤ d) : (invT d).getD i 0 = coeff i h := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [h]
  | succ d ih =>
    rcases Nat.lt_or_ge i (d + 1) with hlt | hge
    · rw [← ih (by omega)]
      simp only [invT]
      rw [List.getD_append _ _ _ _ (by rw [invT_length]; omega)]
    · obtain rfl : i = d + 1 := by omega
      simp [h]

lemma G_mul_h : G * h = 1 := by
  ext n
  cases n with
  | zero =>
    simp [G, h, fc1, invT]
  | succ d =>
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_succ']
    have e : coeff (d+1) h = -∑ i ∈ Finset.Icc 1 (d + 1), fc (i + 1) * (invT d).getD (d + 1 - i) 0 := by
      have : coeff (d+1) h = (invT (d+1)).getD (d+1) 0 := by simp [h]
      rw [this]
      simp only [invT]
      rw [List.getD_append_right _ _ _ _ (by rw [invT_length])]
      simp [invT_length]
    have e2 : ∑ i ∈ Finset.Icc 1 (d + 1), fc (i + 1) * (invT d).getD (d + 1 - i) 0
        = ∑ k ∈ Finset.range (d+1), coeff (k+1) G * coeff (d + 1 - (k+1)) h := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr (by simp)
      intro k hk
      simp at hk
      rw [invT_getD d _ (by omega), add_comm 1 k]
      simp [G]
    rw [← e2]
    have g0 : coeff 0 G = 1 := by simp [G, fc1]
    rw [g0, Nat.sub_zero, e]
    simp

lemma F_mul_h : F * h = X := by
  rw [F_eq, mul_assoc, G_mul_h, mul_one]

lemma key (m : ℕ) : coeff m (d⁄dX ℤ F * h ^ (m+1)) = if m = 0 then 1 else 0 := by
  have hF : d⁄dX ℤ F = G + X * d⁄dX ℤ G := by
    rw [F_eq, Derivation.leibniz]
    simp [derivative_X, add_comm]
  have hd : G * d⁄dX ℤ h + h * d⁄dX ℤ G = 0 := by
    have := congrArg (d⁄dX ℤ) G_mul_h
    rw [Derivation.leibniz] at this
    simpa using this
  cases m with
  | zero =>
    have h0 : constantCoeff h = 1 := by
      simp [h, ← coeff_zero_eq_constantCoeff_apply, invT]
    have g0 : constantCoeff G = 1 := by
      simp [G, ← coeff_zero_eq_constantCoeff_apply, fc1]
    simp [hF, h0, g0]
  | succ k =>
    have e : d⁄dX ℤ F * h ^ (k+1+1) = h^(k+1) - X * (h^k * d⁄dX ℤ h) := by
      rw [hF]
      linear_combination (h^(k+1)) * G_mul_h + (X * h^(k+1)) * hd - (X * h^k * d⁄dX ℤ h) * G_mul_h
    have p : d⁄dX ℤ (h^(k+1)) = ((k+1 : ℕ) : PowerSeries ℤ) * (h^k * d⁄dX ℤ h) := by
      rw [Derivation.leibniz_pow]
      simp [nsmul_eq_mul]
    have c := congrArg (coeff k) p
    rw [coeff_derivative, ← map_natCast (C (R := ℤ)), coeff_C_mul] at c
    have : coeff k (h^k * d⁄dX ℤ h) = coeff (k+1) (h^(k+1)) := by
      have hk : ((k+1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk
      rw [← c]; push_cast; ring
    rw [e, map_sub, coeff_succ_X_mul, this]
    simp

lemma exP (n : ℕ) : ∃ P : Polynomial ℤ, X^(n+1) ∣ Polynomial.aeval F P - X ∧ P.natDegree ≤ n := by
  induction n with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    simp
  | succ n ih =>
    obtain ⟨P, ⟨q, hq⟩, hdeg⟩ := ih
    refine ⟨P + Polynomial.C (-(constantCoeff q)) * Polynomial.X^(n+1), ?_, ?_⟩
    · have : Polynomial.aeval F (P + Polynomial.C (-(constantCoeff q)) * Polynomial.X^(n+1)) - X
          = X^(n+1) * (q - C (constantCoeff q) * G^(n+1)) := by
        have hC : Polynomial.aeval F (Polynomial.C (-(constantCoeff q))) = -C (constantCoeff q) := by
          rw [Polynomial.aeval_C]; simp
        rw [map_add, map_mul, map_pow, Polynomial.aeval_X, hC]
        have hF : F^(n+1) = X^(n+1) * G^(n+1) := by rw [F_eq, mul_pow]
        linear_combination hq - C (constantCoeff q) * hF
      rw [this, pow_succ X (n+1)]
      apply mul_dvd_mul_left
      rw [X_dvd_iff]
      have g0 : constantCoeff G = 1 := by
        simp [G, ← coeff_zero_eq_constantCoeff_apply, fc1]
      simp [g0]
    · apply Polynomial.natDegree_add_le_of_degree_le (by omega)
      exact Polynomial.natDegree_C_mul_X_pow_le _ _

lemma lagrange (n : ℕ) (hn : 0 < n) (P : Polynomial ℤ)
    (hP : X^(n+1) ∣ Polynomial.aeval F P - X) (hdeg : P.natDegree ≤ n) :
    coeff (n-1) (h^n) = n * P.coeff n := by
  have hD : X^n ∣ Polynomial.aeval F P.derivative * d⁄dX ℤ F - 1 := by
    obtain ⟨q, hq⟩ := hP
    have := congrArg (d⁄dX ℤ) hq
    rw [map_sub, Derivation.map_aeval, derivative_X, Derivation.leibniz, derivative_pow,
      derivative_X] at this
    simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel] at this
    rw [this]
    apply dvd_add
    · exact Dvd.dvd.mul_right (pow_dvd_pow (X : PowerSeries ℤ) (Nat.le_succ n)) _
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_refl ((X : PowerSeries ℤ)^n)) _) _
  have h1 : coeff (n-1) (h^n) = coeff (n-1) (Polynomial.aeval F P.derivative * d⁄dX ℤ F * h^n) := by
    have : X^n ∣ (Polynomial.aeval F P.derivative * d⁄dX ℤ F - 1) * h^n := dvd_mul_of_dvd_left hD _
    have := (X_pow_dvd_iff.mp this) (n-1) (by omega)
    rw [sub_mul, one_mul, map_sub, sub_eq_zero] at this
    exact this.symm
  have hlt : P.derivative.natDegree < n := by
    have := Polynomial.natDegree_derivative_le P
    omega
  rw [h1, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_mul, map_sum]
  have h2 : ∀ k ∈ Finset.range n, coeff (n-1) (P.derivative.coeff k • F^k * d⁄dX ℤ F * h^n)
      = if k = n-1 then P.derivative.coeff k else 0 := by
    intro k hk
    simp at hk
    have e : F^k * d⁄dX ℤ F * h^n = X^k * (d⁄dX ℤ F * h^(n-1-k+1)) := by
      have : h^n = h^k * h^(n-1-k+1) := by rw [← pow_add]; congr 1; omega
      rw [this, ← F_mul_h, mul_pow]; ring
    rw [smul_mul_assoc, smul_mul_assoc, e, map_smul, coeff_X_pow_mul', if_pos (by omega), key]
    by_cases hk' : k = n-1
    · subst hk'; simp
    · rw [if_neg (by omega), if_neg hk', smul_zero]
  trans (∑ k ∈ Finset.range n, if k = n-1 then P.derivative.coeff k else 0)
  · refine Finset.sum_congr rfl fun k hk => ?_
    convert h2 k hk using 4
    simp only [Algebra.smul_def, zsmul_eq_mul, eq_intCast]
  rw [Finset.sum_ite_eq', if_pos (by simp; omega), Polynomial.coeff_derivative]
  have : n - 1 + 1 = n := by omega
  rw [this, mul_comm]
  congr 1
  omega

lemma mulT_getD (d : ℕ) (p q : List ℤ) (k : ℕ) (hk : k ≤ d) :
    (mulT d p q).getD k 0 = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
  unfold mulT
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

lemma fold_getD (d m : ℕ) : ∀ k ≤ d,
    ((List.range m).foldl (fun P _ => mulT d P (invT d)) [1]).getD k 0 = coeff k (h^m) := by
  induction m with
  | zero =>
    intro k _
    cases k <;> simp
  | succ m ih =>
    intro k hk
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [mulT_getD _ _ _ _ hk, pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    simp at hi
    rw [ih i (by omega), invT_getD d _ (by omega)]

lemma fc_mod2 (m : ℕ) (hm : 3 ≤ m) : ((fc m : ℤ) : ZMod 2) = 0 := by
  unfold fc
  split
  · have hl : Nat.log 2 m < m - 1 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have : ∀ j, j + 3 < 2^(j+2) := by
        intro j
        induction j with
        | zero => norm_num
        | succ j ih => rw [pow_succ]; omega
      have := this (m-3)
      have e : m - 3 + 2 = m - 1 := by omega
      rw [e] at this; omega
    have : m - Nat.log 2 m - 1 ≠ 0 := by omega
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, zero_pow this]
  · simp

lemma F_mod2 : PowerSeries.map (Int.castRingHom (ZMod 2)) F = X + X^2 := by
  ext m
  rw [coeff_map, map_add, coeff_X, coeff_X_pow]
  match m with
  | 0 => simp [F, fc0]
  | 1 => simp [F, fc1]
  | 2 => simp [F, fc2]
  | m+3 =>
    have := fc_mod2 (m+3) (by omega)
    simpa [F] using this

noncomputable def S (K : ℕ) : Polynomial (ZMod 2) := ∑ k ∈ Finset.range K, Polynomial.X^(2^k)

lemma S_comp (K : ℕ) : Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) (S K) = X + X^(2^K) := by
  have two : (2 : PowerSeries (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (C (R := ZMod 2)), this, map_zero]
  induction K with
  | zero =>
    simp [S]
    linear_combination (-X) * two
  | succ K ih =>
    have hs : S (K+1) = S K + Polynomial.X^(2^K) := by
      unfold S; rw [Finset.sum_range_succ]
    have : CharP (PowerSeries (ZMod 2)) 2 :=
      charP_of_injective_ringHom (f := C (R := ZMod 2)) C_injective 2
    rw [hs, map_add, ih, map_pow, Polynomial.aeval_X, add_pow_char_pow, ← pow_mul, ← pow_succ']
    linear_combination (X^(2^K)) * two

lemma S_coeff (K n : ℕ) (hK : n < 2^K) : (S K).coeff n = 1 ↔ ∃ k, n = 2^k := by
  unfold S
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  constructor
  · intro H
    by_contra hc
    rw [Finset.sum_eq_zero] at H
    · exact zero_ne_one H
    · intro k _
      rw [if_neg]
      exact fun e => hc ⟨k, e⟩
  · rintro ⟨k, rfl⟩
    have hk : k < K := (Nat.pow_lt_pow_iff_right (by omega)).mp hK
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro e
      exact hj (Nat.pow_right_injective (le_refl 2) e).symm
    · simp [hk]

lemma vanish (n : ℕ) (D : Polynomial (ZMod 2))
    (hD : X^(n+1) ∣ Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) D) : D.coeff n = 0 := by
  by_contra hc
  have hD0 : D ≠ 0 := by rintro rfl; simp at hc
  have hj : D.natTrailingDegree ≤ n := Polynomial.natTrailingDegree_le_of_ne_zero hc
  set j := D.natTrailingDegree with hjdef
  have : Polynomial.X^j ∣ D := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨E, hE⟩ := this
  have hE0 : E.coeff 0 ≠ 0 := by
    have h1 : D.coeff j ≠ 0 := by
      rw [hjdef]
      exact mt Polynomial.trailingCoeff_eq_zero.mp hD0
    rw [hE] at h1
    have := Polynomial.coeff_X_pow_mul E j 0
    rw [zero_add] at this
    rwa [this] at h1
  have e : Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) D
      = X^j * ((1+X)^j * Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) E) := by
    rw [hE, map_mul, map_pow, Polynomial.aeval_X, ← mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [e] at hD
  have := (X_pow_dvd_iff.mp hD) j (by omega)
  have c := coeff_X_pow_mul ((1+X)^j * Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) E) j 0
  rw [zero_add] at c
  rw [c, coeff_zero_eq_constantCoeff_apply] at this
  apply hE0
  have hcc : constantCoeff (Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) E) = E.coeff 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    have : (constantCoeff (R := ZMod 2)).comp (algebraMap (ZMod 2) (PowerSeries (ZMod 2))) = RingHom.id _ := by
      exact Subsingleton.elim _ _
    rw [this]
    simp [Polynomial.eval₂_at_zero]
  simpa [hcc] using this

end BdA

open BdA in
theorem solution : type_of% @_root_.OeisA389540.a_odd_iff := by
  intro n hn
  obtain ⟨P, hP, hdeg⟩ := exP n
  have ha : a n = P.coeff n := by
    unfold a
    rw [if_neg (by omega), fold_getD (n-1) n (n-1) le_rfl, lagrange n hn P hP hdeg]
    exact Int.mul_ediv_cancel_left _ (by omega)
  set f := Int.castRingHom (ZMod 2) with hf
  have hK : n < 2^n := Nat.lt_two_pow_self
  have hQ : X^(n+1) ∣ Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) (P.map f - S n) := by
    have h1 : X^(n+1) ∣ Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) (P.map f) - X := by
      have := _root_.map_dvd (PowerSeries.map f) hP
      rw [map_pow, map_sub, map_X] at this
      have e : PowerSeries.map f (Polynomial.aeval F P)
          = Polynomial.aeval (X + X^2 : PowerSeries (ZMod 2)) (P.map f) := by
        rw [← F_mod2, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
          Polynomial.eval₂_map]
        congr 1
        exact RingHom.ext_int _ _
      rwa [e] at this
    rw [map_sub, S_comp]
    have h2 : (X : PowerSeries (ZMod 2))^(n+1) ∣ X^(2^n) := pow_dvd_pow X (by omega)
    have := dvd_sub h1 h2
    convert this using 1
    ring
  have hv := vanish n _ hQ
  rw [Polynomial.coeff_sub, sub_eq_zero, Polynomial.coeff_map] at hv
  rw [← S_coeff n n hK, ← hv, ha, hf, eq_intCast]
  have : ∀ z : ℤ, z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
    intro z
    have := ZMod.intCast_eq_intCast_iff' z 1 2
    simpa using this.symm
  exact this _
