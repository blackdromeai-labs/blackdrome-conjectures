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
public import Blackdrome.Statements.OEIS_A397241_1
import Blackdrome.Statements.OEIS_A397241_1

open PowerSeries OeisA397241

namespace Sol

noncomputable def S (B : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => B.getD i 0

lemma miller (F : PowerSeries ℤ) (hF : constantCoeff F = 1) (e n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (((e * i : ℕ) : ℤ) - ((n - i : ℕ) : ℤ)) * coeff i F * coeff (n - i) (F ^ e))
      = (n : ℤ) * coeff n (F ^ e) := by
  have theta : ∀ (G : PowerSeries ℤ) (j : ℕ), coeff j (X * derivative ℤ G) = (j : ℤ) * coeff j G := by
    intro G j
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast; ring
  have key : (X * derivative ℤ (F ^ e)) * F = C (e : ℤ) * ((X * derivative ℤ F) * F ^ e) := by
    rw [derivative_pow]
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.add_sub_cancel, pow_succ, map_natCast]
      ring
  have h := congrArg (coeff n) key
  rw [coeff_C_mul, mul_comm (X * derivative ℤ (F ^ e)) F, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [theta] at h
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)] at h
  have hI : Finset.Ico (0 + 1) n.succ = Finset.Icc 1 n := by
    ext x; simp
  rw [hI] at h
  simp only [Nat.sub_zero, coeff_zero_eq_constantCoeff, hF, Nat.cast_zero, zero_mul, mul_zero,
    sub_zero, one_mul] at h
  have h2 : (∑ i ∈ Finset.Icc 1 n, (((e * i : ℕ) : ℤ) - ((n - i : ℕ) : ℤ)) * coeff i F * coeff (n - i) (F ^ e))
      - (n : ℤ) * coeff n (F ^ e)
      = - ((n : ℤ) * coeff n (F ^ e) + ∑ x ∈ Finset.Icc 1 n,
          (coeff x F * (((n - x : ℕ) : ℤ) * coeff (n - x) (F ^ e))
            - (e : ℤ) * ((x : ℤ) * coeff x F * coeff (n - x) (F ^ e)))) := by
    rw [neg_add, ← Finset.sum_neg_distrib, sub_eq_neg_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul]; ring
  rw [← sub_eq_zero, h2, neg_eq_zero]
  exact h

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d (S B ^ e) := by
  have hF : constantCoeff (S B) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, S, coeff_mk, hB]
  have main : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]
      = (List.range (d + 1)).map (fun j => coeff j (S B ^ e)) := by
    intro d
    induction d with
    | zero => simp [hF]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      rw [List.range_succ (n := d + 1), List.map_append]
      simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
      congr 2
      have : (∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (d + 1)).map (fun j => coeff j (S B ^ e))).getD (d + 1 - i) 0)
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (S B ^ e) := by
        rw [← miller (S B) hF e (d + 1)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        congr 1
        · simp [S]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
          rfl
      rw [this, Int.mul_ediv_cancel_left]
      exact_mod_cast Nat.succ_ne_zero d
  unfold powCoeff
  rw [main d, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self d)]
  rfl

def t (j : ℕ) : ZMod 3 := if j < 3 then 1 else 2

noncomputable def T : PowerSeries (ZMod 3) := PowerSeries.mk t

lemma T_mul : T * (1 - X) = 1 + X ^ 3 := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_add, coeff_one, coeff_X_pow]
  cases n with
  | zero => simp [T, t]
  | succ n =>
    rw [coeff_succ_mul_X]
    simp only [T, coeff_mk, t]
    rcases n with _ | _ | _ | n
    · decide
    · decide
    · decide
    · have h1 : ¬ (n + 3 + 1 < 3) := by omega
      have h2 : ¬ (n + 3 < 3) := by omega
      have h3 : n + 3 + 1 ≠ 3 := by omega
      simp [h1, h2]

noncomputable def W (R : Type) [CommRing R] : PowerSeries R := PowerSeries.mk 1

lemma W_mul (R : Type) [CommRing R] : W R * (1 - X) = 1 := mk_one_mul_one_sub_eq_one R

lemma T_pow (e r q : ℕ) (h : e + r = 3 * q) :
    T ^ e = (1 - X) ^ r * expand 3 (by norm_num) ((1 + X) ^ e * W (ZMod 3) ^ q) := by
  have h3 : (3 : PowerSeries (ZMod 3)) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    have h' := congrArg (C (R := ZMod 3)) this
    rwa [map_ofNat, map_zero] at h'
  have hc : (1 - X : PowerSeries (ZMod 3)) ^ 3 = 1 - X ^ 3 := by
    linear_combination (-X + X ^ 2 : PowerSeries (ZMod 3)) * h3
  have hW : (1 - X : PowerSeries (ZMod 3)) ^ (3 * q) * (expand 3 (by norm_num) (W (ZMod 3))) ^ q = 1 := by
    rw [pow_mul, hc, ← mul_pow]
    have := congrArg (expand 3 (by norm_num : (3:ℕ) ≠ 0)) (W_mul (ZMod 3))
    rw [map_mul, map_sub, map_one, expand_X] at this
    rw [mul_comm (1 - X ^ 3 : PowerSeries (ZMod 3)), this, one_pow]
  calc T ^ e = T ^ e * ((1 - X) ^ (e + r) * (expand 3 (by norm_num) (W (ZMod 3))) ^ q) := by
        rw [h, hW, mul_one]
    _ = (T * (1 - X)) ^ e * (1 - X) ^ r * (expand 3 (by norm_num) (W (ZMod 3))) ^ q := by
        rw [pow_add, mul_pow]; ring
    _ = _ := by
        rw [T_mul, map_mul, map_pow, map_pow, map_add, map_one, expand_X]; ring

lemma vanishZ (k : ℕ) (hk : k ≠ 0) :
    ∃ z : ℤ, coeff k ((1 + X) ^ (3 * k + 1) * W ℤ ^ (k + 1)) = 3 * z := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  set φ : PowerSeries ℤ := (1 + X) ^ 3 * W ℤ with hφ
  have hW := W_mul ℤ
  have dW : derivative ℤ (W ℤ) = W ℤ ^ 2 := by
    have h := congrArg (derivative ℤ) hW
    rw [Derivation.leibniz, map_sub, derivative_X, Derivation.map_one_eq_zero] at h
    simp only [smul_eq_mul, zero_sub] at h
    linear_combination (W ℤ) * h - (derivative ℤ (W ℤ)) * hW
  have dφ : derivative ℤ φ = 3 * ((1 + X) ^ 2 * W ℤ) + φ * W ℤ := by
    rw [hφ, Derivation.leibniz, derivative_pow, map_add, derivative_X,
      Derivation.map_one_eq_zero, dW]
    simp only [smul_eq_mul]
    push_cast; ring
  have zero : coeff (j + 1) (φ ^ (j + 1) - X * (φ ^ j * derivative ℤ φ)) = 0 := by
    have h1 : coeff j (derivative ℤ (φ ^ (j + 1)))
        = ((j : ℤ) + 1) * coeff j (φ ^ j * derivative ℤ φ) := by
      rw [derivative_pow, Nat.add_sub_cancel, mul_assoc]
      have : ((j + 1 : ℕ) : PowerSeries ℤ) = C ((j : ℤ) + 1) := by
        rw [map_add, map_natCast, map_one]; push_cast; ring
      rw [this, coeff_C_mul]
    rw [coeff_derivative] at h1
    have h2 : coeff (j + 1) (φ ^ (j + 1)) = coeff j (φ ^ j * derivative ℤ φ) := by
      have hne : ((j : ℤ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      rw [← h1]; ring
    rw [map_sub, coeff_succ_X_mul, h2, sub_self]
  have eq : (1 + X) ^ (3 * (j + 1) + 1) * W ℤ ^ (j + 1 + 1)
      = (φ ^ (j + 1) - X * (φ ^ j * derivative ℤ φ))
        + C (3 : ℤ) * (φ ^ (j + 1) * (X * W ℤ) + X * (φ ^ j * ((1 + X) ^ 2 * W ℤ))) := by
    have e1 : (1 + X) ^ (3 * (j + 1) + 1) * W ℤ ^ (j + 1 + 1) = φ ^ (j + 1) * ((1 + X) * W ℤ) := by
      rw [hφ, mul_pow, ← pow_mul]; ring
    have e2 : (1 + X) * W ℤ = (1 - X * W ℤ) + 3 * (X * W ℤ) := by
      linear_combination hW
    have e3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat _ _
    rw [e1, e2, dφ, e3]
    ring
  refine ⟨coeff (j + 1) (φ ^ (j + 1) * (X * W ℤ) + X * (φ ^ j * ((1 + X) ^ 2 * W ℤ))), ?_⟩
  rw [Nat.succ_eq_add_one, eq, map_add, zero, zero_add, coeff_C_mul]

lemma vanish (k : ℕ) (hk : k ≠ 0) :
    coeff k ((1 + X) ^ (3 * k + 1) * W (ZMod 3) ^ (k + 1)) = 0 := by
  obtain ⟨z, hz⟩ := vanishZ k hk
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 3)) ((1 + X) ^ (3 * k + 1) * W ℤ ^ (k + 1))
      = (1 + X) ^ (3 * k + 1) * W (ZMod 3) ^ (k + 1) := by
    have : PowerSeries.map (Int.castRingHom (ZMod 3)) (W ℤ) = W (ZMod 3) := by
      ext n; simp [W]
    rw [map_mul, map_pow, map_pow, map_add, map_one, map_X, this]
  rw [← hmap, coeff_map, hz, map_mul]
  have : (Int.castRingHom (ZMod 3)) 3 = 0 := by decide
  rw [this, zero_mul]

lemma coeff_mul_expand (P Q : PowerSeries (ZMod 3)) (k r : ℕ) (hr : r < 3)
    (hP : ∀ i, 3 ≤ i → coeff i P = 0) :
    coeff (3 * k + r) (P * expand 3 (by norm_num) Q) = coeff r P * coeff k Q := by
  rw [coeff_mul, Finset.sum_eq_single (r, 3 * k)]
  · rw [coeff_expand_mul]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    by_cases hi : 3 ≤ i
    · rw [hP i hi, zero_mul]
    · have : ¬ 3 ∣ j := by
        intro hd
        apply hne
        have h1 : i = r := by omega
        have h2 : j = 3 * k := by omega
        rw [h1, h2]
      rw [coeff_expand_of_not_dvd 3 (by norm_num) _ this, mul_zero]
  · intro h
    exfalso; apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega

lemma key (m : ℕ) (hm : 3 ≤ m) :
    ((m : ZMod 3) - 1) * coeff m (T ^ (m + 1)) = (m : ZMod 3) * coeff m (T ^ m) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ m = 3 * k + r :=
    ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 3).symm⟩
  have hk : k ≠ 0 := by omega
  have h30 : (3 : ZMod 3) = 0 := by decide
  have hcast : ((3 * k + r : ℕ) : ZMod 3) = (r : ZMod 3) := by
    push_cast; rw [h30, zero_mul, zero_add]
  have P2 : ∀ i, 3 ≤ i → coeff i ((1 - X : PowerSeries (ZMod 3)) ^ 2) = 0 := by
    intro i hi
    have : (1 - X : PowerSeries (ZMod 3)) ^ 2 = 1 - (X + X) + X ^ 2 := by ring
    rw [this, map_add, map_sub, map_add, coeff_one, coeff_X, coeff_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  have P1 : ∀ i, 3 ≤ i → coeff i ((1 - X : PowerSeries (ZMod 3)) ^ 1) = 0 := by
    intro i hi
    rw [pow_one, map_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
  have P0 : ∀ i, 3 ≤ i → coeff i ((1 - X : PowerSeries (ZMod 3)) ^ 0) = 0 := by
    intro i hi
    rw [pow_zero, coeff_one, if_neg (by omega)]
  rw [hcast]
  interval_cases r
  · have hA := T_pow (3 * k + 0 + 1) 2 (k + 1) (by omega)
    rw [hA, coeff_mul_expand _ _ k 0 (by norm_num) P2]
    have : 3 * k + 0 + 1 = 3 * k + 1 := by omega
    rw [this, vanish k hk]
    simp
  · have hA := T_pow (3 * k + 1) 2 (k + 1) (by omega)
    rw [hA, coeff_mul_expand _ _ k 1 (by norm_num) P2, vanish k hk]
    simp
  · have hA := T_pow (3 * k + 2) 1 (k + 1) (by omega)
    have hB := T_pow (3 * k + 2 + 1) 0 (k + 1) (by omega)
    rw [hA, hB, coeff_mul_expand _ _ k 2 (by norm_num) P1,
      coeff_mul_expand _ _ k 2 (by norm_num) P0]
    have c1 : coeff 2 ((1 - X : PowerSeries (ZMod 3)) ^ 1) = 0 := by
      rw [pow_one, map_sub, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), sub_zero]
    have c0 : coeff 2 ((1 - X : PowerSeries (ZMod 3)) ^ 0) = 0 := by
      rw [pow_zero, coeff_one, if_neg (by omega)]
    rw [c1, c0]
    simp

lemma perturb (F : PowerSeries (ZMod 3)) (m e : ℕ) (hm : m ≠ 0) (h0 : constantCoeff F = 1)
    (hlt : ∀ j < m, coeff j F = t j) (hmF : coeff m F = 0) (htm : t m = 2) :
    coeff m (F ^ e) = coeff m (T ^ e) - 2 * (e : ZMod 3) := by
  have hdvd : X ^ m ∣ F - T := by
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, hlt j hj, T, coeff_mk, sub_self]
  obtain ⟨D, hD⟩ := hdvd
  have hD0 : constantCoeff D = -2 := by
    have h := congrArg (coeff m) hD
    have : coeff m (X ^ m * D) = constantCoeff D := by
      have := coeff_X_pow_mul D m 0
      rwa [zero_add, coeff_zero_eq_constantCoeff_apply] at this
    rw [this, map_sub, hmF, T, coeff_mk, htm, zero_sub] at h
    exact h.symm
  have hT0 : constantCoeff T = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, T, coeff_mk]; rfl
  have hg := geom_sum₂_mul F T e
  rw [hD] at hg
  have : coeff m (F ^ e - T ^ e) = -2 * (e : ZMod 3) := by
    rw [← hg, mul_left_comm]
    have := coeff_X_pow_mul ((∑ i ∈ Finset.range e, F ^ i * T ^ (e - 1 - i)) * D) m 0
    rw [zero_add, coeff_zero_eq_constantCoeff_apply] at this
    rw [this, map_mul, map_sum, hD0]
    simp [h0, hT0, mul_comm]
  rw [map_sub] at this
  linear_combination this

lemma inv (n : ℕ) : (step^[n] [1, 1]).length = n + 2 ∧
    ∀ j < n + 2, (((step^[n] [1, 1]).getD j 0 : ℤ) : ZMod 3) = t j := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro j hj
    interval_cases j <;> decide
  | succ n ih =>
    obtain ⟨hlen, hco⟩ := ih
    rw [Function.iterate_succ_apply']
    set L := step^[n] [1, 1] with hL
    refine ⟨by simp [step, hlen], ?_⟩
    intro j hj
    by_cases hjn : j < n + 2
    · have : (step L).getD j 0 = L.getD j 0 := by
        unfold step
        simp only []
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [this]; exact hco j hjn
    · have hj' : j = n + 2 := by omega
      subst hj'
      have hval : (step L).getD (n + 2) 0
          = ((L.length : ℤ) - 1) * powCoeff (L ++ [0]) (L.length + 1) L.length
            - (L.length : ℤ) * powCoeff (L ++ [0]) L.length L.length := by
        unfold step
        simp only []
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl
      have hB : (L ++ [0]).getD 0 0 = 1 := by
        have h0 := hco 0 (by omega)
        have : ∀ n, (step^[n] [1, 1]).getD 0 0 = 1 ∧ 0 < (step^[n] [1, 1]).length := by
          intro n
          induction n with
          | zero => exact ⟨rfl, by decide⟩
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            refine ⟨?_, by simp [step]⟩
            exact (List.getD_append _ _ _ _ ih.2).trans ih.1
        rw [List.getD_append _ _ _ _ (by omega)]
        exact (this n).1
      rw [hval, powCoeff_eq _ hB, powCoeff_eq _ hB, hlen]
      set m := n + 2 with hm
      set F := PowerSeries.map (Int.castRingHom (ZMod 3)) (S (L ++ [0])) with hFdef
      have hc : ∀ e, ((coeff m (S (L ++ [0]) ^ e) : ℤ) : ZMod 3) = coeff m (F ^ e) := by
        intro e
        rw [hFdef, ← map_pow, coeff_map]; rfl
      have hFc : ∀ i, coeff i F = (((L ++ [0]).getD i 0 : ℤ) : ZMod 3) := by
        intro i
        rw [hFdef, coeff_map, S, coeff_mk]; rfl
      have h0 : constantCoeff F = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hFc, hB, Int.cast_one]
      have hlt : ∀ i < m, coeff i F = t i := by
        intro i hi
        rw [hFc, List.getD_append _ _ _ _ (by omega)]
        exact hco i hi
      have hmF : coeff m F = 0 := by
        rw [hFc, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp
      rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, hc, hc]
      push_cast [-Nat.cast_add]
      by_cases h3 : m < 3
      · have hm2 : m = 2 := by omega
        have : ∀ e, coeff m (F ^ e) = coeff m (F ^ e) := fun _ => rfl
        have hF2 : ∀ e : ℕ, coeff 2 (F ^ e) = coeff 2 ((1 + X : PowerSeries (ZMod 3)) ^ e) := by
          intro e
          have hd : X ^ 3 ∣ F - (1 + X) := by
            rw [X_pow_dvd_iff]
            intro i hi
            rw [map_sub, map_add, coeff_one, coeff_X]
            interval_cases i
            · rw [hlt 0 (by omega)]; decide
            · rw [hlt 1 (by omega)]; decide
            · rw [← hm2, hmF, hm2]; simp
          have hd2 : X ^ 3 ∣ F ^ e - (1 + X) ^ e := hd.trans (sub_dvd_pow_sub_pow _ _ _)
          have := (X_pow_dvd_iff.mp hd2) 2 (by norm_num)
          rwa [map_sub, sub_eq_zero] at this
        have hch : ∀ e : ℕ, coeff 2 ((1 + X : PowerSeries (ZMod 3)) ^ e) = (e.choose 2 : ZMod 3) := by
          intro e
          have : ((1 + X : PowerSeries (ZMod 3)) ^ e)
              = (((1 + Polynomial.X) ^ e : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) := by
            simp
          rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
        rw [hm2, hF2, hF2, hch, hch]
        decide
      · have h3' : 3 ≤ m := by omega
        have htm : t m = 2 := by simp [t, h3]
        rw [perturb F m (m + 1) (by omega) h0 hlt hmF htm,
          perturb F m m (by omega) h0 hlt hmF htm, htm]
        have hk := key m h3'
        have h30 : (3 : ZMod 3) = 0 := by decide
        rw [Nat.cast_add m 1, Nat.cast_one]
        linear_combination hk

end Sol

public theorem solution : type_of% @_root_.OeisA397241.a_mod_three := by
  intro n hn
  have h := (Sol.inv (n - 1)).2 n (by omega)
  have ht : Sol.t n = 2 := by
    unfold Sol.t; rw [if_neg (by omega)]
  rw [ht] at h
  change ((a n : ℤ) : ZMod 3) = 2 at h
  have h2 : ((a n : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := by rw [h]; rfl
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  simpa using h2
