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

import Blackdrome.Statements.OEIS_A144637_1
public import Blackdrome.Statements.OEIS_A144637_1

open PowerSeries OeisA144637

namespace BdA

noncomputable def phi : ℚ⟦X⟧ := 1 + C (1/2 : ℚ) * X + C (1/6 : ℚ) * X ^ 2
noncomputable def psi : ℚ⟦X⟧ := phi⁻¹

lemma cc_phi : constantCoeff phi = 1 := by simp [phi]

lemma phi_psi : phi * psi = 1 := PowerSeries.mul_inv_cancel _ (by rw [cc_phi]; exact one_ne_zero)

lemma dphi : d⁄dX ℚ phi = C (1/2 : ℚ) + C (1/3 : ℚ) * X := by
  have h : (C (1/3 : ℚ) : ℚ⟦X⟧) = C (1/6 : ℚ) * 2 := by
    rw [show (2 : ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
  rw [h]
  simp [phi, Derivation.leibniz, derivative_pow]
  ring

lemma dpsi_pow (m : ℕ) : d⁄dX ℚ (psi ^ m) = -(m : ℚ⟦X⟧) * psi ^ (m+1) * d⁄dX ℚ phi := by
  rcases m with _ | m
  · simp
  have h : d⁄dX ℚ psi = -psi ^ 2 * d⁄dX ℚ phi := by
    unfold psi; exact derivative_inv' _
  rw [derivative_pow, h]
  simp only [Nat.add_sub_cancel]
  ring

noncomputable def P (n : ℕ) : ℚ⟦X⟧ := psi ^ n

lemma ode (n : ℕ) : phi * d⁄dX ℚ (P n) = -(n : ℚ⟦X⟧) * d⁄dX ℚ phi * P n := by
  unfold P
  rw [dpsi_pow]
  linear_combination (-(n : ℚ⟦X⟧) * psi ^ n * d⁄dX ℚ phi) * phi_psi

lemma rec_coeff (n k : ℕ) :
    coeff (k+1) (P n) = ((-(n:ℚ) - (k:ℚ)) * (1/2) * coeff k (P n) +
      (if k ≥ 1 then (2 * (-(n:ℚ)) - ((k:ℚ) - 1)) * (1/6) * coeff (k-1) (P n) else 0)) / ((k+1 : ℕ) : ℚ) := by
  have h := congrArg (coeff k) (ode n)
  rw [dphi] at h
  have e1 : phi * d⁄dX ℚ (P n) = d⁄dX ℚ (P n) + C (1/2 : ℚ) * (X * d⁄dX ℚ (P n))
      + C (1/6 : ℚ) * (X * (X * d⁄dX ℚ (P n))) := by unfold phi; ring
  have e2 : -(n : ℚ⟦X⟧) * (C (1/2 : ℚ) + C (1/3 : ℚ) * X) * P n
      = C (-(n:ℚ) * (1/2)) * P n + C (-(n:ℚ) * (1/3)) * (X * P n) := by
    simp only [map_mul, map_neg, map_natCast]; ring
  rw [e1, e2] at h
  rw [eq_div_iff (by positivity)]
  rcases k with _ | _ | k
  · simp only [map_add, coeff_C_mul, coeff_zero_X_mul, coeff_derivative] at h
    simp at h ⊢
    linear_combination h
  · simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative] at h
    simp at h ⊢
    linear_combination h
  · simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative] at h
    rw [if_pos (by omega), show k + 1 + 1 - 1 = k + 1 from rfl]
    push_cast at h ⊢
    linear_combination h

lemma powCoeffs_eq (n d : ℕ) :
    powCoeffs (-(n:ℚ)) d = (List.range (d+1)).map (fun k => coeff k (P n)) := by
  induction d with
  | zero =>
    have : constantCoeff psi = 1 := by
      unfold psi; rw [constantCoeff_inv, cc_phi, inv_one]
    simp [powCoeffs, P, this]
  | succ d ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp only [powCoeffs, List.map_cons, List.map_nil]
    congr 1
    have g : ∀ j, j < d+1 → (powCoeffs (-(n:ℚ)) d).getD j 0 = coeff j (P n) := by
      intro j hj
      rw [ih]; simp [List.getD_eq_getElem?_getD, hj]
    rw [rec_coeff n d, g d (by omega), g (d-1) (by omega)]

variable (F : ℤ⟦X⟧)

noncomputable def A : ℚ⟦X⟧ := C (6:ℚ) * rescale (1/6 : ℚ) (F.map (Int.castRingHom ℚ))

lemma A_eq (hF : F + 3 * F^2 + 6 * F^3 = X) :
    A F + C (1/2 : ℚ) * (A F)^2 + C (1/6 : ℚ) * (A F)^3 = X := by
  have h := congrArg (fun G : ℤ⟦X⟧ => rescale (1/6 : ℚ) (G.map (Int.castRingHom ℚ))) hF
  simp only [map_add, map_mul, map_pow, map_ofNat, map_X, rescale_X] at h
  unfold A
  set R := rescale (1/6 : ℚ) (F.map (Int.castRingHom ℚ))
  have h6 : (C (6:ℚ) : ℚ⟦X⟧) = 6 := map_ofNat C 6
  have h2 : (C (1/2:ℚ) : ℚ⟦X⟧) * 6^2 = 6 * 3 := by
    rw [← h6, show (3 : ℚ⟦X⟧) = C (3:ℚ) from (map_ofNat C 3).symm, ← map_pow, ← map_mul, ← map_mul]; norm_num
  have h3 : (C (1/6:ℚ) : ℚ⟦X⟧) * 6^3 = 6 * 6 := by
    rw [← h6, ← map_pow, ← map_mul, ← map_mul]; norm_num
  have hX : (6 : ℚ⟦X⟧) * (C (1/6:ℚ) * X) = X := by
    rw [← h6, ← mul_assoc, ← map_mul]; norm_num
  rw [h6]
  linear_combination 6 * h + R^2 * h2 + R^3 * h3 + hX

lemma cc_A (h0 : constantCoeff F = 0) : constantCoeff (A F) = 0 := by
  have : coeff 0 (A F) = 0 := by
    unfold A
    rw [coeff_C_mul, coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply, h0]; simp
  simpa using this

noncomputable def f : ℚ⟦X⟧ := X * phi

lemma inv_comp (hF : F + 3 * F^2 + 6 * F^3 = X) (h0 : constantCoeff F = 0) :
    (A F).subst f = X := by
  have hf : HasSubst f := HasSubst.of_constantCoeff_zero' (by simp [f])
  have hA : HasSubst (A F) := HasSubst.of_constantCoeff_zero' (cc_A F h0)
  have h := congrArg (fun G : ℚ⟦X⟧ => G.subst f) (A_eq F hF)
  simp only [← coe_substAlgHom hf, map_add, map_mul, map_pow] at h
  have hC : ∀ r : ℚ, substAlgHom hf (C r) = C r := fun r => by
    rw [C_eq_algebraMap]; exact AlgHom.commutes _ _
  rw [hC, hC, substAlgHom_X] at h
  rw [← coe_substAlgHom hf]
  set H := substAlgHom hf (A F) with hH
  have hH0 : constantCoeff H = 0 := by
    rw [hH, coe_substAlgHom]
    have cf : constantCoeff f = 0 := by unfold f; rw [map_mul, constantCoeff_X, zero_mul]
    exact constantCoeff_subst_eq_zero cf _ (cc_A F h0)
  have key : (H - X) * (1 + C (1/2:ℚ) * (H + X) + C (1/6:ℚ) * (H^2 + H*X + X^2)) = 0 := by
    have : f = X + C (1/2:ℚ) * X^2 + C (1/6:ℚ) * X^3 := by unfold f phi; ring
    linear_combination h + this
  rcases mul_eq_zero.mp key with h1 | h1
  · exact sub_eq_zero.mp h1
  · have := congrArg constantCoeff h1
    simp [hH0] at this

lemma lagrange (hF : F + 3 * F^2 + 6 * F^3 = X) (h0 : constantCoeff F = 0) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℚ) * coeff n (A F) = coeff (n-1) (P n) := by
  have hf : HasSubst f := HasSubst.of_constantCoeff_zero' (by simp [f])
  set a : ℕ → ℚ := fun k => coeff k (A F) with ha
  set T : ℚ⟦X⟧ := ∑ k ∈ Finset.range (n+1), C (a k) * f ^ k with hT
  have hTX : ∀ m, m ≤ n → coeff m T = coeff m (X : ℚ⟦X⟧) := by
    intro m hm
    rw [← inv_comp F hF h0, coeff_subst' hf, hT, map_sum]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
    · simp [coeff_C_mul, ha]
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hk
      have : coeff m (f ^ k) = 0 := by
        unfold f; rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]
      rw [this, smul_zero]
  have hD : coeff (n-1) (d⁄dX ℚ T * P n) = coeff (n-1) (P n) := by
    conv_rhs => rw [← one_mul (P n)]
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    congr 1
    rw [coeff_derivative, hTX _ (by omega), ← derivative_X (R := ℚ), coeff_derivative]
  have term : ∀ k ∈ Finset.range (n+1), coeff (n-1) (d⁄dX ℚ (C (a k) * f ^ k) * P n)
      = if k = n then (n:ℚ) * a n else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rcases k with _ | k
    · rw [if_neg (by omega)]; simp
    obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - (k+1), by omega⟩
    have e : d⁄dX ℚ (C (a (k+1)) * f ^ (k+1)) * P n
        = C (a (k+1) * ((k+1 : ℕ):ℚ)) * (X^k * (psi^(m+1) * d⁄dX ℚ f)) := by
      have hp : phi ^ k * psi ^ n = psi ^ (m+1) := by
        rw [show n = k + (m+1) by omega, pow_add, ← mul_assoc, ← mul_pow, phi_psi, one_pow, one_mul]
      rw [Derivation.leibniz, derivative_C, derivative_pow]
      simp only [smul_zero, add_zero, smul_eq_mul, Nat.add_sub_cancel, P]
      rw [← hp, map_mul, map_natCast]
      unfold f
      rw [mul_pow]
      ring
    rw [e, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show n - 1 - k = m by omega]
    have df : psi^(m+1) * d⁄dX ℚ f = psi ^ m + X * (psi^(m+1) * d⁄dX ℚ phi) := by
      unfold f
      rw [Derivation.leibniz, derivative_X]
      simp only [smul_eq_mul, mul_one]
      linear_combination (psi ^ m) * phi_psi
    rw [df, map_add]
    rcases m with _ | j
    · rw [if_pos (by omega)]
      have : k + 1 = n := by omega
      rw [this]
      simp [mul_comm]
    · rw [if_neg (by omega), coeff_succ_X_mul]
      have h1 := congrArg (coeff j) (dpsi_pow (j+1))
      rw [coeff_derivative] at h1
      have h2 : -((j+1 : ℕ) : ℚ⟦X⟧) * psi ^ (j+1+1) * d⁄dX ℚ phi
          = C (-((j+1 : ℕ):ℚ)) * (psi ^ (j+1+1) * d⁄dX ℚ phi) := by
        rw [map_neg, map_natCast]; ring
      rw [h2, coeff_C_mul] at h1
      have h3 : coeff (j+1) (psi^(j+1)) + coeff j (psi ^ (j+1+1) * d⁄dX ℚ phi) = 0 := by
        have hj : ((j+1 : ℕ):ℚ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hj
        push_cast at h1 ⊢
        linear_combination h1
      rw [h3, mul_zero]
  rw [← hD, hT, map_sum, Finset.sum_mul, map_sum, Finset.sum_congr rfl term]
  simp [ha]

def IsI (q : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = q

noncomputable def ex (G : ℚ⟦X⟧) (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n G

lemma ex_mul (G H : ℚ⟦X⟧) (n : ℕ) :
    ex (G * H) n = ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * ex G k * ex H (n-k) := by
  unfold ex
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i G * coeff j H),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Nat.cast_choose ℚ (by omega : k ≤ n)]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n-k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma ex_int_of_deriv (G H K : ℚ⟦X⟧) (h : d⁄dX ℚ G = d⁄dX ℚ H * K) (n : ℕ)
    (hH : ∀ m, m ≤ n → IsI (ex H m)) (hK0 : constantCoeff K = 0)
    (hK : ∀ m, m ≤ n → IsI (ex K m)) : IsI (ex G (n+1)) := by
  have s : ∀ L : ℚ⟦X⟧, ∀ m, ex (d⁄dX ℚ L) m = ex L (m+1) := by
    intro L m
    unfold ex
    rw [coeff_derivative, Nat.factorial_succ]; push_cast; ring
  rw [← s, h, ex_mul]
  have : ∀ k ∈ Finset.range (n+1), IsI ((n.choose k : ℚ) * ex (d⁄dX ℚ H) k * ex K (n-k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkn : k = n
    · refine ⟨0, ?_⟩
      subst hkn
      simp [ex, hK0]
    · obtain ⟨x, hx⟩ := hH (k+1) (by omega)
      obtain ⟨y, hy⟩ := hK (n-k) (by omega)
      exact ⟨(n.choose k : ℤ) * x * y, by rw [s, ← hx, ← hy]; push_cast; ring⟩
  choose! z hz using this
  exact ⟨∑ k ∈ Finset.range (n+1), z k, by push_cast; exact Finset.sum_congr rfl hz⟩

lemma integral (hF : F + 3 * F^2 + 6 * F^3 = X) (h0 : constantCoeff F = 0) (n : ℕ) :
    IsI (ex (A F) n) ∧ IsI (ex (C (1/2:ℚ) * (A F)^2) n) := by
  set U := A F with hU
  set V := C (1/2:ℚ) * U^2 with hV
  set W := C (1/6:ℚ) * U^3 with hW
  have hU0 : constantCoeff U = 0 := cc_A F h0
  have hV0 : constantCoeff V = 0 := by simp [hV, hU0]
  have dV : d⁄dX ℚ V = d⁄dX ℚ U * U := by
    have h : (C (1/2:ℚ) : ℚ⟦X⟧) * 2 = 1 := by
      rw [show (2 : ℚ⟦X⟧) = C (2:ℚ) from (map_ofNat C 2).symm, ← map_mul]; norm_num
    rw [hV, Derivation.leibniz, derivative_C, derivative_pow]
    simp only [smul_zero, add_zero, smul_eq_mul]
    norm_num only
    linear_combination (U * d⁄dX ℚ U) * h
  have dW : d⁄dX ℚ W = d⁄dX ℚ U * V := by
    have h : (C (1/6:ℚ) : ℚ⟦X⟧) * 3 = C (1/2:ℚ) := by
      rw [show (3 : ℚ⟦X⟧) = C (3:ℚ) from (map_ofNat C 3).symm, ← map_mul]; norm_num
    rw [hW, hV, Derivation.leibniz, derivative_C, derivative_pow]
    simp only [smul_zero, add_zero, smul_eq_mul]
    norm_num only
    linear_combination (U^2 * d⁄dX ℚ U) * h
  have main : ∀ n, ∀ m, m ≤ n → IsI (ex U m) ∧ IsI (ex V m) ∧ IsI (ex W m) := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := by omega
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
      · simp [ex, hU0]
      · simp [ex, hV0]
      · simp [ex, hW, hU0]
    | succ n ih =>
      intro m hm
      rcases Nat.lt_or_ge m (n+1) with h | h
      · exact ih m (by omega)
      obtain rfl : m = n+1 := by omega
      have hv : IsI (ex V (n+1)) :=
        ex_int_of_deriv V U U dV n (fun m hm => (ih m hm).1) hU0 (fun m hm => (ih m hm).1)
      have hw : IsI (ex W (n+1)) :=
        ex_int_of_deriv W U V dW n (fun m hm => (ih m hm).1) hV0 (fun m hm => (ih m hm).2.1)
      refine ⟨?_, hv, hw⟩
      obtain ⟨y, hy⟩ := hv
      obtain ⟨z, hz⟩ := hw
      have e : U + V + W = X := A_eq F hF
      have : ex U (n+1) + ex V (n+1) + ex W (n+1) = ex X (n+1) := by
        rw [← e]; unfold ex; simp only [map_add]; ring
      have hx : IsI (ex X (n+1)) := by
        refine ⟨if n = 0 then 1 else 0, ?_⟩
        unfold ex
        rw [coeff_X]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      obtain ⟨x, hx⟩ := hx
      exact ⟨x - y - z, by push_cast; rw [hx, hy, hz]; linear_combination -this⟩
  exact ⟨(main n n le_rfl).1, (main n n le_rfl).2.1⟩

lemma a_eq (hF : F + 3 * F^2 + 6 * F^3 = X) (h0 : constantCoeff F = 0) (n : ℕ) :
    (OeisA144637.a n : ℚ) = ex (A F) n := by
  unfold OeisA144637.a
  split_ifs with h
  · subst h; simp [ex, cc_A F h0]
  · have e : ((n - 1).factorial : ℚ) * (powCoeffs (-(n : ℚ)) (n - 1)).getD (n - 1) 0 = ex (A F) n := by
      rw [powCoeffs_eq]
      have : ((List.range (n-1+1)).map (fun k => coeff k (P n))).getD (n-1) 0 = coeff (n-1) (P n) := by
        simp [List.getD_eq_getElem?_getD]
      rw [this, ← lagrange F hF h0 n (by omega)]
      unfold ex
      rw [← Nat.mul_factorial_pred h]; push_cast; ring
    rw [e]
    obtain ⟨z, hz⟩ := (integral F hF h0 n).1
    rw [← hz, Rat.num_intCast]

lemma quot_eq (hF : F + 3 * F^2 + 6 * F^3 = X) (h0 : constantCoeff F = 0) (n : ℕ) :
    6 ^ n * OeisA144637.b n / (18 * n.factorial : ℤ) = coeff n (F^2) := by
  obtain ⟨y, hy⟩ := (integral F hF h0 n).2
  have hs : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * OeisA144637.a k * OeisA144637.a (n - k))
      = 2 * y := by
    have : ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * OeisA144637.a k * OeisA144637.a (n - k) : ℤ) : ℚ)
        = ex (A F * A F) n := by
      rw [ex_mul]; push_cast
      simp only [a_eq F hF h0]
    have e2 : ex (A F * A F) n = 2 * ex (C (1/2:ℚ) * (A F)^2) n := by
      unfold ex; rw [coeff_C_mul, pow_two]; ring
    rw [e2, ← hy] at this
    exact_mod_cast this
  have hb : OeisA144637.b n = y := by
    unfold OeisA144637.b; rw [hs]; omega
  have key : (6:ℤ) ^ n * y = (18 * n.factorial : ℤ) * coeff n (F^2) := by
    have : ex (C (1/2:ℚ) * (A F)^2) n
        = (n.factorial : ℚ) * 18 * (1/6)^n * ((coeff n (F^2) : ℤ) : ℚ) := by
      have e : C (1/2:ℚ) * (A F)^2 = C (18:ℚ) * rescale (1/6 : ℚ) ((F^2).map (Int.castRingHom ℚ)) := by
        unfold A
        rw [map_pow, map_pow, mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
        norm_num
      rw [e]; unfold ex
      rw [coeff_C_mul, coeff_rescale, coeff_map, eq_intCast]; ring
    rw [this] at hy
    have : (6:ℚ) ^ n * (y:ℚ) = (18 * n.factorial : ℚ) * ((coeff n (F^2) : ℤ) : ℚ) := by
      rw [hy, one_div, inv_pow]
      field_simp
    exact_mod_cast this
  rw [hb, key]
  exact Int.mul_ediv_cancel_left _ (by positivity)

lemma sq_coeff (g : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (g^2) = if 2 ∣ n then coeff (n/2) g else 0 := by
  set p : Polynomial (ZMod 2) := trunc (n+1) g with hp
  have h1 : coeff n (g^2) = ((p^2 : Polynomial (ZMod 2))).coeff n := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow, pow_two, pow_two, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, hp, coeff_trunc, coeff_trunc,
      if_pos (by omega), if_pos (by omega)]
  rw [h1, ← ZMod.expand_card, Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [hp, coeff_trunc, if_pos (by omega)]
  · rfl

lemma parity (g : (ZMod 2)⟦X⟧) (hg : g + g^2 = X) (h0 : constantCoeff g = 0) (n : ℕ) (hn : 2 ≤ n) :
    coeff n (g^2) = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sq_coeff]
    split_ifs with h
    swap
    · simp only [zero_ne_one, false_iff]
      rintro ⟨k, hk, rfl⟩
      exact h (dvd_pow_self 2 (by omega))
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (by norm_num)]
    have hm : coeff m g = coeff m (X : (ZMod 2)⟦X⟧) + coeff m (g^2) := by
      have := congrArg (coeff m) hg
      rw [map_add] at this
      rw [← this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      have : coeff 1 (g^2) = 0 := by rw [sq_coeff]; simp
      rw [hm, this]
      simp only [coeff_one_X, add_zero, true_iff]
      exact ⟨1, le_rfl, rfl⟩
    · rw [hm, coeff_X, if_neg (by omega), zero_add, ih m (by omega) h2]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k+1, by omega, by rw [pow_succ]; ring⟩
      · rintro ⟨k, hk, e⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
        rw [pow_succ] at e
        have e' : m = 2^j := by omega
        refine ⟨j, ?_, e'⟩
        rcases j with _ | j
        · simp at e'; omega
        · omega

noncomputable def Phi (G : ℤ⟦X⟧) : ℤ⟦X⟧ := X - 3 * G^2 - 6 * G^3
noncomputable def it : ℕ → ℤ⟦X⟧
  | 0 => 0
  | k+1 => Phi (it k)

lemma it_cc (k : ℕ) : constantCoeff (it k) = 0 := by
  induction k with
  | zero => simp [it]
  | succ k ih => simp [it, Phi, ih]

lemma contr (G H : ℤ⟦X⟧) (hG : constantCoeff G = 0) (hH : constantCoeff H = 0) (m : ℕ)
    (h : (X:ℤ⟦X⟧)^m ∣ G - H) : (X:ℤ⟦X⟧)^(m+1) ∣ Phi G - Phi H := by
  have e : Phi G - Phi H = (G - H) * -(3 * (G + H) + 6 * (G^2 + G*H + H^2)) := by unfold Phi; ring
  rw [e, pow_succ]
  refine mul_dvd_mul h ?_
  rw [X_dvd_iff]; simp [hG, hH]

lemma it_step (k : ℕ) : (X:ℤ⟦X⟧)^(k+1) ∣ it (k+1) - it k := by
  induction k with
  | zero => rw [zero_add, pow_one, X_dvd_iff, map_sub, it_cc, it_cc, sub_zero]
  | succ k ih => exact contr _ _ (it_cc _) (it_cc _) _ ih

lemma it_stable (k d : ℕ) : (X:ℤ⟦X⟧)^(k+1) ∣ it (k+d) - it k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := (pow_dvd_pow (X:ℤ⟦X⟧) (show k+1 ≤ k+d+1 by omega)).trans (it_step (k+d))
    have := dvd_add h ih
    rwa [sub_add_sub_cancel] at this

lemma exists_F : ∃ F : ℤ⟦X⟧, F + 3 * F^2 + 6 * F^3 = X ∧ constantCoeff F = 0 := by
  set F : ℤ⟦X⟧ := PowerSeries.mk (fun n => coeff n (it (n+1))) with hF
  have h0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF, coeff_mk, coeff_zero_eq_constantCoeff_apply, it_cc]
  have agree : ∀ N, (X:ℤ⟦X⟧)^N ∣ F - it N := by
    intro N
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨d, hd⟩ : ∃ d, N = m+1+d := ⟨N - (m+1), by omega⟩
    have := (X_pow_dvd_iff.mp (it_stable (m+1) d)) m (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, hd, this, hF, coeff_mk, sub_self]
  have fix : F = Phi F := by
    ext m
    have h1 := (X_pow_dvd_iff.mp (agree (m+1))) m (by omega)
    have h2 := (X_pow_dvd_iff.mp (contr F (it m) h0 (it_cc m) m (agree m))) m (by omega)
    rw [map_sub, sub_eq_zero] at h1 h2
    rw [h1, h2]; rfl
  refine ⟨F, ?_, h0⟩
  unfold Phi at fix
  linear_combination fix

end BdA

open BdA in
public theorem solution : type_of% @_root_.OeisA144637.b_odd_iff := by
  intro n hn
  obtain ⟨F, hF, h0⟩ := exists_F
  rw [quot_eq F hF h0]
  set g := F.map (Int.castRingHom (ZMod 2)) with hg
  have h1 : g + g^2 = X := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hF
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, ← hg] at h
    have h3 : (3 : (ZMod 2)⟦X⟧) = 1 := by
      rw [show (3 : (ZMod 2)⟦X⟧) = C (3 : ZMod 2) from (map_ofNat C 3).symm,
        show (3 : ZMod 2) = 1 by decide, map_one]
    have h6 : (6 : (ZMod 2)⟦X⟧) = 0 := by
      rw [show (6 : (ZMod 2)⟦X⟧) = C (6 : ZMod 2) from (map_ofNat C 6).symm,
        show (6 : ZMod 2) = 0 by decide, map_zero]
    rw [h3, h6] at h
    linear_combination h
  have h2 : constantCoeff g = 0 := by
    have : coeff 0 g = 0 := by
      rw [hg, coeff_map, coeff_zero_eq_constantCoeff_apply, h0, map_zero]
    simpa using this
  rw [← parity g h1 h2 n hn, hg, ← map_pow, coeff_map, eq_intCast]
  generalize coeff n (F^2) = z
  rw [← ZMod.intCast_mod z 2]
  rcases Int.emod_two_eq_zero_or_one z with h | h <;> simp [h]
