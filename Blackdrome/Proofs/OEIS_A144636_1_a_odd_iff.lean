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
public import Blackdrome.Statements.OEIS_A144636_1
import Blackdrome.Statements.OEIS_A144636_1

open PowerSeries Finset
open OeisA144636

namespace BdrSol

noncomputable def g : PowerSeries ℤ := X * (1 + 3 * X + 6 * X ^ 2)

noncomputable def c : ℕ → ℤ
  | n => (if n = 1 then 1 else 0) - ∑ k : Fin n, c k.val * coeff n (g ^ k.val)
termination_by n => n
decreasing_by exact k.isLt

lemma coeff_low {R : Type*} [CommRing R] (Q : PowerSeries R) {m k : ℕ} (h : m < k) :
    coeff m ((X * Q) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]

lemma coeff_diag {R : Type*} [CommRing R] (Q : PowerSeries R) (hQ : constantCoeff Q = 1) (n : ℕ) :
    coeff n ((X * Q) ^ n) = 1 := by
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow, hQ, one_pow]

lemma c_sum (n : ℕ) : ∑ k ∈ range (n+1), c k * coeff n (g ^ k) = if n = 1 then 1 else 0 := by
  rw [sum_range_succ]
  have h1 : coeff n (g ^ n) = 1 := coeff_diag _ (by simp) n
  rw [h1, mul_one]
  conv_lhs => arg 2; rw [c]
  rw [Fin.sum_univ_eq_sum_range (fun k => c k * coeff n (g ^ k))]
  ring

lemma two0 : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C (R := ZMod 2)) 2, h, map_zero]

lemma frob (j : ℕ) : (X + X ^ 2 : PowerSeries (ZMod 2)) ^ (2^j) = X ^ (2^j) + X ^ (2^(j+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ 2 j, pow_mul, ih, add_sq, two0]
    simp only [zero_mul, add_zero, ← pow_mul, ← pow_succ]

open Classical in
noncomputable def d (n : ℕ) : ZMod 2 := if ∃ j : ℕ, n = 2^j then 1 else 0

lemma d_sum (n : ℕ) : ∑ k ∈ range (n+1), d k * coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ k)
    = if n = 1 then 1 else 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : d 0 = 0 := by
      unfold d
      rw [if_neg]
      rintro ⟨j, hj⟩
      have := Nat.two_pow_pos j
      omega
    simp [this]
  set L := Nat.log 2 n with hL
  have hsub : (range (L+1)).image (fun j => 2^j) ⊆ range (n+1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    rw [mem_range] at hj ⊢
    have h1 : 2^j ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2^L ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega
  rw [← sum_subset hsub]
  · rw [sum_image (fun x _ y _ h => Nat.pow_right_injective le_rfl h)]
    let t : ℕ → ZMod 2 := fun j => if n = 2^j then 1 else 0
    have : ∀ j ∈ range (L+1), d (2^j) * coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ (2^j))
        = t j - t (j+1) := by
      intro j _
      have hd : d (2^j) = 1 := by unfold d; rw [if_pos ⟨j, rfl⟩]
      rw [hd, one_mul, frob, map_add, coeff_X_pow, coeff_X_pow, CharTwo.sub_eq_add]
    rw [sum_congr rfl this, sum_range_sub']
    have h3 : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h4 : t (L+1) = 0 := by
      simp only [t]; rw [if_neg]; omega
    rw [h4, sub_zero]
    simp only [t, pow_zero]
  · intro k hk hk'
    have : d k = 0 := by
      unfold d
      rw [if_neg]
      rintro ⟨j, rfl⟩
      apply hk'
      refine mem_image.2 ⟨j, mem_range.2 ?_, rfl⟩
      have : j ≤ L := Nat.le_log_of_pow_le (by norm_num) (by rw [mem_range] at hk; omega)
      omega
    rw [this, zero_mul]

lemma c_mod (n : ℕ) : (c n : ZMod 2) = d n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    let φ := Int.castRingHom (ZMod 2)
    have hg : PowerSeries.map φ g = X + X^2 := by
      have h3 : (3 : PowerSeries (ZMod 2)) = 1 := by
        rw [show (3 : PowerSeries (ZMod 2)) = 2 + 1 by norm_num, two0, zero_add]
      have h6 : (6 : PowerSeries (ZMod 2)) = 0 := by
        rw [show (6 : PowerSeries (ZMod 2)) = 2 * 3 by norm_num, two0, zero_mul]
      simp only [g, map_mul, map_add, map_one, map_pow, map_X, map_ofNat, h3, h6]
      ring
    have h1 := congrArg φ (c_sum n)
    rw [map_sum] at h1
    have h2 : ∀ k, φ (c k * coeff n (g ^ k)) = (c k : ZMod 2) * coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ k) := by
      intro k
      rw [map_mul, ← hg, ← map_pow, coeff_map]
      rfl
    simp only [h2] at h1
    have h5 : φ (if n = 1 then 1 else 0) = if n = 1 then 1 else 0 := by
      split <;> simp
    rw [h5, ← d_sum n, sum_range_succ, sum_range_succ] at h1
    have h6 : ∑ k ∈ range n, (c k : ZMod 2) * coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ k)
        = ∑ k ∈ range n, d k * coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ k) :=
      sum_congr rfl (fun k hk => by rw [ih k (mem_range.1 hk)])
    have h7 : coeff n ((X + X^2 : PowerSeries (ZMod 2)) ^ n) = 1 := by
      rw [show (X + X^2 : PowerSeries (ZMod 2)) = X * (1 + X) by ring]
      exact coeff_diag _ (by simp) n
    rw [h6, h7, mul_one, mul_one] at h1
    exact add_left_cancel h1

noncomputable def P : PowerSeries ℚ := 1 + C (1/2 : ℚ) * X + C (1/6 : ℚ) * X^2
noncomputable def f : PowerSeries ℚ := X * P
noncomputable def b (n : ℕ) : ℚ := (c n : ℚ) / 6 ^ (n - 1)

lemma c0 : c 0 = 0 := by rw [c]; simp

lemma b_sum (n : ℕ) : ∑ k ∈ range (n+1), b k * coeff n (f ^ k) = if n = 1 then 1 else 0 := by
  have hr : rescale (6:ℚ) f = C (6:ℚ) * PowerSeries.map (Int.castRingHom ℚ) g := by
    have e1 : C (6:ℚ) * C (1/2 : ℚ) = 3 := by
      rw [← map_mul, ← map_ofNat (C (R := ℚ)) 3]; norm_num
    have e2 : C (6:ℚ) * C (6:ℚ) * C (1/6 : ℚ) = C (6:ℚ) * 1 := by
      rw [← map_mul, ← map_mul, mul_one]; norm_num
    have e3 : (6 : PowerSeries ℚ) = C (6:ℚ) := (map_ofNat (C (R := ℚ)) 6).symm
    have hC : ∀ r : ℚ, rescale (6:ℚ) (C r) = C r := by
      intro r; ext m; rw [coeff_rescale, coeff_C]; split <;> simp_all
    simp only [f, P, g, map_mul, map_add, map_one, map_pow, rescale_X, hC, map_X, map_ofNat]
    rw [e3]
    linear_combination (C (6:ℚ) * X^2) * e1 + (X^3 * C (6:ℚ)) * e2
  have key : ∀ k, (6:ℚ)^n * coeff n (f^k) = 6^k * ((coeff n (g^k) : ℤ) : ℚ) := by
    intro k
    have := congrArg (fun F => coeff n (F^k)) hr
    simp only [← map_pow, coeff_rescale, mul_pow, coeff_C_mul] at this
    rw [this, coeff_map]
    rfl
  have h := congrArg (fun z : ℤ => (z : ℚ)) (c_sum n)
  simp only [Int.cast_sum, Int.cast_mul] at h
  have h2 : ∀ k ∈ range (n+1), (6:ℚ)^(n-1) * (b k * coeff n (f ^ k))
      = (c k : ℚ) * ((coeff n (g^k) : ℤ) : ℚ) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [b, c0]
    have hn : 0 < n := by rw [mem_range] at hk; omega
    have e1 : (6:ℚ)^n = 6^(n-1) * 6 := by rw [← pow_succ]; congr 1; omega
    have e2 : (6:ℚ)^k = 6^(k-1) * 6 := by rw [← pow_succ]; congr 1; omega
    have := key k
    rw [e1, e2] at this
    have h3 : (6:ℚ)^(n-1) * coeff n (f^k) = 6^(k-1) * ((coeff n (g^k) : ℤ) : ℚ) := by
      apply mul_right_cancel₀ (show (6:ℚ) ≠ 0 by norm_num)
      linear_combination this
    unfold b
    rw [mul_left_comm, h3]
    field_simp
  rw [← sum_congr rfl h2, ← mul_sum] at h
  apply mul_left_cancel₀ (show (6:ℚ)^(n-1) ≠ 0 by positivity)
  rw [h]
  split
  · next h1 => subst h1; simp
  · simp

lemma lagrange (n : ℕ) (hn : 1 ≤ n) : coeff (n-1) (P⁻¹ ^ n) = n * b n := by
  have hP : constantCoeff P = 1 := by simp [P]
  have hinv : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by rw [hP]; norm_num)
  set F : PowerSeries ℚ := ∑ k ∈ range (n+1), C (b k) * f^k with hF
  have hFc : ∀ m ≤ n, coeff m F = if m = 1 then 1 else 0 := by
    intro m hm
    rw [← b_sum m, hF, map_sum]
    simp only [coeff_C_mul]
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range] at hk
    rw [f, coeff_low P (by omega), mul_zero]
  have hD : ∀ m < n, coeff m (d⁄dX ℚ F) = coeff m 1 := by
    intro m hm
    rw [coeff_derivative, hFc (m+1) (by omega), coeff_one]
    by_cases h : m = 0
    · subst h; simp
    · rw [if_neg (by omega), if_neg h, zero_mul]
  have h1 : coeff (n-1) (d⁄dX ℚ F * P⁻¹ ^ n) = coeff (n-1) (P⁻¹ ^ n) := by
    conv_rhs => rw [← one_mul (P⁻¹ ^ n)]
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [hD p.1 (by omega)]
  have h2 : ∀ k ∈ range (n+1), coeff (n-1) (d⁄dX ℚ (C (b k) * f^k) * P⁻¹ ^ n)
      = if k = n then n * b n else 0 := by
    intro k hk
    rw [mem_range] at hk
    have hDk : d⁄dX ℚ (C (b k) * f^k) = C (b k) * ((k : PowerSeries ℚ) * f^(k-1) * d⁄dX ℚ f) := by
      rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul, derivative_pow]
    rw [hDk]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [if_neg (by omega)]; simp
    obtain ⟨m, hm⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have hdf : d⁄dX ℚ f = P + X * d⁄dX ℚ P := by
      rw [f, Derivation.leibniz, derivative_X]
      simp only [smul_eq_mul, mul_one]
      ring
    have hprod : C (b k) * ((k : PowerSeries ℚ) * f^(k-1) * d⁄dX ℚ f) * P⁻¹ ^ n
        = C (b k * k) * (X^(k-1) * (P⁻¹^m + X * (d⁄dX ℚ P * P⁻¹^(m+1)))) := by
      have e : P^(k-1) * P⁻¹^n = P⁻¹^(m+1) := by
        rw [show n = (k-1) + (m+1) by omega, pow_add, ← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
      have e' : P * P⁻¹^(m+1) = P⁻¹^m := by
        rw [pow_succ', ← mul_assoc, hinv, one_mul]
      rw [hdf, map_mul, map_natCast, ← e', ← e, f, mul_pow]
      ring
    rw [hprod, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
      show n - 1 - (k-1) = m by omega]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · have : k = n := by omega
      rw [if_pos this, hm0, map_add, coeff_zero_X_mul, pow_zero, coeff_zero_one, this]
      ring
    · rw [if_neg (by omega)]
      have hder : d⁄dX ℚ (P⁻¹^m) = -((m : PowerSeries ℚ) * (d⁄dX ℚ P * P⁻¹^(m+1))) := by
        rw [derivative_pow, derivative_inv', show m+1 = (m-1)+2 by omega, pow_add]
        ring
      have h3 : coeff m (X * d⁄dX ℚ (P⁻¹^m)) = m * coeff m (P⁻¹^m) := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
        rw [coeff_succ_X_mul, coeff_derivative]
        push_cast; ring
      rw [hder, mul_neg, map_neg, mul_left_comm, ← map_natCast (C (R := ℚ)) m, coeff_C_mul] at h3
      have h4 : coeff m (X * (d⁄dX ℚ P * P⁻¹^(m+1))) = - coeff m (P⁻¹^m) := by
        have hmq : (m:ℚ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hmq
        linear_combination -h3
      rw [map_add, h4, add_neg_cancel, mul_zero]
  rw [← h1, hF, map_sum, sum_mul, map_sum, sum_congr rfl h2, sum_ite_eq' (range (n+1)) n,
    if_pos (by simp)]

lemma pc_eq (n : ℕ) : ∀ k, powCoeffs (-(n:ℚ)) k = (List.range (k+1)).map (fun i => coeff i (P⁻¹^n)) := by
  have hP : constantCoeff P = 1 := by simp [P]
  have hinv : P * P⁻¹ = 1 := PowerSeries.mul_inv_cancel P (by rw [hP]; norm_num)
  set F := P⁻¹^n with hF
  have ode : P * d⁄dX ℚ F = -(C (n:ℚ) * (d⁄dX ℚ P * F)) := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [hF, h0]
    have e : P * P⁻¹^(n+1) = F := by rw [pow_succ', ← mul_assoc, hinv, one_mul]
    have : d⁄dX ℚ F = -((n : PowerSeries ℚ) * (d⁄dX ℚ P * P⁻¹^(n+1))) := by
      rw [hF, derivative_pow, derivative_inv', show n+1 = (n-1)+2 by omega, pow_add]
      ring
    rw [this, ← e, map_natCast]; ring
  have hdP : d⁄dX ℚ P = C (1/2 : ℚ) + C (2 * (1/6) : ℚ) * X := by
    have h2 : d⁄dX ℚ (X^2 : PowerSeries ℚ) = 2 * X := by
      rw [derivative_pow, derivative_X]; simp
    simp only [P, map_add, Derivation.map_one_eq_zero, ← smul_eq_C_mul, Derivation.map_smul, derivative_X, h2]
    simp only [smul_eq_C_mul, map_mul, map_ofNat]
    ring
  have ode' : d⁄dX ℚ F + C (1/2:ℚ) * (X * d⁄dX ℚ F) + C (1/6:ℚ) * (X * (X * d⁄dX ℚ F))
      = -(C (n:ℚ) * (C (1/2 : ℚ) * F + C (2 * (1/6) : ℚ) * (X * F))) := by
    rw [hdP] at ode
    unfold P at ode
    linear_combination ode
  have r0 : coeff 1 F = -(n:ℚ) * (1/2) * coeff 0 F := by
    have := congrArg (coeff 0) ode'
    simp only [map_add, map_neg, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative] at this
    simp at this ⊢
    linear_combination this
  have r1 : ∀ j, coeff (j+2) F * (j+2) = (-(n:ℚ) - (j+1)) * (1/2) * coeff (j+1) F
      + (2 * -(n:ℚ) - j) * (1/6) * coeff j F := by
    intro j
    have := congrArg (coeff (j+1)) ode'
    simp only [map_add, map_neg, coeff_C_mul, coeff_succ_X_mul] at this
    cases j with
    | zero =>
      simp only [coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative] at this
      push_cast at this ⊢
      linear_combination this
    | succ i =>
      simp only [coeff_succ_X_mul, coeff_derivative] at this
      push_cast at this ⊢
      linear_combination this
  have h00 : coeff 0 F = 1 := by
    rw [coeff_zero_eq_constantCoeff, hF, map_pow, constantCoeff_inv, hP, inv_one, one_pow]
  intro k
  induction k with
  | zero => simp [powCoeffs, ← coeff_zero_eq_constantCoeff_apply, h00]
  | succ k ih =>
    rw [List.range_succ, List.map_append, ← ih]
    simp only [powCoeffs, List.map_cons, List.map_nil]
    congr 2
    have get : ∀ i ≤ k, (powCoeffs (-(n:ℚ)) k).getD i 0 = coeff i F := by
      intro i hi
      rw [ih, List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    rw [get k le_rfl, get (k-1) (by omega), div_eq_iff (by positivity)]
    cases k with
    | zero =>
      rw [if_neg (by omega), r0]
      push_cast; ring
    | succ j =>
      rw [if_pos (by omega), Nat.add_sub_cancel]
      have := r1 j
      push_cast
      linear_combination -this

lemma integ (k : ℕ) : ∀ n, ∃ z : ℤ, (n.factorial : ℚ) * coeff n (f^k) = k.factorial * z := by
  induction k with
  | zero =>
    intro n
    refine ⟨if n = 0 then 1 else 0, ?_⟩
    rw [pow_zero, coeff_one]
    split
    · next h => subst h; simp
    · simp
  | succ k ih =>
    have hdf : d⁄dX ℚ f = 1 + X + C (1/2:ℚ) * X^2 := by
      have e : f = X + C (1/2:ℚ) * X^2 + C (1/6:ℚ) * X^3 := by unfold f P; ring
      have h2 : d⁄dX ℚ (X^2 : PowerSeries ℚ) = C 2 * X := by
        rw [derivative_pow, derivative_X, map_ofNat]; simp
      have h3 : d⁄dX ℚ (X^3 : PowerSeries ℚ) = C 3 * X^2 := by
        rw [derivative_pow, derivative_X, map_ofNat]; simp
      have a1 : C (1/2:ℚ) * C 2 = 1 := by rw [← map_mul]; norm_num
      have a2 : C (1/6:ℚ) * C 3 = C (1/2 : ℚ) := by rw [← map_mul]; norm_num
      rw [e]
      simp only [map_add, ← smul_eq_C_mul, Derivation.map_smul, derivative_X, h2, h3]
      simp only [smul_eq_C_mul]
      linear_combination X * a1 + X^2 * a2
    intro n
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [f, coeff_low P (by omega)]; simp
    | succ n =>
      have main : coeff (n+1) (f^(k+1)) * (n+1) = (k+1) *
          (coeff n (f^k) + coeff n (f^k * X) + (1/2) * coeff n (f^k * X^2)) := by
        have h := coeff_derivative (f^(k+1)) n
        rw [← h, derivative_pow, Nat.add_sub_cancel, hdf, ← map_natCast (C (R := ℚ)) (k+1), mul_assoc,
          coeff_C_mul]
        push_cast
        congr 1
        rw [mul_add, mul_add, mul_one, map_add, map_add, mul_left_comm, coeff_C_mul]
      have t1 : ∃ z : ℤ, (n.factorial : ℚ) * coeff n (f^k * X) = k.factorial * z := by
        cases n with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          obtain ⟨z, hz⟩ := ih m
          refine ⟨(m+1) * z, ?_⟩
          rw [coeff_succ_mul_X, Nat.factorial_succ]
          push_cast
          linear_combination ((m:ℚ)+1) * hz
      have t2 : ∃ z : ℤ, (n.factorial : ℚ) * ((1/2) * coeff n (f^k * X^2)) = k.factorial * z := by
        rcases n with _ | _ | m
        · exact ⟨0, by rw [coeff_mul_X_pow']; simp⟩
        · exact ⟨0, by rw [coeff_mul_X_pow']; simp⟩
        · obtain ⟨z, hz⟩ := ih m
          obtain ⟨w, hw⟩ := Nat.two_dvd_mul_add_one (m+1) |>.imp (fun _ h => h)
          refine ⟨(w:ℤ) * z, ?_⟩
          have hw' : ((m:ℚ)+2) * ((m:ℚ)+1) = 2 * w := by
            have : ((m+1) * (m+1+1) : ℚ) = 2 * w := by exact_mod_cast hw
            linear_combination this
          rw [show m+1+1 = m+2 by omega, coeff_mul_X_pow, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          linear_combination (w:ℚ) * hz + ((m.factorial : ℚ) * coeff m (f^k) / 2) * hw'
      obtain ⟨z0, h0⟩ := ih n
      obtain ⟨z1, h1⟩ := t1
      obtain ⟨z2, h2⟩ := t2
      refine ⟨z0 + z1 + z2, ?_⟩
      rw [Nat.factorial_succ n, Nat.factorial_succ k]
      push_cast
      linear_combination (n.factorial : ℚ) * main + ((k:ℚ)+1) * (h0 + h1 + h2)

lemma b_int (n : ℕ) : ∃ z : ℤ, (n.factorial : ℚ) * b n = z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := b_sum n
    rw [sum_range_succ, show coeff n (f^n) = 1 from coeff_diag P (by simp [P]) n, mul_one] at h
    have : ∀ k, ∃ z : ℤ, k < n → (n.factorial : ℚ) * (b k * coeff n (f^k)) = z := by
      intro k
      by_cases hk : k < n
      · obtain ⟨x, hx⟩ := ih k hk
        obtain ⟨y, hy⟩ := integ k n
        refine ⟨x * y, fun _ => ?_⟩
        push_cast
        rw [← hx]
        linear_combination (b k) * hy
      · exact ⟨0, fun h => absurd h hk⟩
    choose z hz using this
    refine ⟨(if n = 1 then 1 else 0) - ∑ k ∈ range n, z k, ?_⟩
    have h' : b n = (if n = 1 then 1 else 0) - ∑ k ∈ range n, b k * coeff n (f^k) := by
      linear_combination h
    rw [h', mul_sub, mul_sum, sum_congr rfl (fun k hk => hz k (mem_range.1 hk))]
    push_cast
    split
    · next h1 => subst h1; simp
    · simp

end BdrSol

open BdrSol in
public theorem solution : type_of% @_root_.OeisA144636.a_odd_iff := by
  intro n hn
  obtain ⟨z, hz⟩ := b_int n
  have ha : a n = z := by
    unfold a
    rw [if_neg (by omega), pc_eq]
    have : ((List.range (n - 1 + 1)).map (fun i => coeff i (P⁻¹^n))).getD (n-1) 0
        = coeff (n-1) (P⁻¹^n) := by
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [this, lagrange n hn]
    have e : ((n-1).factorial : ℚ) * (n * b n) = z := by
      rw [← hz, ← Nat.mul_factorial_pred (show n ≠ 0 by omega)]
      push_cast; ring
    rw [e, Rat.num_intCast]
  have hq : (6:ℤ)^(n-1) * a n = n.factorial * c n := by
    have : (6:ℚ)^(n-1) * z = n.factorial * c n := by
      rw [← hz]; unfold b; field_simp
    rw [ha]; exact_mod_cast this
  rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast n.factorial_ne_zero)]
  have h2 : c n % 2 = 1 ↔ (c n : ZMod 2) = 1 := by
    rw [show (1 : ZMod 2) = ((1:ℤ) : ZMod 2) by simp, ZMod.intCast_eq_intCast_iff']
    norm_num
  rw [h2, c_mod]
  unfold d
  split
  · next h => simp [h]
  · next h => simp [h]
