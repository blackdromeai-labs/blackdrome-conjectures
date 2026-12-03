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

public
import Blackdrome.Statements.OEIS_A397356_1

open PowerSeries OeisA397356

namespace Sol

abbrev F := ZMod 3

lemma cube (f : F⟦X⟧) : f ^ 3 = expand 3 (by norm_num) f := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := F) 3 (by norm_num) (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

lemma pow3 (f : F⟦X⟧) (k : ℕ) : ∀ m, coeff m (f ^ (3 ^ k)) =
    if 3 ^ k ∣ m then coeff (m / 3 ^ k) f else 0 := by
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [pow_succ, pow_mul, cube, coeff_expand]
    by_cases h3 : 3 ∣ m
    · obtain ⟨q, rfl⟩ := h3
      rw [if_pos (dvd_mul_right 3 q), Nat.mul_div_cancel_left _ (by norm_num), ih,
        mul_comm (3^k) 3]
      simp only [Nat.mul_dvd_mul_iff_left (show 0 < 3 by norm_num),
        Nat.mul_div_mul_left _ _ (show 0 < 3 by norm_num)]
    · rw [if_neg h3, if_neg]
      intro h
      exact h3 (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero k)) (by rwa [pow_succ] at *))

lemma three0 : (3 : F⟦X⟧) = 0 := by
  have : ((3 : ℕ) : F⟦X⟧) = C ((3 : ℕ) : F) := (map_natCast (C (R := F)) 3).symm
  rw [ZMod.natCast_self, map_zero] at this
  exact_mod_cast this

lemma key (r a : ℕ) (hr : r % 3 = 1) (ha : a % 3 = 2) :
    coeff r ((1 - X : F⟦X⟧) ^ (a - 1) * (1 + X) ^ (3 * r + 1)) = 0 := by
  set G : F⟦X⟧ := (1 - X) ^ (a - 1) * (1 + X) ^ (3 * r + 1) with hG
  set Fz : F⟦X⟧ := (1 - X) ^ a * (1 + X) ^ (3 * r + 2) with hF
  have e1 : (1 - X : F⟦X⟧) ^ a = (1 - X) ^ (a - 1) * (1 - X) := by
    rw [← pow_succ]; congr 1; omega
  have ca : (a : F⟦X⟧) = 2 := by
    conv_lhs => rw [← Nat.div_add_mod a 3, ha]
    push_cast; rw [three0]; ring
  have cr : (r : F⟦X⟧) = 1 := by
    conv_lhs => rw [← Nat.div_add_mod r 3, hr]
    push_cast; rw [three0]; ring
  have d1 : d⁄dX F (1 - X : F⟦X⟧) = -1 := by simp
  have d2 : d⁄dX F (1 + X : F⟦X⟧) = 1 := by simp
  have main : X * d⁄dX F Fz - Fz = -G := by
    rw [hF, Derivation.leibniz, derivative_pow, derivative_pow, d1, d2, hG,
      show 3 * r + 2 - 1 = 3 * r + 1 by omega, e1,
      show (1 + X : F⟦X⟧) ^ (3 * r + 2) = (1+X)^(3*r+1) * (1+X) by rw [← pow_succ]]
    simp only [smul_eq_mul]
    push_cast
    rw [ca, cr]
    linear_combination (-(X : F⟦X⟧) ^ 2 * (1 - X) ^ (a - 1) * (1 + X) ^ (3 * r + 1)
      + (X - X ^ 3) * (1 - X) ^ (a - 1) * (1 + X) ^ (3 * r)) * three0
  have h := congrArg (coeff r) main
  have hx : coeff r (X * d⁄dX F Fz) = coeff r Fz := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_derivative]
    have : ((s : F) + 1) = 1 := by
      have : (((s+1 : ℕ)) : F) = 1 := by
        rw [← ZMod.natCast_mod, show (s+1) % 3 = 1 by omega, Nat.cast_one]
      simpa using this
    rw [this, mul_one]
  rw [map_sub, hx, sub_self, map_neg] at h
  exact neg_eq_zero.mp h.symm

lemma key2 (r a : ℕ) (hr : r % 3 ≠ 0) (ha : a % 3 = (2 * r) % 3) :
    coeff r ((1 - X : F⟦X⟧) ^ (a - 1) * (1 + X) ^ (3 * r + 1)) = 0 := by
  rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with h | h
  · exact key r a h (by omega)
  · obtain ⟨q, hq⟩ : 3 ∣ a - 1 := by omega
    have : (1 - X : F⟦X⟧) ^ (a - 1) * (1 + X) ^ (3 * r + 1)
        = ((1 - X) ^ q * (1 + X) ^ r) ^ 3 * (1 + X) := by
      rw [hq]; ring
    rw [this, cube, mul_add, mul_one, map_add]
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [coeff_succ_mul_X, coeff_expand_of_not_dvd _ _ _ (by omega),
      coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

lemma vanish (m : ℕ) (hm : 0 < m) :
    coeff m ((1 - X : F⟦X⟧) ^ (6 * m ^ 2 + 2 * m - 1) * (1 + X) ^ (3 * m + 1)) = 0 := by
  obtain ⟨w, r, hr, hmr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by norm_num)
  set a := 6 * m * r + 2 * r with ha
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
  have hal : 6 * m ^ 2 + 2 * m = a * 3 ^ w := by rw [ha, hmr]; ring
  have ha1 : 1 ≤ a := by omega
  have hq : 0 < 3 ^ w := by positivity
  set P : F⟦X⟧ := (1 - X) ^ a * (1 + X) ^ (3 * r) with hP
  set h : F⟦X⟧ := mk (fun n => if n = 0 then 1 else 2) with hh
  have hh1 : (1 - X) * h = 1 + X := by
    ext n
    rw [sub_mul, one_mul, map_sub, map_add]
    rcases n with _ | n
    · simp [hh]
    · rw [coeff_succ_X_mul]
      rcases n with _ | n
      · simp [hh, coeff_X]; decide
      · simp [hh, coeff_X, coeff_one]
  have e : (1 - X : F⟦X⟧) ^ (6 * m ^ 2 + 2 * m - 1) * (1 + X) ^ (3 * m + 1)
      = P ^ (3 ^ w) * h := by
    have hne : (1 - X : F⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp at this
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← pow_succ',
      show 6 * m ^ 2 + 2 * m - 1 + 1 = a * 3 ^ w by
        have : 1 ≤ a * 3 ^ w := Nat.mul_pos ha1 hq
        omega,
      show (1 - X) * (P ^ 3 ^ w * h) = P ^ 3 ^ w * ((1 - X) * h) by ring, hh1, hP,
      mul_pow, ← pow_mul, ← pow_mul,
      show 3 * m + 1 = 3 * r * 3 ^ w + 1 by rw [hmr]; ring, pow_succ]
    ring
  have e2 : (1 - X : F⟦X⟧) ^ (a - 1) * (1 + X) ^ (3 * r + 1) = P * h := by
    have hne : (1 - X : F⟦X⟧) ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp at this
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← pow_succ', show a - 1 + 1 = a by omega,
      show (1 - X) * (P * h) = P * ((1 - X) * h) by ring, hh1, hP, pow_succ]
    ring
  have red : coeff m (P ^ (3 ^ w) * h) = coeff r (P * h) := by
    rw [coeff_mul, coeff_mul]
    symm
    refine Finset.sum_bij_ne_zero (fun x _ _ => (3 ^ w * x.1, 3 ^ w * x.2)) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      dsimp only; rw [← mul_add, hx, hmr]
    · intro x _ _ y _ _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq hxy.1) (Nat.eq_of_mul_eq_mul_left hq hxy.2)
    · intro y hy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      have hd : 3 ^ w ∣ y.1 := by
        by_contra hc
        apply hne
        rw [pow3, if_neg hc, zero_mul]
      obtain ⟨i, hi⟩ := hd
      have hd2 : 3 ^ w ∣ y.2 := by
        have : 3 ^ w ∣ y.1 + y.2 := by rw [hy, hmr]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_right (hi ▸ dvd_mul_right _ _)).mp this
      obtain ⟨j, hj⟩ := hd2
      have hij : i + j = r := by
        apply Nat.eq_of_mul_eq_mul_left hq
        rw [mul_add, ← hi, ← hj, hy, hmr]
      refine ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr hij, ?_, Prod.ext hi.symm hj.symm⟩
      intro h0
      apply hne
      rw [pow3, if_pos (hi ▸ dvd_mul_right _ _), hi, hj, Nat.mul_div_cancel_left _ hq]
      simpa [hh, hq.ne'] using h0
    · intro x _ _
      rw [pow3, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hq]
      simp [hh, hq.ne']
  rw [e, red, ← e2]
  apply key2 r a (by omega)
  have : a = 3 * (2 * m * r) + 2 * r := by rw [ha]; ring
  omega

def P3 (n : ℕ) : Prop := ∃ k, 2 * n + 1 = 3 ^ k

open Classical in
noncomputable def W : F⟦X⟧ := mk (fun n => if P3 n then 1 else 0)

lemma P3_succ (n : ℕ) : P3 (n + 1) ↔ 3 ∣ n ∧ P3 (n / 3) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    rw [pow_succ] at hk
    refine ⟨by omega, k, by omega⟩
  · rintro ⟨h, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

lemma W_eq : W = 1 + X * W ^ 3 := by
  classical
  ext n
  rcases n with _ | n
  · have : P3 0 := ⟨0, rfl⟩
    simp [W, this]
  · rw [map_add, coeff_succ_X_mul, cube, coeff_expand]
    simp only [W, coeff_mk, coeff_one, Nat.succ_ne_zero, if_false, zero_add, P3_succ]
    by_cases h : 3 ∣ n
    · rw [if_pos h]; exact if_congr (by simp [h]) rfl rfl
    · rw [if_neg h]; exact if_neg (by simp [h])

noncomputable def U : F⟦X⟧ := W + 1
noncomputable def Z : F⟦X⟧ := U⁻¹

lemma U0 : constantCoeff U = -1 := by
  have h : constantCoeff W = 1 := by
    rw [W_eq]; simp
  simp [U, h]; decide

lemma ZU : Z * U = 1 := PowerSeries.inv_mul_cancel _ (by rw [U0]; decide)

lemma Zrel : X = Z ^ 2 + (1 + X) * Z ^ 3 := by
  have hU : X * U ^ 3 = U + 1 + X := by
    have h := W_eq
    have : U ^ 3 = W ^ 3 + 1 := by
      unfold U
      linear_combination (W ^ 2 + W) * three0
    rw [this]; unfold U
    linear_combination (-1 : F⟦X⟧) * h - three0
  have h3 : Z ^ 3 * U ^ 3 = 1 := by rw [← mul_pow, ZU, one_pow]
  linear_combination (-X : F⟦X⟧) * h3 + Z^3 * hU + Z^2 * ZU

noncomputable def A : F⟦X⟧ := U ^ 2
noncomputable def B : F⟦X⟧ := Z ^ 2

lemma BA : B * A = 1 := by
  unfold A B; rw [← mul_pow, ZU, one_pow]

lemma Brel : B = X - (1 + X) * Z ^ 3 := by
  unfold B; linear_combination (-1 : F⟦X⟧) * Zrel

lemma Zsec (k : ℕ) : coeff (3 * k) Z = coeff k Z := by
  have e : Z = X * W - X ^ 2 + (1 + X) ^ 2 * Z ^ 3 := by
    have h1 : X * U = Z + (1 + X) * Z ^ 2 := by
      linear_combination U * Zrel + (Z + (1+X) * Z^2) * ZU
    unfold U at h1
    have hB : Z ^ 2 = X - (1 + X) * Z ^ 3 := by linear_combination (-1 : F⟦X⟧) * Zrel
    linear_combination (-1 : F⟦X⟧) * h1 - (1 + X) * hB
  have e2 : Z = X * W + (X * Z ^ 3 * 2 + X^2 * (Z^3 - 1)) + Z ^ 3 := by
    linear_combination e
  conv_lhs => rw [e2]
  have z : Z ^ 3 = expand 3 (by norm_num) Z := cube Z
  have c1 : coeff (3*k) (X * W) = 0 := by
    rcases k with _ | k
    · simp
    · rw [show 3 * (k+1) = (3*k+2) + 1 by ring, coeff_succ_X_mul]
      have : ¬ P3 (3*k+2) := by
        rintro ⟨j, hj⟩
        rcases j with _ | j
        · simp at hj
        · rw [pow_succ] at hj; omega
      simp [W, this]
  have c2 : coeff (3*k) (X * Z ^ 3 * 2) = 0 := by
    rw [mul_two, map_add]
    have : coeff (3*k) (X * Z^3) = 0 := by
      rcases k with _ | k
      · simp
      · rw [show 3 * (k+1) = (3*k+2) + 1 by ring, coeff_succ_X_mul, z,
          coeff_expand_of_not_dvd _ _ _ (by omega)]
    rw [this, add_zero]
  have c3 : coeff (3*k) (X^2 * (Z^3 - 1)) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [map_sub, z, coeff_expand_of_not_dvd _ _ _ (by omega), coeff_one, if_neg (by omega),
        sub_zero]
    · rfl
  rw [map_add, map_add, map_add, c1, c2, c3, z, coeff_expand_mul]
  ring

lemma Zsecw (w k : ℕ) : coeff (3 ^ w * k) Z = coeff k Z := by
  induction w with
  | zero => simp
  | succ w ih => rw [pow_succ', mul_assoc, Zsec, ih]

lemma lagr (m : ℕ) (hm : 0 < m) :
    coeff m (Z ^ (6 * m ^ 2 + 4 * m) * (1 - Z)) = 0 := by
  obtain ⟨w, r, hr, hmr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by norm_num)
  set N := 6 * m * r + 4 * r with hN
  have hq : 0 < 3 ^ w := by positivity
  have hal : 6 * m ^ 2 + 4 * m = N * 3 ^ w := by rw [hN, hmr]; ring
  have red : coeff m (Z ^ (6 * m ^ 2 + 4 * m) * (1 - Z)) = coeff r (Z ^ N * (1 - Z)) := by
    rw [hal, pow_mul, coeff_mul, coeff_mul]
    symm
    have sec : ∀ j, coeff (3 ^ w * j) (1 - Z) = coeff j (1 - Z) := by
      intro j
      rw [map_sub, map_sub, Zsecw, coeff_one, coeff_one]
      simp [hq.ne']
    refine Finset.sum_bij_ne_zero (fun x _ _ => (3 ^ w * x.1, 3 ^ w * x.2)) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      dsimp only; rw [← mul_add, hx, hmr]
    · intro x _ _ y _ _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq hxy.1) (Nat.eq_of_mul_eq_mul_left hq hxy.2)
    · intro y hy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      have hd : 3 ^ w ∣ y.1 := by
        by_contra hc
        apply hne
        rw [pow3, if_neg hc, zero_mul]
      obtain ⟨i, hi⟩ := hd
      have hd2 : 3 ^ w ∣ y.2 := by
        have : 3 ^ w ∣ y.1 + y.2 := by rw [hy, hmr]; exact dvd_mul_right _ _
        exact (Nat.dvd_add_right (hi ▸ dvd_mul_right _ _)).mp this
      obtain ⟨j, hj⟩ := hd2
      have hij : i + j = r := by
        apply Nat.eq_of_mul_eq_mul_left hq
        rw [mul_add, ← hi, ← hj, hy, hmr]
      refine ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr hij, ?_, Prod.ext hi.symm hj.symm⟩
      intro h0
      apply hne
      rw [pow3, if_pos (hi ▸ dvd_mul_right _ _), hi, hj, Nat.mul_div_cancel_left _ hq, sec]
      exact h0
    · intro x _ _
      rw [pow3, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hq, sec]
  rw [red]
  have hr3 : r % 3 ≠ 0 := by omega
  have hN3 : N % 3 = r % 3 := by
    have : N = 3 * (2 * m * r + r) + r := by rw [hN]; ring
    omega
  rcases (show r % 3 = 1 ∨ r % 3 = 2 by omega) with h | h
  · obtain ⟨s, hs⟩ : ∃ s, N = s + 2 := ⟨N - 2, by omega⟩
    set G : F⟦X⟧ := Z ^ N * (Z - 1) ^ 2 with hG
    have dZ : Z * d⁄dX F Z = (Z - 1) ^ 3 := by
      have h0 := congrArg (d⁄dX F) Zrel
      simp only [map_add, Derivation.leibniz, derivative_pow, derivative_X,
        Derivation.map_one_eq_zero, smul_eq_mul] at h0
      push_cast at h0
      linear_combination h0 + (Z * d⁄dX F Z + (1+X) * Z^2 * d⁄dX F Z - Z^2 + Z + (-(Z*2) + Z^2*2)) * three0
    have cN : (N : F⟦X⟧) = 1 := by
      conv_lhs => rw [← Nat.div_add_mod N 3, hN3, h]
      push_cast; rw [three0]; ring
    have main : X * d⁄dX F G - G = Z ^ N * (1 - Z) := by
      have dG : d⁄dX F G = -(Z ^ s * (Z - 1) * (Z * d⁄dX F Z)) := by
        rw [hG, Derivation.leibniz, derivative_pow, derivative_pow, map_sub,
          Derivation.map_one_eq_zero, sub_zero, cN, hs, show s + 2 - 1 = s + 1 by omega]
        simp only [smul_eq_mul]
        push_cast
        linear_combination (Z ^ (s+1) * (Z-1) * d⁄dX F Z * Z - Z^(s+1) * (Z-1) * d⁄dX F Z * 0) * three0
      rw [dG, dZ, hG, hs]
      have rel : X * (Z - 1) ^ 3 = -(Z ^ 2 * (1 + Z)) := by
        linear_combination (-1 : F⟦X⟧) * Zrel + (-X * Z^2 + X * Z) * three0
      linear_combination (-(Z ^ s * (Z - 1))) * rel + (-(Z^2 * Z^s) + Z^3 * Z^s) * three0
    have c := congrArg (coeff r) main
    have hx : coeff r (X * d⁄dX F G) = coeff r G := by
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [coeff_succ_X_mul, coeff_derivative]
      have : ((t : F) + 1) = 1 := by
        have : (((t+1 : ℕ)) : F) = 1 := by
          rw [← ZMod.natCast_mod, h, Nat.cast_one]
        simpa using this
      rw [this, mul_one]
    rw [map_sub, hx, sub_self] at c
    exact c.symm
  · obtain ⟨q, hq'⟩ : ∃ q, N = 3 * q + 2 := ⟨N / 3, by omega⟩
    have : Z ^ N * (1 - Z) = (Z ^ q) ^ 3 * (X + (1 - X) * Z ^ 3) := by
      have : Z ^ 2 * (1 - Z) = X + (1 - X) * Z ^ 3 := by
        linear_combination (-1 : F⟦X⟧) * Zrel + (-Z^3) * three0
      rw [← this, hq']; ring
    rw [this, mul_add, map_add, cube (Z ^ q), cube Z]
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
    rw [coeff_succ_mul_X, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add,
      show expand 3 (by norm_num) (Z ^ q) * ((1 - X) * expand 3 (by norm_num) Z)
        = expand 3 (by norm_num) (Z ^ q * Z) - X * expand 3 (by norm_num) (Z ^ q * Z) by
        rw [map_mul]; ring,
      map_sub, coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
      coeff_expand_of_not_dvd _ _ _ (by omega), sub_zero]

lemma zero_of (G : F⟦X⟧) (k m : ℕ) (h : ¬ 3 ^ k ∣ m) : coeff m (G ^ 3 ^ k) = 0 := by
  rw [pow3, if_neg h]

lemma cond (n : ℕ) (hn : 2 ≤ n) : coeff n (B ^ (n ^ 2)) = coeff n (B ^ (n ^ 2 - 1)) := by
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · obtain ⟨w, r, hr, hnr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3 (by norm_num)
    have hw : 1 ≤ w := by
      rcases w with _ | w
      · simp at hnr; omega
      · omega
    have e : B ^ (n ^ 2 - 1) = B ^ (n ^ 2) * A := by
      conv_rhs => rw [show n ^ 2 = n ^ 2 - 1 + 1 by omega, pow_succ, mul_assoc, BA, mul_one]
    obtain ⟨t, ht⟩ : 3 ^ (w+1) ∣ n ^ 2 := by
      rw [hnr, mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    rw [e, coeff_mul]
    rw [Finset.sum_eq_single (n, 0)]
    · have : constantCoeff A = 1 := by
        unfold A; rw [map_pow, U0]; ring
      simp [this]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hd : 3 ^ (w+1) ∣ x.1
      · have h2 : x.2 ≠ 0 := by
          intro h0; apply hne; exact Prod.ext (by simp; omega) h0
        have h3x : 3 ∣ x.2 := by
          have h1 : 3 ∣ x.1 := dvd_trans (dvd_pow_self 3 (by omega)) hd
          omega
        have hA : coeff x.2 A = 0 := by
          have hnd : ¬ 3 ^ (w+1) ∣ x.2 := by
            intro hc
            have : 3 ^ (w+1) ∣ n := hx ▸ dvd_add hd hc
            rw [hnr, pow_succ] at this
            exact hr (Nat.dvd_of_mul_dvd_mul_left (by positivity) this)
          have : A = W ^ 2 + 2 * W + 1 := by unfold A U; ring
          have hW : ∀ j, j ≠ 0 → 3 ∣ j → coeff j W = 0 := by
            intro j hj h3j
            have : ¬ P3 j := by
              rintro ⟨k, hk⟩
              rcases k with _ | k
              · simp at hk; omega
              · rw [pow_succ] at hk; omega
            simp [W, this]
          have hW2 : coeff x.2 (W^2) = 0 := by
            rw [sq, coeff_mul]
            apply Finset.sum_eq_zero
            intro y hy
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
            by_contra hc
            have h1 : P3 y.1 := by
              by_contra h1; apply hc; simp [W, h1]
            have h2' : P3 y.2 := by
              by_contra h2'; apply hc; simp [W, h2']
            obtain ⟨i, hi⟩ := h1
            obtain ⟨j, hj⟩ := h2'
            have m3 : ∀ k, 3 ^ k % 3 = if k = 0 then 1 else 0 := by
              intro k; rcases k with _ | k <;> simp [pow_succ]
            have hi' := m3 i
            have hj' := m3 j
            split_ifs at hi' hj' with c1 c2 c2
            · subst c1 c2; simp at hi hj; omega
            all_goals omega
          rw [this, map_add, map_add, hW2, two_mul, map_add, hW _ h2 h3x, coeff_one, if_neg h2]
          simp
        rw [hA, mul_zero]
      · rw [ht, pow_mul', zero_of _ _ _ hd, zero_mul]
    · intro hc; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) hc
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    have hm : 0 < m := by omega
    have hs : (3 * m + 1) ^ 2 - 1 = 3 * (m * (3 * m + 2)) := by
      have : (3 * m + 1) ^ 2 = 3 * (m * (3 * m + 2)) + 1 := by ring
      omega
    rw [show (3 * m + 1) ^ 2 = (3 * m + 1) ^ 2 - 1 + 1 by omega, Nat.add_sub_cancel, pow_succ,
      ← sub_eq_zero, ← map_sub, ← mul_sub_one, hs, pow_mul', cube]
    set G := B ^ (m * (3 * m + 2)) with hG
    have e : B - 1 = X * (1 - Z ^ 3) - (1 + Z ^ 3) := by rw [Brel]; ring
    have z3 : Z ^ 3 = expand 3 (by norm_num) Z := cube Z
    rw [e, mul_sub, map_sub, mul_left_comm, coeff_succ_X_mul, z3]
    have c1 : expand 3 (by norm_num) G * (1 - expand 3 (by norm_num) Z)
        = expand 3 (by norm_num) (G * (1 - Z)) := by simp [map_mul, map_sub]
    have c2 : expand 3 (by norm_num) G * (1 + expand 3 (by norm_num) Z)
        = expand 3 (by norm_num) (G * (1 + Z)) := by simp [map_mul, map_add]
    rw [c1, c2, coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega), sub_zero, hG]
    unfold B
    rw [← pow_mul, show 2 * (m * (3 * m + 2)) = 6 * m ^ 2 + 4 * m by ring]
    exact lagr m hm
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    have hs : (3 * m + 2) ^ 2 - 1 = 3 * ((m+1) * (3 * m + 1)) := by
      have : (3 * m + 2) ^ 2 = 3 * ((m+1) * (3 * m + 1)) + 1 := by ring
      omega
    rw [show (3 * m + 2) ^ 2 = (3 * m + 2) ^ 2 - 1 + 1 by omega, Nat.add_sub_cancel, pow_succ,
      ← sub_eq_zero, ← map_sub, ← mul_sub_one, hs, pow_mul', cube]
    set G := B ^ ((m+1) * (3 * m + 1)) with hG
    have e : B - 1 = X * (1 - Z ^ 3) - (1 + Z ^ 3) := by rw [Brel]; ring
    have z3 : Z ^ 3 = expand 3 (by norm_num) Z := cube Z
    rw [e, mul_sub, map_sub, mul_left_comm, coeff_succ_X_mul, z3]
    have c1 : expand 3 (by norm_num) G * (1 - expand 3 (by norm_num) Z)
        = expand 3 (by norm_num) (G * (1 - Z)) := by simp [map_mul, map_sub]
    have c2 : expand 3 (by norm_num) G * (1 + expand 3 (by norm_num) Z)
        = expand 3 (by norm_num) (G * (1 + Z)) := by simp [map_mul, map_add]
    rw [c1, c2, coeff_expand_of_not_dvd _ _ _ (by omega),
      coeff_expand_of_not_dvd _ _ _ (by omega), sub_zero]

noncomputable def fz (B : List ℤ) : ℤ⟦X⟧ := mk (fun i => B.getD i 0)

lemma miller (f : ℤ⟦X⟧ˣ) (e : ℤ) (k : ℕ) :
    ((k+1 : ℕ) : ℤ) * coeff (k+1) ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * coeff 0 (f : ℤ⟦X⟧)
      = ∑ i ∈ Finset.Icc 1 (k + 1), (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ))
          * coeff i (f : ℤ⟦X⟧) * coeff (k+1-i) ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have D : ∀ e : ℤ, (f : ℤ⟦X⟧) * d⁄dX ℤ ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      = (e : ℤ⟦X⟧) * ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * d⁄dX ℤ (f : ℤ⟦X⟧) := by
    intro e
    induction e using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, Derivation.leibniz]
      simp only [smul_eq_mul]
      push_cast at ih ⊢
      linear_combination (f : ℤ⟦X⟧) * ih
    | pred i ih =>
      have h : ((f^(-(i:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
          = ((f^(-(i:ℤ)-1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) * (f : ℤ⟦X⟧) := by
        rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
      rw [h, Derivation.leibniz] at ih
      simp only [smul_eq_mul] at ih
      apply f.isUnit.mul_left_cancel
      push_cast at ih ⊢
      linear_combination ih
  set g : ℤ⟦X⟧ := ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hg
  set p : ℤ⟦X⟧ := (f : ℤ⟦X⟧) with hp
  have cX : ∀ (q : ℤ⟦X⟧) (j : ℕ), coeff j (X * d⁄dX ℤ q) = (j : ℤ) * coeff j q := by
    intro q j
    rcases j with _ | j
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have E : p * (X * d⁄dX ℤ g) = C e * ((X * d⁄dX ℤ p) * g) := by
    have : (C e : ℤ⟦X⟧) = (e : ℤ⟦X⟧) := map_intCast (C (R := ℤ)) e
    rw [this]; linear_combination (X : ℤ⟦X⟧) * D e
  have h := congrArg (coeff (k+1)) E
  rw [coeff_C_mul, coeff_mul, coeff_mul, Finset.mul_sum] at h
  have h2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k+1),
      (e * (x.1 : ℤ) - (x.2 : ℤ)) * coeff x.1 p * coeff x.2 g = 0 := by
    rw [← sub_eq_zero] at h
    rw [← neg_eq_zero, ← h, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [cX, cX]; ring
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h2
  have h3 : Finset.Icc 1 (k+1) = Finset.Ico 1 (k+2) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h3, Finset.sum_Ico_eq_sum_range, show k + 2 - 1 = k + 1 by omega]
  simp only [add_comm 1]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.sub_zero] at h2
  linear_combination (-1 : ℤ) * h2

lemma powCoeff (L : List ℤ) (f : ℤ⟦X⟧ˣ) (hf : (f : ℤ⟦X⟧) = fz L) (h0 : L.getD 0 0 = 1)
    (e : ℤ) (d : ℕ) : powCoeffZ L e d = coeff d ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  set g : ℤ⟦X⟧ := ((f^e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hg
  have hfc : ∀ i, coeff i (f : ℤ⟦X⟧) = L.getD i 0 := by
    intro i; rw [hf]; simp [fz]
  have g0 : coeff 0 g = 1 := by
    have h1 : Units.map (constantCoeff (R := ℤ)).toMonoidHom f = 1 := by
      ext
      show constantCoeff (f : ℤ⟦X⟧) = 1
      rw [← coeff_zero_eq_constantCoeff_apply, hfc, h0]
    have h2 : Units.map (constantCoeff (R := ℤ)).toMonoidHom (f^e) = 1 := by
      rw [map_zpow, h1, one_zpow]
    rw [coeff_zero_eq_constantCoeff_apply]
    exact congrArg Units.val h2
  have inv : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * L.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1] = (List.range (d+1)).map (fun j => coeff j g) := by
    intro d
    induction d with
    | zero => simp [g0]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      conv_rhs => rw [List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hs : (∑ i ∈ Finset.Icc 1 (d + 1),
          (e * (i : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * L.getD i 0
            * ((List.range (d+1)).map (fun j => coeff j g)).getD (d + 1 - i) 0)
          = ((d+1 : ℕ) : ℤ) * coeff (d+1) g := by
        have m := miller f e d
        rw [hfc 0, h0, mul_one] at m
        rw [m]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Icc] at hi
        have : d + 1 - i < d + 1 := by omega
        have e2 : ((List.range (d+1)).map (fun j => coeff j g)).getD (d+1-i) 0
            = coeff (d+1-i) g := by
          simp [List.getD_eq_getElem?_getD, this]
        rw [hfc, e2]
      rw [hs, Int.mul_ediv_cancel_left]
      omega
  unfold powCoeffZ
  rw [inv, List.getD_eq_getElem _ _ (by simp)]
  simp

lemma perturb (n : ℕ) (hn : 1 ≤ n) (u v : F⟦X⟧ˣ) (c : F)
    (hu : constantCoeff (u : F⟦X⟧) = 1) (hv : constantCoeff (v : F⟦X⟧) = 1)
    (h : X ^ (n+1) ∣ (u : F⟦X⟧) - (v : F⟦X⟧) - C c * X ^ n) (N : ℕ) :
    coeff n (((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) ^ N)
      = coeff n (((v⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) ^ N) - N * c := by
  set p : F⟦X⟧ := ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) with hp
  set q : F⟦X⟧ := ((v⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) with hq
  have pu : p * (u : F⟦X⟧) = 1 := u.inv_mul
  have qv : q * (v : F⟦X⟧) = 1 := v.inv_mul
  have p0 : constantCoeff p = 1 := by
    have := congrArg constantCoeff pu; simpa [hu] using this
  have q0 : constantCoeff q = 1 := by
    have := congrArg constantCoeff qv; simpa [hv] using this
  have xd : ∀ s : F⟦X⟧, constantCoeff s = 1 → X ^ (n+1) ∣ C c * X ^ n * (s - 1) := by
    intro s hs
    have : X ∣ s - 1 := X_dvd_iff.mpr (by simp [hs])
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_left _ _) this
  have h1 : X ^ (n+1) ∣ p - q + C c * X ^ n := by
    have : p - q + C c * X ^ n
        = -(p * q) * ((u : F⟦X⟧) - (v : F⟦X⟧) - C c * X ^ n) - C c * X ^ n * (p * q - 1) := by
      linear_combination (q : F⟦X⟧) * pu - p * qv
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (xd _ (by simp [p0, q0]))
  have h2 : ∀ N : ℕ, X ^ (n+1) ∣ p ^ N - q ^ N + C ((N : F) * c) * X ^ n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have : p ^ (N+1) - q ^ (N+1) + C (((N+1 : ℕ) : F) * c) * X ^ n
          = p * (p ^ N - q ^ N + C ((N : F) * c) * X ^ n) + (p - q + C c * X ^ n) * q ^ N
            - (N : F⟦X⟧) * (C c * X ^ n * (p - 1)) - C c * X ^ n * (q ^ N - 1) := by
        simp only [map_mul, map_natCast]; push_cast; ring
      rw [this]
      refine dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left h1 _))
        (dvd_mul_of_dvd_right (xd _ p0) _)) (xd _ (by simp [q0]))
  have h3 := X_pow_dvd_iff.mp (h2 N) n (by omega)
  rw [map_add, map_sub, coeff_C_mul, coeff_X_pow_self, mul_one] at h3
  linear_combination h3

lemma len (m : ℕ) : (step^[m] [1,1]).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp [step, ih]

lemma stable (m j k : ℕ) (hk : k < m + 2) :
    (step^[m+j] [1,1]).getD k 0 = (step^[m] [1,1]).getD k 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ← ih]
    have sg : ∀ L : List ℤ, k < L.length → (step L).getD k 0 = L.getD k 0 := by
      intro L h; unfold step; exact List.getD_append _ _ _ _ h
    rw [sg _ (by rw [len]; omega)]

lemma entry (m k : ℕ) (hk : k < m + 2) : (step^[m] [1,1]).getD k 0 = a k := by
  unfold a
  rcases le_total (k-1) m with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact stable (k-1) j k (by omega)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj]; exact (stable m j k hk).symm

lemma coeffA (n : ℕ) : coeff n A ≠ 0 ↔ ∃ i j : ℕ, 2 * (n + 1) = 3 ^ i + 3 ^ j := by
  classical
  have e : A = W ^ 2 + 2 * W + 1 := by unfold A U; ring
  have odd3 : ∀ k : ℕ, 3 ^ k = 2 * ((3^k - 1)/2) + 1 := by
    intro k
    obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
    omega
  have cW : ∀ j, coeff j W = if P3 j then 1 else 0 := by intro j; simp [W]
  have cA : coeff n A = coeff n (W^2) + 2 * (if P3 n then 1 else 0) + (if n = 0 then 1 else 0) := by
    rw [e, map_add, map_add, two_mul, map_add, cW, coeff_one, two_mul]
  constructor
  · intro h
    by_contra hc
    apply h
    have h1 : ¬ P3 n := by
      rintro ⟨k, hk⟩
      exact hc ⟨k, 0, by omega⟩
    have h2 : n ≠ 0 := by
      rintro rfl; exact hc ⟨0, 0, by norm_num⟩
    have h3 : coeff n (W^2) = 0 := by
      rw [sq, coeff_mul]
      apply Finset.sum_eq_zero
      intro y hy
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      rw [cW, cW]
      split_ifs with c1 c2
      · obtain ⟨i, hi⟩ := c1
        obtain ⟨j, hj⟩ := c2
        exact absurd ⟨i, j, by omega⟩ hc
      all_goals simp
    rw [cA, h3, if_neg h1, if_neg h2]; simp
  · rintro ⟨i, j, hij⟩
    wlog hle : i ≤ j generalizing i j with H
    · exact H j i (by omega) (by omega)
    set hi := (3^i - 1)/2 with ehi
    set hj := (3^j - 1)/2 with ehj
    have oi : 3 ^ i = 2 * hi + 1 := odd3 i
    have oj : 3 ^ j = 2 * hj + 1 := odd3 j
    have hn : hi + hj = n := by omega
    have pi : P3 hi := ⟨i, oi.symm⟩
    have pj : P3 hj := ⟨j, oj.symm⟩
    have uniq : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal n, coeff y.1 W * coeff y.2 W ≠ 0 →
        y = (hi, hj) ∨ y = (hj, hi) := by
      intro y hy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
      rw [cW, cW] at hne
      split_ifs at hne with c1 c2
      · obtain ⟨k, hk⟩ := c1
        obtain ⟨l, hl⟩ := c2
        have hs : 3 ^ k + 3 ^ l = 3 ^ i + 3 ^ j := by omega
        have main : ∀ k l : ℕ, k ≤ l → 3 ^ k + 3 ^ l = 3 ^ i + 3 ^ j → k = i ∧ l = j := by
          intro k l hkl hs
          have lt : ∀ a b c d : ℕ, a ≤ b → c ≤ d → b < d → 3 ^ a + 3 ^ b < 3 ^ c + 3 ^ d := by
            intro a b c d hab _ hbd
            have h1 : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hab
            have h2 : 3 ^ (b+1) ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hbd
            have h3 : 0 < 3 ^ c := by positivity
            rw [pow_succ] at h2; omega
          have hl : l = j := by
            rcases lt_trichotomy l j with c | c | c
            · have := lt k l i j hkl hle c; omega
            · exact c
            · have := lt i j k l hle hkl c; omega
          subst hl
          exact ⟨Nat.pow_right_injective (show 2 ≤ 3 by norm_num) (by simpa using Nat.add_right_cancel hs), rfl⟩
        rcases le_total k l with c | c
        · obtain ⟨rfl, rfl⟩ := main k l c hs
          left; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
        · obtain ⟨rfl, rfl⟩ := main l k c (by omega)
          right; exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      all_goals simp at hne
    have m1 : (hi, hj) ∈ Finset.HasAntidiagonal.antidiagonal n := Finset.HasAntidiagonal.mem_antidiagonal.mpr hn
    have m2 : (hj, hi) ∈ Finset.HasAntidiagonal.antidiagonal n := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hh : hj = hi := by rw [ehi, ehj, heq]
      have w2 : coeff n (W^2) = 1 := by
        rw [sq, coeff_mul, Finset.sum_eq_single (hi, hj)]
        · simp [cW, pi, pj]
        · intro y hy hne
          by_contra c
          rcases uniq y hy c with r | r
          · exact hne r
          · exact hne (by rw [r, hh])
        · exact fun c => absurd m1 c
      rcases Nat.eq_zero_or_pos i with i0 | ipos
      · have : n = 0 := by
          have : hi = 0 := by rw [ehi, i0]; rfl
          omega
        have p0 : P3 n := ⟨0, by omega⟩
        rw [cA, w2, if_pos p0, if_pos this]; decide
      · have h2 : n ≠ 0 := by
          have : 3 ^ 1 ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) ipos
          omega
        have h1 : ¬ P3 n := by
          rintro ⟨k, hk⟩
          have e1 : 3 ^ k + 1 = 3 ^ i * 2 := by rw [← heq] at hij; omega
          have d3 : 3 ∣ 3 ^ i := dvd_pow_self 3 (by omega)
          rcases k with _ | k
          · have : 3 ^ 1 ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) ipos
            omega
          · rw [pow_succ] at e1; omega
        rw [cA, w2, if_neg h1, if_neg h2]; decide
    · have lt' : hi < hj := by
        have : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
        omega
      have w2 : coeff n (W^2) = 2 := by
        rw [sq, coeff_mul, ← Finset.sum_subset (s₁ := {(hi, hj), (hj, hi)})]
        · rw [Finset.sum_pair (by simp [Prod.ext_iff]; omega)]
          simp [cW, pi, pj]; decide
        · intro y hy
          rw [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          exacts [m1, m2]
        · intro y hy hne
          by_contra c
          apply hne
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact uniq y hy c
      have h2 : n ≠ 0 := by omega
      rcases Nat.eq_zero_or_pos i with i0 | ipos
      · have p0 : P3 n := by
          have : hi = 0 := by rw [ehi, i0]; rfl
          exact ⟨j, by omega⟩
        rw [cA, w2, if_pos p0, if_neg h2]; decide
      · have h1 : ¬ P3 n := by
          rintro ⟨k, hk⟩
          have di : 3 ∣ 3 ^ i := dvd_pow_self 3 (by omega)
          have dj : 3 ∣ 3 ^ j := dvd_pow_self 3 (by omega)
          rcases k with _ | k
          · omega
          · rw [pow_succ] at hk; omega
        rw [cA, w2, if_neg h1, if_neg h2]; decide

lemma main (n : ℕ) : (a n : F) = coeff n A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have A0 : constantCoeff A = 1 := by unfold A; rw [map_pow, U0]; ring
    rcases n with _ | _ | m
    · rw [a_0, coeff_zero_eq_constantCoeff_apply, A0]; simp
    · have : coeff 1 A = 1 := by
        have P1 : P3 1 := ⟨1, by norm_num⟩
        have P0 : P3 0 := ⟨0, by norm_num⟩
        have e : A = W ^ 2 + 2 * W + 1 := by unfold A U; ring
        rw [e, map_add, map_add, two_mul, map_add, sq, coeff_mul,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
        simp [W, P0, P1]; decide
      rw [a_1, this]; simp
    · set n := m + 2 with hn
      set L := step^[m] [1,1] with hL
      have Ll : L.length = n := by rw [hL, len]
      set M : List ℤ := L ++ [0] with hM
      have M0 : M.getD 0 0 = 1 := by
        rw [hM, List.getD_append _ _ _ _ (by omega), hL, entry m 0 (by omega), a_0]
      have fu : IsUnit (fz M) := by
        rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
        simp only [fz, coeff_mk, M0, isUnit_one]
      obtain ⟨f, hf⟩ := fu
      have an : a n = powCoeffZ M (-((n:ℤ)^2)) n - powCoeffZ M (-((n:ℤ)^2 - 1)) n := by
        rw [← entry (m+1) n (by omega), Function.iterate_succ_apply', ← hL]
        unfold step
        rw [List.getD_append_right _ _ _ _ (by omega), Ll, Nat.sub_self]
        simp only [Ll, ← hM, List.getD_cons_zero]
      set φ := Int.castRingHom F with hφ
      set v : F⟦X⟧ˣ := Units.map (PowerSeries.map φ).toMonoidHom f with hv
      set u : F⟦X⟧ˣ := ⟨A, B, by rw [mul_comm]; exact BA, BA⟩ with hu
      have vc : ∀ k, coeff k (v : F⟦X⟧) = ((M.getD k 0 : ℤ) : F) := by
        intro k
        show coeff k (PowerSeries.map φ (f : ℤ⟦X⟧)) = _
        rw [coeff_map, hf]; simp [fz, hφ]
      have v0 : constantCoeff (v : F⟦X⟧) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, vc, M0]; simp
      have hd : X ^ (n+1) ∣ (u : F⟦X⟧) - (v : F⟦X⟧) - C (coeff n A) * X ^ n := by
        rw [X_pow_dvd_iff]
        intro k hk
        show coeff k (A - (v : F⟦X⟧) - C (coeff n A) * X ^ n) = 0
        rw [map_sub, map_sub, coeff_C_mul, coeff_X_pow, vc]
        by_cases hkn : k = n
        · subst hkn
          rw [hM, List.getD_append_right _ _ _ _ (by omega), Ll, Nat.sub_self]
          simp
        · have : k < n := by omega
          rw [hM, List.getD_append _ _ _ _ (by omega), hL, entry m k (by omega), ih k this,
            if_neg hkn]
          ring
      have cast : ∀ N : ℕ, ((powCoeffZ M (-(N:ℤ)) n : ℤ) : F)
          = coeff n (((v⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) ^ N) := by
        intro N
        rw [powCoeff M f hf M0]
        have : (v⁻¹) ^ N = Units.map (PowerSeries.map φ).toMonoidHom (f ^ (-(N:ℤ))) := by
          rw [map_zpow, ← hv, zpow_neg, zpow_natCast, inv_pow]
        rw [← Units.val_pow_eq_pow_val, this]
        show _ = coeff n (PowerSeries.map φ ((f ^ (-(N:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))
        rw [coeff_map]; rfl
      have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      have P := perturb n (by omega) u v (coeff n A) A0 v0 hd
      have P1 := P (n^2)
      have P2 := P (n^2-1)
      have uB : ((u⁻¹ : F⟦X⟧ˣ) : F⟦X⟧) = B := rfl
      rw [uB] at P1 P2
      have e1 : (-((n:ℤ)^2)) = -(((n^2 : ℕ)) : ℤ) := by push_cast; ring
      have e2 : (-((n:ℤ)^2 - 1)) = -(((n^2-1 : ℕ)) : ℤ) := by
        rw [Nat.cast_sub hsq]; push_cast; ring
      rw [an, e1, e2, Int.cast_sub, cast, cast]
      have c := cond n (by omega)
      rw [P1, P2, Nat.cast_sub hsq, Nat.cast_one] at c
      linear_combination c

end Sol

public theorem solution : type_of% @_root_.OeisA397356.a_not_dvd_three_iff := by
  intro n
  rw [← Sol.coeffA, ← Sol.main, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
