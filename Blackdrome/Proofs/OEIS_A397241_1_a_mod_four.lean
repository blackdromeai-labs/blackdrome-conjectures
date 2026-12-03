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
import Blackdrome.Statements.OEIS_A397241_1

open PowerSeries OeisA397241

namespace Sol

lemma a0 : a 0 = 1 := by decide +kernel

lemma coeff_pow_diff {R : Type*} [CommRing R] (A B : R⟦X⟧) (m e : ℕ) (hm : 0 < m)
    (hB : constantCoeff B = 1) (h : ∀ i < m, coeff i A = coeff i B) :
    coeff m (A ^ e) = coeff m (B ^ e) + e * (coeff m A - coeff m B) := by
  have hd : (X : R⟦X⟧) ^ m ∣ A - B := by
    rw [X_pow_dvd_iff]
    intro i hi
    simp [h i hi]
  obtain ⟨D, hD⟩ := hd
  have hA : A = B + X ^ m * D := by rw [← hD]; ring
  have h2 := sq_dvd_add_pow_sub_sub (X ^ m * D) B e
  rw [← hA] at h2
  have h3 : (X : R⟦X⟧) ^ (m + 1) ∣ A ^ e - B ^ (e - 1) * (X ^ m * D) * (e : R⟦X⟧) - B ^ e := by
    refine dvd_trans ?_ h2
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h4 := (X_pow_dvd_iff.mp h3) m (by omega)
  have h5 : B ^ (e - 1) * (X ^ m * D) * (e : R⟦X⟧)
      = X ^ m * (C (e : R) * (B ^ (e - 1) * D)) := by
    rw [map_natCast]; ring
  have h6 : coeff m (A - B) = constantCoeff D := by
    rw [hD]
    have := coeff_X_pow_mul D m 0
    simpa using this
  have h7 : coeff m (X ^ m * (C (e : R) * (B ^ (e - 1) * D))) = (e : R) * constantCoeff D := by
    have := coeff_X_pow_mul (C (e : R) * (B ^ (e - 1) * D)) m 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply]
    simp [hB]
  rw [h5, map_sub, map_sub, h7, ← h6, map_sub] at h4
  linear_combination h4

lemma miller (P : ℤ⟦X⟧) (hP : constantCoeff P = 1) (e n : ℕ) :
    (n : ℤ) * coeff n (P ^ e) = ∑ i ∈ Finset.Icc 1 n,
      (((e * i : ℕ) : ℤ) - ((n - i : ℕ) : ℤ)) * coeff i P * coeff (n - i) (P ^ e) := by
  have th : ∀ (f : ℤ⟦X⟧) (k : ℕ), coeff k (X * d⁄dX ℤ f) = k * coeff k f := by
    intro f k
    cases k with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have key : P * (X * d⁄dX ℤ (P ^ e)) = C (e : ℤ) * ((X * d⁄dX ℤ P) * P ^ e) := by
    rw [derivative_pow, map_natCast]
    cases e with
    | zero => simp
    | succ e => rw [Nat.add_sub_cancel, pow_succ]; ring
  have h := congrArg (coeff n) key
  rw [coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at h
  simp only [th] at h
  have h0 : ∑ i ∈ Finset.range (n + 1),
      (((e * i : ℕ) : ℤ) - ((n - i : ℕ) : ℤ)) * coeff i P * coeff (n - i) (P ^ e) = 0 := by
    rw [← sub_eq_zero.mpr h.symm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h0
  have hI : Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n := by
    ext; simp
  rw [hI] at h0
  simp [hP, -map_pow] at h0
  push_cast
  linear_combination -h0

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d ((mk fun i => B.getD i 0) ^ e) := by
  set P : ℤ⟦X⟧ := mk fun i => B.getD i 0 with hPd
  have hP : constantCoeff P = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hPd, coeff_mk, hB]
  have main : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]
      = (List.range (d + 1)).map (fun j => coeff j (P ^ e)) := by
    intro d
    induction d with
    | zero => simp [hP]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      conv_rhs => rw [List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hs : (∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (d + 1)).map (fun j => coeff j (P ^ e))).getD (d + 1 - i) 0)
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (P ^ e) := by
        rw [miller P hP e (d + 1)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        congr 1
        · rw [hPd, coeff_mk]
        · simp [List.getD_eq_getElem?_getD, hlt]
      rw [hs, Int.mul_ediv_cancel_left]
      positivity
  unfold powCoeff
  rw [main d]
  simp [List.getD_eq_getElem?_getD]

def L (k : ℕ) : List ℤ := (step^[k]) [1, 1]

lemma L_succ (k : ℕ) : L (k + 1) = step (L k) := by
  unfold L; rw [Function.iterate_succ_apply']

lemma L_length (k : ℕ) : (L k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L_succ]; simp [step, ih]

lemma L_stable (k i : ℕ) (hi : i < k + 2) : (L k).getD i 0 = a i := by
  induction k with
  | zero =>
    interval_cases i <;> decide +kernel
  | succ k ih =>
    by_cases h : i < k + 2
    · rw [L_succ]
      unfold step
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [L_length]; exact h),
        ← List.getD_eq_getElem?_getD]
      exact ih h
    · have : i = k + 2 := by omega
      subst this
      show _ = (L (k + 2 - 1)).getD (k + 2) 0
      rfl

lemma a_rec (m : ℕ) (hm : 2 ≤ m) :
    a m = ((m : ℤ) - 1) * coeff m ((mk fun i => if i < m then a i else 0) ^ (m + 1))
      - (m : ℤ) * coeff m ((mk fun i => if i < m then a i else 0) ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 : a (k + 2) = (L (k + 1)).getD (k + 2) 0 := (L_stable (k+1) (k+2) (by omega)).symm
  have hA : ∀ i, (L k ++ [0]).getD i 0 = if i < k + 2 then a i else 0 := by
    intro i
    split_ifs with h
    · rw [← L_stable k i h]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [L_length]; exact h)]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [L_length]; omega), L_length]
      rcases Nat.eq_zero_or_pos (i - (k+2)) with h0 | h0
      · simp [h0]
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have h0 : (L k ++ [0]).getD 0 0 = 1 := by
    rw [hA, if_pos (by omega)]; exact a0
  rw [h1, L_succ]
  unfold step
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [L_length]), L_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [powCoeff_eq _ h0, powCoeff_eq _ h0]
  simp only [hA]

noncomputable def B : (ZMod 4)⟦X⟧ := (1 + C 2 * X ^ 3) * mk 1

lemma coeff_B (n : ℕ) : coeff n B = if n < 3 then 1 else 3 := by
  unfold B
  rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · omega
  · simp only [coeff_mk, Pi.one_apply]; decide
  · simp
  · omega

lemma coeff_B_pow (m e : ℕ) (hm : 3 ≤ m) :
    coeff m (B ^ (e + 1)) = (Nat.choose (e + m) e : ZMod 4)
      + 2 * ((e + 1 : ℕ) : ZMod 4) * (Nat.choose (e + (m - 3)) e : ZMod 4) := by
  have h4 : (C (2 : ZMod 4)) ^ 2 = 0 := by
    rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero]
  have hp : ∀ k : ℕ, (1 + C (2 : ZMod 4) * X ^ 3) ^ k = 1 + C (k : ZMod 4) * (C 2 * X ^ 3) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ, map_add, map_one]
      linear_combination (C (k : ZMod 4) * X ^ 6) * h4
  unfold B
  rw [mul_pow, hp, mk_one_pow_eq_mk_choose_add, add_mul, one_mul, map_add, coeff_mk]
  congr 1
  rw [mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', if_pos hm, coeff_mk]
  ring

abbrev v (n : ℕ) : ℕ := padicValNat 2 n
abbrev s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s_even (n : ℕ) : s (2 * n) = s n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · unfold s; rw [Nat.digits_base_mul (by norm_num) h]; simp

lemma s_odd (n : ℕ) : s (2 * n + 1) = s n + 1 := by
  unfold s
  rw [add_comm (2*n), Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (by omega)]
  simp [add_comm]

lemma v_cb (n : ℕ) : v (Nat.centralBinom n) = s n := by
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n) (by omega)
  have e : 2 * n - n = n := by omega
  rw [e] at h
  have := s_even n
  unfold s at this ⊢
  unfold v
  rw [Nat.centralBinom_eq_two_mul_choose]
  omega

lemma s_pos (n : ℕ) (hn : 0 < n) : 0 < s n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [s_even]; exact ih k (by omega) (by omega)
    · rw [s_odd]; omega

lemma v_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : v (a * b) = v a + v b :=
  padicValNat.mul ha hb

lemma v_two : v 2 = 1 := padicValNat_self

lemma v_odd (a : ℕ) (h : a % 2 = 1) : v a = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma s_succ (k : ℕ) : v (k + 1) + s (k + 1) = 1 + s k := by
  have h := congrArg v (Nat.succ_mul_centralBinom_succ k)
  have c1 := Nat.centralBinom_ne_zero k
  have c2 := Nat.centralBinom_ne_zero (k+1)
  rw [v_mul _ _ (by omega) c2, v_mul _ _ (by positivity) c1,
    v_mul _ _ (by omega) (by omega), v_two, v_odd (2*k+1) (by omega), v_cb, v_cb] at h
  omega

lemma dvd_of_v (n k : ℕ) (hn : n ≠ 0) (h : k ≤ v n) : 2 ^ k ∣ n :=
  (padicValNat_dvd_iff_le hn).mpr h

lemma odd_of_v (n : ℕ) (h : v n = 0) (hn : n ≠ 0) : n % 2 = 1 := by
  by_contra hc
  have : 2 ^ 1 ∣ n := by omega
  have := (padicValNat_dvd_iff_le (p := 2) hn).mp this
  unfold v at h
  omega

lemma v_W (m : ℕ) (hm : 0 < m) :
    Nat.choose (2 * m - 1) m ≠ 0 ∧ v (Nat.choose (2 * m - 1) m) + 1 = s m ∧
    Nat.centralBinom m = 2 * Nat.choose (2 * m - 1) m := by
  have h0 : Nat.choose (2 * m - 1) m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h : Nat.centralBinom m = 2 * Nat.choose (2 * m - 1) m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k+1) = (2*k+1) + 1 by ring,
      Nat.choose_succ_succ', show 2 * k + 1 + 1 - 1 = 2*k+1 by omega,
      Nat.choose_symm_half]
    ring
  refine ⟨h0, ?_, h⟩
  have := congrArg v h
  rw [v_cb, v_mul _ _ (by omega) h0, v_two] at this
  omega

lemma odd_case (j : ℕ) (hj : 1 ≤ j) :
    4 ∣ Nat.choose (2 * (2*j+1) - 1) (2*j+1) + 2 * Nat.choose (4 * j - 2) (2 * j - 2) := by
  obtain ⟨hW0, hWv, _⟩ := v_W (2*j+1) (by omega)
  rw [s_odd] at hWv
  set W := Nat.choose (2 * (2*j+1) - 1) (2*j+1)
  set T := Nat.choose (4 * j - 2) (2 * j - 2) with hT
  have hT0 : T ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have id1 : Nat.centralBinom (2*j-1) * (2*j-1) = T * (2 * j) := by
    have h := Nat.choose_succ_right_eq (4*j-2) (2*j-2)
    rw [show 2*j-2+1 = 2*j-1 by omega, show 4*j-2 - (2*j-2) = 2*j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, show 2*(2*j-1) = 4*j-2 by omega]
    exact h
  have id2 := Nat.succ_mul_centralBinom_succ (2*j-1)
  rw [show 2*j-1+1 = 2*j by omega] at id2
  have c1 := Nat.centralBinom_ne_zero (2*j-1)
  have c2 := Nat.centralBinom_ne_zero (2*j)
  have e1 := congrArg v id1
  have e2 := congrArg v id2
  rw [v_mul _ _ c1 (by omega), v_mul _ _ hT0 (by omega), v_odd (2*j-1) (by omega),
    v_mul 2 j (by omega) (by omega), v_two] at e1
  rw [v_mul _ _ (by omega) c2, v_mul _ _ (by omega) c1,
    v_mul 2 j (by omega) (by omega), v_mul 2 (2*(2*j-1)+1) (by omega) (by omega), v_two,
    v_odd (2*(2*j-1)+1) (by omega), v_cb (2*j), s_even] at e2
  have hTv : v T + 1 = s j := by omega
  have hsj := s_pos j (by omega)
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hsj) with h | h
  · have hTo := odd_of_v T (by omega) hT0
    have hW2 : 2 ^ 1 ∣ W := dvd_of_v W 1 hW0 (by omega)
    obtain ⟨w, hw⟩ := hW2
    have : v W = 1 := by omega
    have hwo : w % 2 = 1 := by
      have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hW0 hw
      apply odd_of_v w _ hw0
      rw [hw, pow_one, v_mul _ _ (by omega) hw0, v_two] at this
      omega
    omega
  · have hW4 : 2 ^ 2 ∣ W := dvd_of_v W 2 hW0 (by omega)
    have hT2 : 2 ^ 1 ∣ T := dvd_of_v T 1 hT0 (by omega)
    omega

lemma even_case (k : ℕ) (hk : 1 ≤ k) :
    4 ∣ (2*k) * Nat.choose (2 * (2*k+2) - 1) (2*k+2) + 2 * Nat.choose (4 * k + 1) (2 * k - 1) := by
  obtain ⟨hW0, hWv, _⟩ := v_W (2*k+2) (by omega)
  rw [show 2*k+2 = 2*(k+1) by ring, s_even] at hWv
  rw [show 2*k+2 = 2*(k+1) by ring] at hW0 ⊢
  set W := Nat.choose (2 * (2*(k+1)) - 1) (2*(k+1))
  set T := Nat.choose (4 * k + 1) (2 * k - 1) with hT
  have hT0 : T ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have id1 : T * (2*k+2) = k * Nat.centralBinom (2*k+1) := by
    have h := Nat.choose_succ_right_eq (4*k+1) (2*k-1)
    rw [show 2*k-1+1 = 2*k by omega, show 4*k+1 - (2*k-1) = 2*k+2 by omega] at h
    have h2 := (v_W (2*k+1) (by omega)).2.2
    rw [show 2*(2*k+1) - 1 = 4*k+1 by omega, Nat.choose_symm_of_eq_add
      (show 4*k+1 = (2*k+1) + 2*k by omega)] at h2
    rw [hT, ← h, h2]; ring
  have c1 := Nat.centralBinom_ne_zero (2*k+1)
  have e1 := congrArg v id1
  rw [show 2*k+2 = 2*(k+1) by ring, v_mul _ _ hT0 (by omega),
    v_mul 2 (k+1) (by omega) (by omega), v_two, v_mul _ _ (by omega) c1, v_cb, s_odd] at e1
  have e2 := s_succ k
  have hTv : v T + 1 = v k + s (k+1) := by omega
  have hs := s_pos (k+1) (by omega)
  rcases Nat.even_or_odd' k with ⟨t, ht | ht⟩
  · have : 2 ^ 1 ∣ k := by omega
    have hvk : 1 ≤ v k := (padicValNat_dvd_iff_le (p := 2) (by omega)).mp this
    have hT2 : 2 ^ 1 ∣ T := dvd_of_v T 1 hT0 (by omega)
    have : 4 ∣ 2 * k := by omega
    have h1 : 4 ∣ 2 * k * W := dvd_mul_of_dvd_left this _
    omega
  · have hvk : v k = 0 := v_odd k (by omega)
    have hpar : W % 2 = T % 2 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hs) with h | h
      · rw [odd_of_v W (by omega) hW0, odd_of_v T (by omega) hT0]
      · have hW2 : 2 ^ 1 ∣ W := dvd_of_v W 1 hW0 (by omega)
        have hT2 : 2 ^ 1 ∣ T := dvd_of_v T 1 hT0 (by omega)
        omega
    have : 2 * k * W = 4 * (t * W) + 2 * W := by rw [ht]; ring
    omega

lemma cast4 (n : ℕ) (h : 4 ∣ n) : (n : ZMod 4) = 0 :=
  (ZMod.natCast_eq_zero_iff n 4).mpr h

lemma key (m : ℕ) (hm : 3 ≤ m) :
    ((m : ZMod 4) - 1) * coeff m (B ^ (m + 1)) = (m : ZMod 4) * coeff m (B ^ m) := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [coeff_B_pow _ (n+1) hm, coeff_B_pow _ n hm]
  have hc : Nat.choose (n + 1 + (n + 1)) (n + 1) = 2 * Nat.choose (2 * (n+1) - 1) (n+1) := by
    rw [← (v_W (n+1) (by omega)).2.2, Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hc2 : Nat.choose (n + (n + 1)) n = Nat.choose (2 * (n+1) - 1) (n+1) := by
    rw [show 2*(n+1)-1 = n + (n+1) by omega, Nat.choose_symm_add]
  rw [hc, hc2]
  rcases Nat.even_or_odd' (n+1) with ⟨j, hj | hj⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have hn : n = 2*k+1 := by omega
    subst hn
    have hc3 : Nat.choose (2*k+1+1 + (2*k+1+1-3)) (2*k+1+1) = Nat.choose (4*k+1) (2*k-1) := by
      rw [show 2*k+1+1 + (2*k+1+1-3) = 4*k+1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [hc3]
    have h := cast4 _ (even_case k hk)
    rw [show 2*k+2 = 2*k+1+1 by ring] at h
    generalize Nat.choose (2 * (2*k+1+1) - 1) (2*k+1+1) = W at h ⊢
    generalize Nat.choose (4*k+1) (2*k-1) = T at h ⊢
    generalize Nat.choose (2*k+1 + (2*k+1+1-3)) (2*k+1) = U
    push_cast at h ⊢
    linear_combination h + ((2 * (k : ZMod 4)^2 + 4 * k + 1) * T - 2 * ((k : ZMod 4) + 1)^2 * U) * h4
  · have hj1 : 1 ≤ j := by omega
    have hn : n = 2*j := by omega
    subst hn
    have hc3 : Nat.choose (2*j + (2*j+1-3)) (2*j) = Nat.choose (4*j-2) (2*j-2) := by
      rw [show 2*j + (2*j+1-3) = 4*j-2 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [hc3]
    have h := cast4 _ (odd_case j hj1)
    generalize Nat.choose (2 * (2*j+1) - 1) (2*j+1) = W at h ⊢
    generalize Nat.choose (4*j-2) (2*j-2) = T at h ⊢
    generalize Nat.choose (2*j+1 + (2*j+1-3)) (2*j+1) = U
    push_cast at h ⊢
    linear_combination (2 * (j : ZMod 4) - 1) * h + (2 * (j : ZMod 4) * (j + 1) * U - (2 * (j : ZMod 4)^2 + 3 * j) * T) * h4

lemma main (m : ℕ) : (a m : ZMod 4) = coeff m B := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    by_cases hm : m < 3
    · rw [coeff_B, if_pos hm]
      interval_cases m
      · rw [a0]; simp
      · rw [show a 1 = 1 by decide +kernel]; simp
      · rw [show a 2 = 1 by decide +kernel]; simp
    · have hm3 : 3 ≤ m := by omega
      set T : ℤ⟦X⟧ := mk fun i => if i < m then a i else 0 with hT
      set f := Int.castRingHom (ZMod 4)
      set T' := PowerSeries.map f T with hT'
      have hag : ∀ i < m, coeff i T' = coeff i B := by
        intro i hi
        rw [hT', coeff_map, hT, coeff_mk, if_pos hi, ← ih i hi]; rfl
      have hTm : coeff m T' = 0 := by
        rw [hT', coeff_map, hT, coeff_mk, if_neg (lt_irrefl m), map_zero]
      have hBc : constantCoeff B = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_B]; rfl
      have h1 := coeff_pow_diff T' B m (m+1) (by omega) hBc hag
      have h2 := coeff_pow_diff T' B m m (by omega) hBc hag
      have hr := congrArg f (a_rec m (by omega))
      rw [← hT, map_sub, map_mul, map_mul, map_sub, map_one, map_natCast,
        ← coeff_map, ← coeff_map, map_pow (PowerSeries.map f), map_pow (PowerSeries.map f), ← hT', h1, h2, hTm] at hr
      have hk := key m hm3
      change f (a m) = _
      rw [hr]
      push_cast
      linear_combination hk

end Sol

theorem solution : type_of% @_root_.OeisA397241.a_mod_four := by
  intro n hn
  have h := Sol.main n
  rw [Sol.coeff_B, if_neg (by omega)] at h
  have h' : ((a n : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by simpa using h
  rw [ZMod.intCast_eq_intCast_iff'] at h'
  simpa using h'
