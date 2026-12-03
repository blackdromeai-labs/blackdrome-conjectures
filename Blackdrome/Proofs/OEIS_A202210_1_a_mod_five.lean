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
import Blackdrome.Statements.OEIS_A202210_1

open PowerSeries

namespace BdrA202210

open OeisA202210

lemma tc_nine (k : ℕ) (hk : 1 ≤ k) : (9 : ℤ) ∣ tc k := by
  unfold tc
  simp only
  split_ifs with h
  · set m := (Nat.sqrt (8 * k + 1) - 1) / 2
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · simp at h; omega
      · norm_num
    · have h9 := pow_dvd_pow (3:ℤ) hm
      norm_num at h9
      exact Dvd.dvd.mul_right h9 _
  · simp

lemma tc_five (k : ℕ) (hk : k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) : (5 : ℤ) ∣ tc k := by
  unfold tc
  simp only
  split_ifs with h
  · set m := (Nat.sqrt (8 * k + 1) - 1) / 2
    have he : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    have h2 : m * (m + 1) = 2 * k := by
      rw [← h]; exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp he)).symm
    have h3 : (2 * k) % 5 = (m % 5) * ((m % 5 + 1 % 5) % 5) % 5 := by
      rw [← h2, Nat.mul_mod m (m + 1) 5, Nat.add_mod m 1 5]
    have hr : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have h5 : 5 ∣ 2 * m + 1 := by
      interval_cases hm : m % 5 <;> norm_num at h3 <;> omega
    apply Dvd.dvd.mul_left
    have : (5 : ℤ) ∣ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h5
    simpa using this
  · simp

noncomputable def U : ℤ⟦X⟧ := mk fun k => if k = 0 then 0 else tc k / 9

noncomputable def T : ℤ⟦X⟧ := mk tc

lemma tc_zero : tc 0 = 1 := by decide +kernel

lemma T_eq : T = 1 + 9 * U := by
  have h9 : (9 : ℤ⟦X⟧) = C (9 : ℤ) := by simp
  ext n
  rw [h9, map_add, coeff_C_mul]
  simp only [T, U, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tc_zero]
  · have := tc_nine n hn
    simp [Nat.pos_iff_ne_zero.mp hn, Int.mul_ediv_cancel' this]

noncomputable def F (P : ℤ⟦X⟧) : ℤ⟦X⟧ := U - 3 * P ^ 2 - 3 * P ^ 3

lemma X_dvd_U : (X : ℤ⟦X⟧) ∣ U := by
  rw [X_dvd_iff]; simp [U]

lemma X_dvd_F {P : ℤ⟦X⟧} (h : X ∣ P) : X ∣ F P := by
  unfold F
  refine dvd_sub (dvd_sub X_dvd_U ?_) ?_
  · exact Dvd.dvd.mul_left (dvd_pow h (by norm_num)) _
  · exact Dvd.dvd.mul_left (dvd_pow h (by norm_num)) _

lemma F_sub {N : ℕ} {P Q : ℤ⟦X⟧} (h : X ^ N ∣ P - Q) (hP : X ∣ P) (hQ : X ∣ Q) :
    X ^ (N + 1) ∣ F P - F Q := by
  have e : F P - F Q = (P - Q) * (-3 * (P + Q) - 3 * (P ^ 2 + P * Q + Q ^ 2)) := by
    unfold F; ring
  rw [e, pow_succ]
  refine mul_dvd_mul h ?_
  refine dvd_sub (Dvd.dvd.mul_left (dvd_add hP hQ) _) (Dvd.dvd.mul_left ?_ _)
  exact dvd_add (dvd_add (dvd_pow hP (by norm_num)) (Dvd.dvd.mul_right hP _))
    (dvd_pow hQ (by norm_num))

noncomputable def it (m : ℕ) : ℤ⟦X⟧ := F^[m] 0

lemma it_succ (m : ℕ) : it (m + 1) = F (it m) := Function.iterate_succ_apply' F m 0

lemma X_dvd_it (m : ℕ) : X ∣ it m := by
  induction m with
  | zero => simp [it]
  | succ m ih => rw [it_succ]; exact X_dvd_F ih

lemma it_diff (m : ℕ) : X ^ (m + 1) ∣ it (m + 1) - it m := by
  induction m with
  | zero => simp [it, F, X_dvd_U]
  | succ m ih =>
    have := F_sub ih (X_dvd_it (m + 1)) (X_dvd_it m)
    rwa [← it_succ, ← it_succ] at this

lemma it_stable (n j : ℕ) (h : n < j) : coeff n (it j) = coeff n (it (n + 1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge n j with h' | h'
    · have := (X_pow_dvd_iff.mp (it_diff j)) n (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [this, ih h']
    · have : n = j := by omega
      subst this; rfl

noncomputable def B : ℤ⟦X⟧ := mk fun n => coeff n (it (n + 1))

lemma B_it (N : ℕ) : X ^ N ∣ B - it N := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, B, coeff_mk, it_stable m N hm]

lemma X_dvd_B : (X : ℤ⟦X⟧) ∣ B := by
  have := dvd_add (B_it 1) (show X ^ 1 ∣ it 1 by rw [pow_one]; exact X_dvd_it 1)
  rwa [sub_add_cancel, pow_one] at this

lemma B_fix : B = F B := by
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  have h1 := B_it (n + 1)
  have h2 : X ^ (n + 1) ∣ F B - it (n + 1) := by
    rw [it_succ]; exact F_sub (B_it n) X_dvd_B (X_dvd_it n)
  have : X ^ (n + 1) ∣ B - F B := by
    have := dvd_sub h1 h2; rwa [sub_sub_sub_cancel_right] at this
  exact X_pow_dvd_iff.mp this n (by omega)

noncomputable def A : ℤ⟦X⟧ := 1 + 3 * B

lemma A_cube : A ^ 3 = T := by
  have hB := B_fix
  unfold F at hB
  rw [T_eq, A]
  linear_combination 9 * hB

noncomputable def θ (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * derivative ℤ f

lemma coeff_θ (f : ℤ⟦X⟧) (n : ℕ) : coeff n (θ f) = n * coeff n f := by
  unfold θ
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma θ_id : θ T * A = 3 * (T * θ A) := by
  have h : derivative ℤ T = 3 * A ^ 2 * derivative ℤ A := by
    rw [← A_cube, Derivation.leibniz_pow]; simp; ring
  unfold θ
  rw [h, ← A_cube]; ring

noncomputable def a' (n : ℕ) : ℤ := coeff n A

lemma rec_id (n : ℕ) :
    ((3 * n : ℕ) : ℤ) * a' n =
      ∑ k ∈ Finset.Icc (1 : ℕ) n, (1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ))) * tc k * a' (n - k) := by
  have h := congrArg (coeff n) θ_id
  have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := by simp
  rw [h3, coeff_C_mul, coeff_mul, coeff_mul] at h
  simp only [coeff_θ] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i T * (j * coeff j A))] at h
  simp only [T, coeff_mk] at h
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.sum_Ico_eq_sum_range]
  simp only [tc_zero, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at h
  rw [Nat.add_sub_cancel]
  have e : ∀ k ∈ Finset.range n,
      (1 * ((1 + k : ℕ) : ℤ) - 3 * ((n : ℤ) - ((1 + k : ℕ) : ℤ))) * tc (1 + k) * a' (n - (1 + k)) =
        ((k + 1 : ℕ) : ℤ) * tc (k + 1) * a' (n - (k + 1)) -
          3 * (tc (k + 1) * (((n - (k + 1) : ℕ) : ℤ) * a' (n - (k + 1)))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.add_comm 1 k, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [a'] at h ⊢
  push_cast at h ⊢
  linarith

lemma a'_zero : a' 0 = 1 := by
  have := X_dvd_iff.mp X_dvd_B
  simp [a', A, this]

lemma coeffs_eq (N : ℕ) : coeffs N = (List.range (N + 1)).map a' := by
  induction N with
  | zero => simp [coeffs, a'_zero]
  | succ N ih =>
    have e : coeffs (N + 1) = coeffs N ++ [(∑ k ∈ Finset.Icc (1 : ℕ) (N + 1),
        (1 * (k : ℤ) - 3 * (((N + 1 : ℕ) : ℤ) - (k : ℤ))) * tc k * (coeffs N).getD (N + 1 - k) 0)
          / ((3 * (N + 1) : ℕ) : ℤ)] := by
      simp only [coeffs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e, ih]
    have hs : (∑ k ∈ Finset.Icc (1 : ℕ) (N + 1),
        (1 * (k : ℤ) - 3 * (((N + 1 : ℕ) : ℤ) - (k : ℤ))) * tc k *
          ((List.range (N + 1)).map a').getD (N + 1 - k) 0) =
        ∑ k ∈ Finset.Icc (1 : ℕ) (N + 1),
        (1 * (k : ℤ) - 3 * (((N + 1 : ℕ) : ℤ) - (k : ℤ))) * tc k * a' (N + 1 - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    rw [hs, ← rec_id, Int.mul_ediv_cancel_left _ (by omega)]
    rw [show List.range (N + 1 + 1) = List.range (N + 1) ++ [N + 1] from List.range_succ,
      List.map_append]
    rfl

lemma a_eq (n : ℕ) : a n = a' n := by
  rw [a, coeffs_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma main (n : ℕ) : (n % 5 = 3 ∨ n % 5 = 4) → (5 : ℤ) ∣ a' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hsum : (5 : ℤ) ∣ ∑ k ∈ Finset.Icc (1 : ℕ) n,
      (1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ))) * tc k * a' (n - k) := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hr : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    by_cases h0 : k % 5 = 0
    · exact Dvd.dvd.mul_left (ih (n - k) (by omega) (by omega)) _
    by_cases h1 : k % 5 = 1
    · rcases hn with hn | hn
      · have : (5 : ℤ) ∣ 1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ)) := by omega
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this _) _
      · exact Dvd.dvd.mul_left (ih (n - k) (by omega) (by omega)) _
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (tc_five k (by omega)) _) _
  rw [← rec_id] at hsum
  rcases (Nat.prime_iff_prime_int.mp Nat.prime_five).dvd_or_dvd hsum with h | h
  · have := Int.natCast_dvd_natCast.mp h
    omega
  · exact h

end BdrA202210

theorem solution : type_of% @_root_.OeisA202210.a_mod_five := by
  intro n
  rw [BdrA202210.a_eq]
  exact (Int.modEq_zero_iff_dvd).mpr (BdrA202210.main _ (by omega))
