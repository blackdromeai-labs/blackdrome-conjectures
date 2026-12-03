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
import Blackdrome.Statements.OEIS_A284506_1

namespace BdrSol
open OeisA284506

lemma len_flat (l : List ℕ) :
    (l.flatMap sigma).length = l.length + 3 * l.countP (fun c => c ≠ 0) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, List.length_cons]
    by_cases hc : c = 0 <;> simp [sigma, hc] <;> ring

lemma cnt_flat (l : List ℕ) :
    (l.flatMap sigma).countP (fun c => c ≠ 0) = l.length + l.countP (fun c => c ≠ 0) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.length_cons]
    by_cases hc : c = 0 <;> simp [sigma, hc] <;> ring

lemma w_succ (k : ℕ) : w (k + 1) = (w k).flatMap sigma := rfl

lemma w_inv (k : ℕ) :
    (w k).length ≤ 3 * (w k).countP (fun c => c ≠ 0) ∧ 2 ^ k ≤ (w k).length := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    rw [w_succ, len_flat, cnt_flat, pow_succ]
    omega

lemma w_prefix_succ (k : ℕ) : w k <+: w (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0, 0], by decide⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u.flatMap sigma, ?_⟩
    have h2 : w (k + 1) = (w k).flatMap sigma := rfl
    rw [w_succ (k + 1), ← hu, List.flatMap_append, hu, h2]

lemma w_prefix {k k' : ℕ} (h : k ≤ k') : w k <+: w k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (w_prefix_succ n)

lemma getD_prefix {l l' : List ℕ} (h : l <+: l') {m : ℕ} (hm : m < l.length) :
    l'.getD m 0 = l.getD m 0 := by
  obtain ⟨u, rfl⟩ := h
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hm]

lemma t_eq (k m : ℕ) (hm : m < (w k).length) : t m = (w k).getD m 0 := by
  unfold t
  have h1 : m < (w (Nat.log 2 m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (w_inv _).2
  rcases le_total k (Nat.log 2 m + 1) with h | h
  · exact getD_prefix (w_prefix h) hm
  · exact (getD_prefix (w_prefix h) h1).symm

lemma flat_getD (l : List ℕ) (j r : ℕ) (hj : j < l.length)
    (hr : r < (sigma (l.getD j 0)).length) :
    (l.flatMap sigma).getD (((l.take j).flatMap sigma).length + r) 0
        = (sigma (l.getD j 0)).getD r 0 ∧
      ((l.take j).flatMap sigma).length + r < (l.flatMap sigma).length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons c l ih =>
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at hr
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add,
        List.flatMap_cons, List.getD_cons_zero, List.length_append]
      exact ⟨List.getD_append _ _ _ _ hr, by omega⟩
    | succ j =>
      simp only [List.getD_cons_succ] at hr ⊢
      simp only [List.length_cons] at hj
      obtain ⟨h1, h2⟩ := ih j (by omega) hr
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
      refine ⟨?_, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [show (sigma c).length + (List.flatMap sigma (List.take j l)).length + r
          - (sigma c).length = (List.flatMap sigma (List.take j l)).length + r by omega]
      exact h1

def P : ℕ → ℕ
  | 0 => 0
  | j + 1 => P j + (sigma (t j)).length

lemma Q_eq (k j : ℕ) (hj : j ≤ (w k).length) :
    (((w k).take j).flatMap sigma).length = P j := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    rw [List.take_succ, List.flatMap_append, List.length_append, ih (by omega), P,
      t_eq k j (by omega)]
    rw [List.getElem?_eq_getElem (show j < (w k).length by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (w k).length by omega)]

lemma S (j r : ℕ) (hr : r < (sigma (t j)).length) :
    t (P j + r) = (sigma (t j)).getD r 0 := by
  have hj : j < (w (j + 1)).length :=
    lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_succ j))) (w_inv _).2
  have htj := t_eq (j + 1) j hj
  rw [htj] at hr ⊢
  obtain ⟨h1, h2⟩ := flat_getD (w (j + 1)) j r hj hr
  rw [Q_eq _ _ hj.le] at h1 h2
  rw [t_eq (j + 1 + 1) _ h2]
  exact h1

lemma t0 : t 0 = 1 := by decide +kernel

lemma S0 (j : ℕ) : t (P j) = 1 := by
  have := S j 0 (by unfold sigma; split_ifs <;> simp)
  simp only [add_zero] at this
  rw [this]; unfold sigma; split_ifs <;> simp

lemma S1 (j : ℕ) (h : t j ≠ 0) :
    t (P j + 1) = 1 ∧ t (P j + 2) = 0 ∧ t (P j + 3) = 0 := by
  have hs : sigma (t j) = [1, 1, 0, 0] := by simp [sigma, h]
  refine ⟨?_, ?_, ?_⟩
  · rw [S j 1 (by simp [hs]), hs]; rfl
  · rw [S j 2 (by simp [hs]), hs]; rfl
  · rw [S j 3 (by simp [hs]), hs]; rfl

abbrev Z (N : ℕ) : ℕ := Nat.count (fun m => t m = 0) N

lemma cnt_P (j : ℕ) : Z (P j) + 2 * Z j = 2 * j ∧ P j + 3 * Z j = 4 * j := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    have h0 := S0 j
    by_cases h : t j = 0
    · have hs : sigma (t j) = [1] := by simp [sigma, h]
      rw [show P (j+1) = P j + 1 by simp [P, hs]]
      simp only [Z] at ih ⊢
      simp [Nat.count_succ, Nat.count_add, h0, h]
      omega
    · have hs : sigma (t j) = [1, 1, 0, 0] := by simp [sigma, h]
      obtain ⟨h1, h2, h3⟩ := S1 j h
      rw [show P (j+1) = P j + 4 by simp [P, hs]]
      simp only [Z] at ih ⊢
      simp [Nat.count_succ, Nat.count_add, h0, h1, h2, h3, h]
      omega

lemma P_ge (j : ℕ) : j + 3 ≤ P (j + 1) := by
  induction j with
  | zero => simp [P, t0, sigma]
  | succ j ih =>
    have : 1 ≤ (sigma (t (j + 1))).length := by unfold sigma; split_ifs <;> simp
    show j + 1 + 3 ≤ P (j + 1) + (sigma (t (j + 1))).length
    omega

lemma P_ge' (j : ℕ) : j ≤ P j := by
  cases j with
  | zero => simp [P]
  | succ j => have := P_ge j; omega

lemma decomp (N : ℕ) : ∃ j r, N = P j + r ∧ r < (sigma (t j)).length := by
  induction N with
  | zero => exact ⟨0, 0, by simp [P], by unfold sigma; split_ifs <;> simp⟩
  | succ N ih =>
    obtain ⟨j, r, hN, hr⟩ := ih
    by_cases h : r + 1 < (sigma (t j)).length
    · exact ⟨j, r + 1, by omega, h⟩
    · refine ⟨j + 1, 0, ?_, by unfold sigma; split_ifs <;> simp⟩
      show N + 1 = P j + (sigma (t j)).length + 0
      omega

noncomputable abbrev s : ℝ := Real.sqrt 3

noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - (1 - s / 3) * N

lemma hs3 : s * s = 3 := Real.mul_self_sqrt (by norm_num)

lemma s_lo : (1732 / 1000 : ℝ) < s := by
  have := hs3; have : 0 ≤ s := Real.sqrt_nonneg 3; nlinarith

lemma s_hi : s < (17321 / 10000 : ℝ) := by
  have := hs3; have : 0 ≤ s := Real.sqrt_nonneg 3; nlinarith

lemma D_P (j : ℕ) : D (P j) = (1 - s) * D j := by
  obtain ⟨h1, h2⟩ := cnt_P j
  have e1 : (Z (P j) : ℝ) = 2 * j - 2 * Z j := by
    have : ((Z (P j) + 2 * Z j : ℕ) : ℝ) = ((2 * j : ℕ) : ℝ) := by rw [h1]
    push_cast at this; linarith
  have e2 : (P j : ℝ) = 4 * j - 3 * Z j := by
    have : ((P j + 3 * Z j : ℕ) : ℝ) = ((4 * j : ℕ) : ℝ) := by rw [h2]
    push_cast at this; linarith
  unfold D
  rw [e1, e2]
  linear_combination (↑j / 3) * hs3

lemma main (N : ℕ) :
    (t N = 0 → -183 / 100 ≤ D N ∧ D N ≤ 77 / 100) ∧
      (t N ≠ 0 → -141 / 100 ≤ D N ∧ D N ≤ 134 / 100) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have slo := s_lo
  have shi := s_hi
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    norm_num [D, t0]
  obtain ⟨j, r, hN, hr⟩ := decomp N
  have hjN : j < N := by
    cases j with
    | zero => simp [P] at hN; omega
    | succ j => have := P_ge j; omega
  have ihj := ih j hjN
  have hDj : -183 / 100 ≤ D j ∧ D j ≤ 134 / 100 := by
    by_cases h : t j = 0
    · have := ihj.1 h; constructor <;> linarith
    · have := ihj.2 h; constructor <;> linarith
  have hDP := D_P j
  by_cases h : t j = 0
  · have hs : sigma (t j) = [1] := by simp [sigma, h]
    rw [hs] at hr
    simp at hr
    subst hr
    simp only [add_zero] at hN
    subst hN
    have : t (P j) ≠ 0 := by rw [S0 j]; norm_num
    refine ⟨fun h' => absurd h' this, fun _ => ?_⟩
    rw [hDP]
    obtain ⟨a1, a2⟩ := hDj
    constructor <;> nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (by linarith : 0 ≤ D j + 183/100),
      mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (by linarith : 0 ≤ 134/100 - D j)]
  · have hs : sigma (t j) = [1, 1, 0, 0] := by simp [sigma, h]
    rw [hs] at hr
    simp at hr
    obtain ⟨a1, a2⟩ := ihj.2 h
    obtain ⟨h1, h2, h3⟩ := S1 j h
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (by linarith : 0 ≤ D j + 141/100)
    have m2 := mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (by linarith : 0 ≤ 134/100 - D j)
    subst hN
    interval_cases r
    · have : t (P j) ≠ 0 := by rw [S0 j]; norm_num
      simp only [add_zero]
      refine ⟨fun h' => absurd h' this, fun _ => ?_⟩
      rw [hDP]
      constructor <;> nlinarith
    · have : t (P j + 1) ≠ 0 := by rw [h1]; norm_num
      refine ⟨fun h' => absurd h' this, fun _ => ?_⟩
      have e : D (P j + 1) = D (P j) - (1 - s / 3) := by
        simp only [D, Z, Nat.count_succ, S0 j]; push_cast; simp; ring
      rw [e, hDP]
      constructor <;> nlinarith
    · refine ⟨fun _ => ?_, fun h' => absurd h2 h'⟩
      have e : D (P j + 2) = D (P j) - 2 * (1 - s / 3) := by
        simp only [D, Z, Nat.count_succ, S0 j, h1]; push_cast; simp; ring
      rw [e, hDP]
      constructor <;> nlinarith
    · refine ⟨fun _ => ?_, fun h' => absurd h3 h'⟩
      have e : D (P j + 3) = D (P j) + 1 - 3 * (1 - s / 3) := by
        simp only [D, Z, Nat.count_succ, S0 j, h1, h2]; push_cast; simp; ring
      rw [e, hDP]
      constructor <;> nlinarith

lemma zeros_inf : (setOf (fun m => t m = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  refine ⟨P (P x) + 2, ?_, ?_⟩
  · exact (S1 (P x) (by rw [S0 x]; norm_num)).2.1
  · have := P_ge' (P x); have := P_ge' x; omega

end BdrSol

open BdrSol OeisA284506 in
theorem solution : type_of% @_root_.OeisA284506.a_approx := by
  intro n hn
  set m := Nat.nth (fun m => t m = 0) (n - 1) with hm
  have ha : OeisA284506.a n = m + 1 := rfl
  have htm : t m = 0 := Nat.nth_mem_of_infinite zeros_inf (n - 1)
  have hZ : Z m = n - 1 := Nat.count_nth_of_infinite zeros_inf (n - 1)
  obtain ⟨b1, b2⟩ := (main m).1 htm
  unfold D at b1 b2
  rw [hZ] at b1 b2
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  rw [hn1] at b1 b2
  rw [ha]
  push_cast
  have slo := s_lo
  have shi := s_hi
  have key : ((3 + s) / 2) * (1 - s / 3) = 1 := by linear_combination (-1/6 : ℝ) * hs3
  have e : (m : ℝ) = ((3 + s) / 2) * ((1 - s / 3) * m) := by rw [← mul_assoc, key, one_mul]
  have hc : (0 : ℝ) ≤ (3 + s) / 2 := by linarith
  have u1 : (1 - s / 3) * m ≤ n - 1 + 183 / 100 := by linarith
  have u2 : n - 1 - 77 / 100 ≤ (1 - s / 3) * m := by linarith
  have v1 := mul_le_mul_of_nonneg_left u1 hc
  have v2 := mul_le_mul_of_nonneg_left u2 hc
  rw [← e] at v1 v2
  show (-3 : ℝ) < n * ((3 + s) / 2) - (m + 1) ∧ (n : ℝ) * ((3 + s) / 2) - (m + 1) < 4
  constructor <;> nlinarith
