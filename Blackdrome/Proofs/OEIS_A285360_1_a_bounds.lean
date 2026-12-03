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
import Blackdrome.Statements.OEIS_A285360_1

namespace OeisA285360Sol

open OeisA285360

noncomputable def l (c : ℕ) : ℝ := if c = 0 then -1 else Real.sqrt 2 - 1

lemma l0 : l 0 = -1 := by simp [l]
lemma l1 : l 1 = Real.sqrt 2 - 1 := by simp [l]

lemma step0 : step 0 = [1, 0] := by simp [step]
lemma step1 : step 1 = [1, 1, 0, 1] := by simp [step]

noncomputable def L : List ℕ → ℝ
  | [] => 0
  | c :: w => l c + L w

def Inv : ℝ → List ℕ → Prop
  | _, [] => True
  | t, c :: w => (c = 0 ∨ c = 1) ∧ Real.sqrt 2 - 2 ≤ t + l c ∧ t + l c < 2 ∧
      (c = 1 → 0 < t + l c) ∧ Inv (t + l c) w

def posR : List ℕ → List ℕ
  | [] => []
  | c :: w => if c = 1 then 0 :: (posR w).map (· + 1) else (posR w).map (· + 1)

lemma inv_append (A B : List ℕ) (t : ℝ) : Inv t (A ++ B) ↔ Inv t A ∧ Inv (t + L A) B := by
  induction A generalizing t with
  | nil => simp [Inv, L]
  | cons c A ih =>
    simp only [List.cons_append, Inv, L, ih, ← add_assoc]
    tauto

lemma s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s_lo : 1.41 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s_hi : Real.sqrt 2 < 1.42 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma L_step (c : ℕ) (hc : c = 0 ∨ c = 1) : L (step c) = (2 - Real.sqrt 2) * l c := by
  rcases hc with rfl | rfl
  · simp [step, L, l]; ring
  · simp [step, L, l]; nlinarith [s2]

lemma main (w : List ℕ) (t : ℝ) (h1 : Real.sqrt 2 - 2 ≤ t) (h2 : t < 2) (h : Inv t w) :
    Inv ((2 - Real.sqrt 2) * t) (w.flatMap step) := by
  induction w generalizing t with
  | nil => simp [Inv]
  | cons c w ih =>
    obtain ⟨hc, k1, k2, k3, hw⟩ := h
    rw [List.flatMap_cons, inv_append]
    constructor
    · have hl := s_lo
      have hh := s_hi
      have hs := s2
      have hlam : 0 < 2 - Real.sqrt 2 := by linarith
      rcases hc with rfl | rfl
      · simp only [l0] at k1 k2
        simp only [step0, step1, Inv, l0, l1]
        norm_num
        and_intros <;> try trivial
        all_goals
          nlinarith [mul_nonneg hlam.le (sub_nonneg.2 h1), mul_pos hlam (sub_pos.2 h2),
            mul_nonneg hlam.le (sub_nonneg.2 k1), mul_pos hlam (sub_pos.2 k2)]
      · specialize k3 rfl
        simp only [l1] at k1 k2 k3
        simp only [step0, step1, Inv, l0, l1]
        norm_num
        and_intros <;> try trivial
        all_goals
          nlinarith [mul_nonneg hlam.le (sub_nonneg.2 h1), mul_pos hlam (sub_pos.2 h2),
            mul_pos hlam k3, mul_pos hlam (sub_pos.2 k2)]
    · rw [L_step c hc, ← mul_add]
      exact ih _ k1 k2 hw

lemma inv_iter (k : ℕ) : Inv 0 (iter (k + 1)) := by
  induction k with
  | zero =>
    have hl := s_lo
    have hh := s_hi
    simp only [iter, step0, List.flatMap_cons, List.flatMap_nil, List.append_nil, Inv, l0, l1]
    norm_num
    and_intros <;> try trivial
    all_goals linarith
  | succ k ih =>
    have := main (iter (k + 1)) 0 (by linarith [s_hi]) (by norm_num) ih
    simpa [iter] using this

lemma pos_lemma (w : List ℕ) (t : ℝ) (h : Inv t w) (m : ℕ) (hm : m < (posR w).length) :
    0 < t + ((m : ℝ) + 1) * Real.sqrt 2 - (((posR w)[m] : ℕ) + 1 : ℝ) ∧
    t + ((m : ℝ) + 1) * Real.sqrt 2 - (((posR w)[m] : ℕ) + 1 : ℝ) < 2 := by
  induction w generalizing t m with
  | nil => simp [posR] at hm
  | cons c w ih =>
    obtain ⟨hc, k1, k2, k3, hw⟩ := h
    rcases hc with rfl | rfl
    · simp only [posR, if_neg (by norm_num : (0:ℕ) ≠ 1), List.length_map] at hm ⊢
      have := ih _ hw m hm
      simp only [List.getElem_map]
      simp only [l0] at this
      push_cast
      constructor <;> linarith [this.1, this.2]
    · simp only [posR, if_true, List.length_cons, List.length_map] at hm ⊢
      cases m with
      | zero =>
        simp only [List.getElem_cons_zero]
        have := k3 rfl
        simp only [l1] at k2 this
        push_cast
        constructor <;> linarith
      | succ m =>
        simp only [List.getElem_cons_succ, List.getElem_map]
        have := ih _ hw m (by omega)
        simp only [l1] at this
        push_cast
        constructor <;> linarith [this.1, this.2]

lemma filter_eq (w : List ℕ) :
    (List.range w.length).filter (fun i => w.getD i 9 = 1) = posR w := by
  induction w with
  | nil => simp [posR]
  | cons c w ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have : (List.filter ((fun i => decide ((c :: w).getD i 9 = 1)) ∘ fun x => x + 1)
        (List.range w.length)) = List.filter (fun i => w.getD i 9 = 1) (List.range w.length) := by
      congr 1
    rw [this, ih]
    by_cases hc : c = 1 <;> simp [posR, hc]

lemma posR_append (A B : List ℕ) :
    (posR (A ++ B)).length = (posR A).length + (posR B).length := by
  induction A with
  | nil => simp [posR]
  | cons c A ih =>
    by_cases hc : c = 1 <;> simp [posR, hc, ih] <;> omega

lemma posR_flat (w : List ℕ) : 2 * (posR w).length ≤ (posR (w.flatMap step)).length := by
  induction w with
  | nil => simp [posR]
  | cons c w ih =>
    rw [List.flatMap_cons, posR_append]
    have : 2 * (posR [c]).length ≤ (posR (step c)).length := by
      by_cases h0 : c = 0
      · subst h0; simp [posR, step]
      · by_cases h1 : c = 1
        · subst h1; simp [posR, step]
        · simp [posR, step, h0, h1]
    have e : (posR (c :: w)).length = (posR [c]).length + (posR w).length := by
      rw [show c :: w = [c] ++ w from rfl, posR_append]
    rw [e]; omega

lemma ones_iter (k : ℕ) : 2 ^ k ≤ (posR (iter (k + 1))).length := by
  induction k with
  | zero => simp [iter, step, posR]
  | succ k ih =>
    have := posR_flat (iter (k + 1))
    rw [pow_succ]
    show _ ≤ (posR ((iter (k + 1)).flatMap step)).length
    omega

end OeisA285360Sol

open OeisA285360Sol in
theorem solution : type_of% @_root_.OeisA285360.a_bounds := by
  intro n hn
  set K := 2 * Nat.log 2 n + 3 with hK
  have hbig : n - 1 < (posR (OeisA285360.iter (K + 1))).length := by
    have h1 := ones_iter K
    have h2 : n < 2 ^ (Nat.log 2 n).succ := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : 2 ^ (Nat.log 2 n).succ ≤ 2 ^ K :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ha : OeisA285360.a n = (posR (OeisA285360.iter (K + 1)))[n - 1] + 1 := by
    unfold OeisA285360.a
    have : 2 * Nat.log 2 n + 4 = K + 1 := by omega
    simp only [this]
    rw [filter_eq, List.getD_eq_getElem _ _ (by simpa using hbig), List.getElem_map]
  have := pos_lemma _ 0 (inv_iter K) (n - 1) hbig
  have hn' : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn'] at this
  rw [ha]
  push_cast at this ⊢
  constructor <;> linarith [this.1, this.2]
