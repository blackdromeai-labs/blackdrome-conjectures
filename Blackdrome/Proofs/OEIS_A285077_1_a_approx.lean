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
import Blackdrome.Statements.OEIS_A285077_1

namespace OeisA285077Sol
open OeisA285077

noncomputable def stp (c : ℕ) : ℝ := if c = 0 then 1 else -Real.sqrt 2

noncomputable def G (l : List ℕ) : ℝ := (l.map stp).sum

def Good : ℝ → List ℕ → Prop
  | _, [] => True
  | x, c :: l => (-Real.sqrt 2 ≤ x ∧ x < 1) ∧ (c = 0 ↔ x < 0) ∧ Good (x + stp c) l

def S2 (c : ℕ) : List ℕ := if c = 0 then [0, 1, 0, 1, 0] else [1, 0, 0, 1, 0, 1, 0]

noncomputable def lam : ℝ := 3 - 2 * Real.sqrt 2

lemma flat_S2 (l : List ℕ) : (l.flatMap sigma).flatMap sigma = l.flatMap S2 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
    congr 1
    unfold sigma S2
    split_ifs <;> simp [sigma]

lemma w_succ (k : ℕ) : w (k + 1) = (w k).flatMap S2 := by
  rw [w, flat_S2]

lemma G_nil : G [] = 0 := by simp [G]

lemma G_cons (c : ℕ) (l : List ℕ) : G (c :: l) = stp c + G l := by simp [G]

lemma G_append (A B : List ℕ) : G (A ++ B) = G A + G B := by
  simp [G, List.map_append, List.sum_append]

lemma Good_append (x : ℝ) (A B : List ℕ) (hA : Good x A) (hB : Good (x + G A) B) :
    Good x (A ++ B) := by
  induction A generalizing x with
  | nil => simpa [G_nil] using hB
  | cons c A ih =>
    obtain ⟨h1, h2, h3⟩ := hA
    refine ⟨h1, h2, ?_⟩
    apply ih _ h3
    rw [G_cons] at hB
    rwa [add_assoc]

lemma sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma G_S2 (c : ℕ) : G (S2 c) = lam * stp c := by
  have := sq2
  unfold S2 lam stp
  by_cases hc : c = 0
  · simp [hc, G, stp]; ring
  · simp [hc, G, stp]; nlinarith

lemma sq2_lo : (1.414 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sq2_hi : Real.sqrt 2 < 1.4143 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma Good_S2 (x : ℝ) (c : ℕ) (hr : -Real.sqrt 2 ≤ x ∧ x < 1) (hc : c = 0 ↔ x < 0) :
    Good (lam * x) (S2 c) := by
  have h2 := sq2
  have hlo := sq2_lo
  have hhi := sq2_hi
  obtain ⟨hr1, hr2⟩ := hr
  unfold lam
  by_cases h : c = 0
  · have hx : x < 0 := hc.mp h
    simp only [h, S2, if_true, Good, stp, if_false, one_ne_zero, true_iff, false_iff, not_lt,
      and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;>
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x + Real.sqrt 2) (by linarith : (0:ℝ) ≤ 1.4143 - Real.sqrt 2),
        mul_nonneg (by linarith : (0:ℝ) ≤ -x) (by linarith : (0:ℝ) ≤ Real.sqrt 2 - 1.414),
        mul_nonneg (by linarith : (0:ℝ) ≤ x + Real.sqrt 2) (by linarith : (0:ℝ) ≤ Real.sqrt 2 - 1.414),
        mul_nonneg (by linarith : (0:ℝ) ≤ -x) (by linarith : (0:ℝ) ≤ 1.4143 - Real.sqrt 2)]
  · have hx : 0 ≤ x := by
      by_contra hneg; exact h (hc.mpr (by linarith))
    simp only [h, S2, if_false, Good, stp, if_true, one_ne_zero, true_iff, false_iff, not_lt,
      and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_,
      ⟨?_, ?_⟩, ?_⟩ <;>
      linarith [mul_le_mul_of_nonneg_left hlo.le hx, mul_le_mul_of_nonneg_left hhi.le hx,
        mul_comm x (Real.sqrt 2)]

lemma Good_flat (x : ℝ) (l : List ℕ) (h : Good x l) : Good (lam * x) (l.flatMap S2) := by
  induction l generalizing x with
  | nil => simp [Good]
  | cons c l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.flatMap_cons]
    apply Good_append _ _ _ (Good_S2 x c h1 h2)
    rw [G_S2, ← mul_add]
    exact ih _ h3

lemma Good_w (k : ℕ) : Good 0 (w k) := by
  induction k with
  | zero =>
    simp only [w, Good]
    refine ⟨⟨?_, by norm_num⟩, by simp, trivial⟩
    have := Real.sqrt_nonneg 2; linarith
  | succ k ih =>
    rw [w_succ]
    simpa using Good_flat 0 _ ih

lemma Good_index (x : ℝ) (l : List ℕ) (h : Good x l) (m : ℕ) (hm : m < l.length) :
    (-Real.sqrt 2 ≤ x + G (l.take m) ∧ x + G (l.take m) < 1) ∧
      (l[m] = 0 ↔ x + G (l.take m) < 0) := by
  induction l generalizing x m with
  | nil => simp at hm
  | cons c l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    cases m with
    | zero => simpa [G_nil] using ⟨h1, h2⟩
    | succ m =>
      have := ih (x + stp c) h3 m (by simpa using hm)
      simp only [List.take_succ_cons, G_cons, List.getElem_cons_succ]
      rw [← add_assoc]
      exact this

lemma G_eq (l : List ℕ) :
    G l = (l.count 0 : ℝ) - Real.sqrt 2 * ((l.length : ℝ) - l.count 0) := by
  induction l with
  | nil => simp [G_nil]
  | cons c l ih =>
    rw [G_cons, ih]
    by_cases hc : c = 0
    · subst hc; simp [stp, List.count_cons]; ring
    · simp [stp, List.count_cons, hc]; ring

lemma w_prefix (k : ℕ) : w k <+: w (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.flatMap S2, ?_⟩
    rw [w_succ (k + 1), ← hr, List.flatMap_append, ← w_succ, hr]

lemma w_prefix_le (i j : ℕ) (h : i ≤ j) : w i <+: w j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (w_prefix j)

lemma len_flat (l : List ℕ) : 2 * l.length ≤ (l.flatMap S2).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : 5 ≤ (S2 c).length := by unfold S2; split_ifs <;> simp
    omega

lemma w_len (k : ℕ) : 2 ^ k ≤ (w k).length := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    rw [w_succ, pow_succ]
    have := len_flat (w k)
    omega

lemma t_eq (m K : ℕ) (hK : Nat.log 2 m + 1 ≤ K) : t m = (w K).getD m 0 := by
  have hm : m < (w (Nat.log 2 m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (w_len _)
  obtain ⟨r, hr⟩ := w_prefix_le _ _ hK
  unfold t
  rw [← hr, List.getD_append _ _ _ _ hm]

lemma tfacts (m : ℕ) :
    (-Real.sqrt 2 ≤ (Nat.count (fun i => t i = 0) m : ℝ) - Real.sqrt 2 * ((m : ℝ) - Nat.count (fun i => t i = 0) m) ∧
      (Nat.count (fun i => t i = 0) m : ℝ) - Real.sqrt 2 * ((m : ℝ) - Nat.count (fun i => t i = 0) m) < 1) ∧
    (t m = 0 ↔ (Nat.count (fun i => t i = 0) m : ℝ) - Real.sqrt 2 * ((m : ℝ) - Nat.count (fun i => t i = 0) m) < 0) := by
  set K := Nat.log 2 m + 1 with hKdef
  have hML : m < (w K).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (w_len _)
  have htk : ∀ i ≤ m, t i = (w K).getD i 0 := fun i hi =>
    t_eq i K (by have := Nat.log_mono_right (b := 2) hi; omega)
  have hc : ∀ i, i ≤ m → Nat.count (fun i => t i = 0) i = ((w K).take i).count 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Nat.count_succ, ih (by omega), List.take_succ, List.count_append,
        htk i (by omega), List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem _ _ (by omega)]
      by_cases h0 : (w K)[i] = 0 <;> simp [h0]
  have hidx := Good_index 0 (w K) (Good_w K) m hML
  rw [zero_add, G_eq, List.length_take, min_eq_left hML.le, ← hc m le_rfl] at hidx
  rw [htk m le_rfl, List.getD_eq_getElem _ _ hML]
  exact hidx

lemma hinf : (setOf (fun m => t m = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  by_cases h1 : t (a + 1) = 0
  · exact ⟨a + 1, h1, by omega⟩
  · refine ⟨a + 2, ?_, by omega⟩
    have f1 := tfacts (a + 1)
    have f2 := tfacts (a + 2)
    have hcnt : Nat.count (fun i => t i = 0) (a + 2) = Nat.count (fun i => t i = 0) (a + 1) := by
      rw [Nat.count_succ]; simp [h1]
    rw [hcnt] at f2
    show t (a + 2) = 0
    rw [f2.2]
    have hy : ¬ ((Nat.count (fun i => t i = 0) (a + 1) : ℝ) - Real.sqrt 2 * (((a + 1 : ℕ) : ℝ) -
        Nat.count (fun i => t i = 0) (a + 1)) < 0) := fun h => h1 (f1.2.mpr h)
    push_cast at hy f1 ⊢
    have := f1.1.2
    have hs := sq2_lo
    nlinarith

end OeisA285077Sol

theorem solution : type_of% @_root_.OeisA285077.a_approx := by
  intro n hn
  open OeisA285077 OeisA285077Sol in
  have h1 : t (Nat.nth (fun m => t m = 0) (n - 1)) = 0 := Nat.nth_mem_of_infinite hinf (n - 1)
  have h2 : Nat.count (fun m => t m = 0) (Nat.nth (fun m => t m = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite hinf (n - 1)
  have f := OeisA285077Sol.tfacts (Nat.nth (fun m => t m = 0) (n - 1))
  rw [h2] at f
  have hy := f.2.mp h1
  have hlo := f.1.1
  unfold OeisA285077.a
  generalize Nat.nth (fun m => OeisA285077.t m = 0) (n - 1) = M at hy hlo ⊢
  push_cast [Nat.cast_sub hn] at hy hlo ⊢
  have hs := OeisA285077Sol.sq2
  have hs1 := OeisA285077Sol.sq2_lo
  have key : Real.sqrt 2 * (n * (Real.sqrt 2 / 2 + 1) - (M + 1)) =
      ((n : ℝ) - 1 - Real.sqrt 2 * (M - (n - 1))) + 1 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  constructor
  · nlinarith
  · nlinarith
