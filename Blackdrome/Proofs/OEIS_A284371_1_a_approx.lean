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
import Blackdrome.Statements.OEIS_A284371_1

namespace OeisA284371Sol
open OeisA284371

noncomputable def cond (c o n : ℕ) : Prop :=
  if c = 1 then -(1 + Real.sqrt 3) < Real.sqrt 3 * o - n ∧ Real.sqrt 3 * o - n < 2
  else c = 0 ∧ -Real.sqrt 3 < Real.sqrt 3 * o - n ∧ Real.sqrt 3 * o - n < 1 + Real.sqrt 3

def goodAux : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | n, o, c :: L => cond c o n ∧ goodAux (n + 1) (o + if c = 1 then 1 else 0) L

lemma s_facts : Real.sqrt 3 * Real.sqrt 3 = 3 ∧ 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨h3, ?_, ?_⟩ <;> nlinarith

lemma step0 (N O : ℕ) (h : cond 0 O N) : cond 1 (N + O) (N + 3 * O) := by
  obtain ⟨h3, h1, h2⟩ := s_facts
  simp only [cond] at *
  simp at h
  obtain ⟨ha, hb⟩ := h
  push_cast
  constructor <;> nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 ha), mul_pos (sub_pos.2 h1) (sub_pos.2 hb)]

lemma step1 (N O : ℕ) (h : cond 1 O N) :
    cond 1 (N + O) (N + 3 * O) ∧ cond 0 (N + O + 1) (N + 3 * O + 1) ∧
    cond 0 (N + O + 1) (N + 3 * O + 2) ∧ cond 1 (N + O + 1) (N + 3 * O + 3) := by
  obtain ⟨h3, h1, h2⟩ := s_facts
  simp only [cond] at *
  simp at h
  obtain ⟨ha, hb⟩ := h
  have p1 := mul_pos (sub_pos.2 h1) (sub_pos.2 ha)
  have p2 := mul_pos (sub_pos.2 h1) (sub_pos.2 hb)
  simp
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

lemma gcongr' {a b a' b' : ℕ} {L : List ℕ} (h1 : a = a') (h2 : b = b') :
    goodAux a b L → goodAux a' b' L := by subst h1; subst h2; exact id

lemma good_flat : ∀ (L : List ℕ) (N O : ℕ), goodAux N O L →
    goodAux (N + 3 * O) (N + O) (L.flatMap sigma)
  | [], _, _, _ => by simp [goodAux]
  | c :: L, N, O, ⟨hc, hL⟩ => by
    have ih := good_flat L _ _ hL
    by_cases h1 : c = 1
    · subst h1
      obtain ⟨a1, a2, a3, a4⟩ := step1 N O hc
      simp only [List.flatMap_cons, sigma, goodAux, List.cons_append, List.nil_append]
      simp only [if_true, one_ne_zero, if_false]
      refine ⟨a1, a2, a3, a4, ?_⟩
      exact gcongr' (by simp; omega) (by simp; omega) ih
    · have h0 : c = 0 := by
        unfold cond at hc; simp [h1] at hc; exact hc.1
      subst h0
      have a1 := step0 N O hc
      simp only [List.flatMap_cons, sigma, goodAux, List.cons_append, List.nil_append]
      simp only [if_true, one_ne_zero, if_false]
      refine ⟨a1, ?_⟩
      exact gcongr' (by simp; omega) (by simp; omega) ih

lemma good_w : ∀ k, goodAux 0 0 (w k)
  | 0 => by
    obtain ⟨h3, h1, h2⟩ := s_facts
    simp [w, goodAux, cond]
    all_goals (try refine ⟨?_, ?_⟩) <;> linarith
  | k + 1 => by
    have := good_flat _ 0 0 (good_w k)
    simpa [w] using this

lemma ccongr {c o n o' n' : ℕ} (h : cond c o n) (h1 : o = o') (h2 : n = n') : cond c o' n' := by
  subst h1; subst h2; exact h

lemma good_idx : ∀ (L : List ℕ) (N O : ℕ), goodAux N O L → ∀ i < L.length,
    cond (L.getD i 0) (O + Nat.count (fun j => L.getD j 0 = 1) i) (N + i)
  | [], _, _, _, i, hi => by simp at hi
  | c :: L, N, O, ⟨hc, hL⟩, 0, _ => by simpa using hc
  | c :: L, N, O, ⟨hc, hL⟩, i + 1, hi => by
    have := good_idx L _ _ hL i (by simpa using hi)
    rw [Nat.count_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ccongr this ?_ (by omega)
    split_ifs <;> omega

lemma flat_len : ∀ L : List ℕ, (L.flatMap sigma).length = L.length + 3 * L.countP (· ≠ 0) ∧
    (L.flatMap sigma).countP (· ≠ 0) = L.length + L.countP (· ≠ 0)
  | [] => by simp
  | c :: L => by
    obtain ⟨h1, h2⟩ := flat_len L
    by_cases hc : c = 0
    · subst hc; simp [sigma, List.countP_cons] at h1 h2 ⊢; omega
    · simp [sigma, hc, List.countP_cons] at h1 h2 ⊢; omega

lemma w_len : ∀ k, 2 ^ k ≤ (w k).length ∧ 2 ^ (k + 1) ≤ (w (k + 1)).length ∧ (w k).length ≤ (w (k+1)).countP (· ≠ 0)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨a, b, c⟩ := w_len k
    have e1 := flat_len (w k)
    have e2 := flat_len (w (k + 1))
    have hw1 : w (k + 1) = (w k).flatMap sigma := rfl
    have hw2 : w (k + 2) = (w (k + 1)).flatMap sigma := rfl
    refine ⟨b, ?_, ?_⟩
    · rw [hw2, e2.1, pow_succ, pow_succ]; rw [pow_succ] at b; omega
    · rw [hw2, e2.2]; omega

lemma w_prefix (k : ℕ) : w k <+: w (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R.flatMap sigma, ?_⟩
    show (w k).flatMap sigma ++ R.flatMap sigma = (w (k + 1)).flatMap sigma
    rw [← List.flatMap_append, hR]

lemma w_prefix' {k k' : ℕ} (h : k ≤ k') : w k <+: w k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (w_prefix n)

lemma t_eq {j K : ℕ} (h : Nat.log 2 j + 1 ≤ K) : t j = (w K).getD j 0 := by
  unfold t
  have hj : j < (w (Nat.log 2 j + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) j) (w_len _).1
  obtain ⟨R, hR⟩ := w_prefix' h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hR, List.getElem?_append_left hj]

lemma count_congr' {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] :
    ∀ m, (∀ j < m, (p j ↔ q j)) → Nat.count p m = Nat.count q m
  | 0, _ => by simp
  | m + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_congr' m (fun j hj => h j (by omega))]
    simp only [h m (by omega)]

lemma key (m : ℕ) : cond (t m) (Nat.count (fun j => t j = 1) m) m := by
  set K := Nat.log 2 m + 1
  have hm : m < (w K).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (w_len _).1
  have := good_idx (w K) 0 0 (good_w K) m hm
  simp only [zero_add] at this
  rw [t_eq (le_refl K)]
  rwa [count_congr' m (fun j hj => by
    rw [t_eq (show Nat.log 2 j + 1 ≤ K from by
      have := Nat.log_mono_right (b := 2) hj.le; omega)])]

lemma key_low (m : ℕ) : -(1 + Real.sqrt 3) < Real.sqrt 3 * (Nat.count (fun j => t j = 1) m) - m := by
  have h := key m
  obtain ⟨h3, h1, h2⟩ := s_facts
  unfold cond at h
  split_ifs at h
  · exact h.1
  · linarith [h.2.1]

lemma inf : {j | t j = 1}.Infinite := by
  intro hfin
  obtain ⟨h3, h1, h2⟩ := s_facts
  set C := hfin.toFinset.card
  have hc := Nat.count_le_card hfin (2 * C + 3)
  have hl := key_low (2 * C + 3)
  have : ((Nat.count (fun j => t j = 1) (2 * C + 3) : ℕ) : ℝ) ≤ C := by exact_mod_cast hc
  push_cast at hl
  nlinarith

end OeisA284371Sol

open OeisA284371Sol in
theorem solution : type_of% @_root_.OeisA284371.a_approx := by
  intro n hn
  obtain ⟨h3, h1, h2⟩ := s_facts
  have hp := Nat.nth_mem_of_infinite inf (n - 1)
  have hcnt := Nat.count_nth_of_infinite inf (n - 1)
  have h := key (Nat.nth (fun m => OeisA284371.t m = 1) (n - 1))
  rw [hp, hcnt] at h
  simp only [OeisA284371Sol.cond, if_true] at h
  unfold OeisA284371.a
  have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [e] at h
  push_cast
  constructor <;> nlinarith [h.1, h.2]
