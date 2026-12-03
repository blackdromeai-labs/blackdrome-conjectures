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

public import Blackdrome.Statements.OEIS_A284678_1
import Blackdrome.Statements.OEIS_A284678_1

namespace A284678Sol
open OeisA284678

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap step := by simp only [iter]
lemma iter_zero : iter 0 = [0] := by simp only [iter]

attribute [local irreducible] OeisA284678.iter

noncomputable def lam : ℝ := (3 + Real.sqrt 13) / 2

noncomputable def f (c : ℕ) : ℝ := if c = 0 then lam else -1

noncomputable def D (w : List ℕ) : ℝ := (w.map f).sum

lemma lam_sq : lam * lam = 3 * lam + 1 := by
  have h : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  unfold lam
  linear_combination h / 4

lemma lam_gt : 33 / 10 < lam := by
  have : (36 / 10 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold lam; linarith

lemma lam_lt : lam < 331 / 100 := by
  have : Real.sqrt 13 < (361 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold lam; linarith

lemma D_append (u v : List ℕ) : D (u ++ v) = D u + D v := by
  simp [D]

lemma D_step (c : ℕ) : D (step c) = -(lam - 3) * f c := by
  have := lam_sq
  by_cases h : c = 0
  · simp [D, step, f, h]; linear_combination this
  · simp [D, step, f, h]; ring

lemma D_flat (w : List ℕ) : D (w.flatMap step) = -(lam - 3) * D w := by
  induction w with
  | nil => simp [D]
  | cons c w ih =>
    rw [List.flatMap_cons, D_append, ih, D_step]
    simp only [D, List.map_cons, List.sum_cons]
    ring

lemma decomp (w : List ℕ) : ∀ m, ∃ j t, (w.flatMap step).take m = (w.take j).flatMap step ++ t ∧
    (t = [] ∨ t = [0] ∨ t = [0, 1] ∨ t = [0, 1, 1]) ∧
    ((w.flatMap step)[m]? = some 0 → t = []) := by
  induction w with
  | nil =>
    intro m
    exact ⟨0, [], by simp, Or.inl rfl, fun _ => rfl⟩
  | cons c w ih =>
    intro m
    by_cases hm : m < (step c).length
    · refine ⟨0, (step c).take m, ?_, ?_, ?_⟩
      · rw [List.flatMap_cons, List.take_append_of_le_length hm.le]; simp
      · by_cases h : c = 0
        · simp [step, h] at hm ⊢; simp [hm]
        · simp [step, h] at hm ⊢
          have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
      · rw [List.flatMap_cons, List.getElem?_append_left hm]
        by_cases h : c = 0
        · simp [step, h] at hm ⊢; simp [hm]
        · simp [step, h] at hm ⊢
          have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp
    · push Not at hm
      obtain ⟨j, t, h1, h2, h3⟩ := ih (m - (step c).length)
      refine ⟨j + 1, t, ?_, h2, ?_⟩
      · rw [List.flatMap_cons, List.take_append, List.take_of_length_le hm, h1,
          List.take_succ_cons, List.flatMap_cons, List.append_assoc]
      · rw [List.flatMap_cons, List.getElem?_append_right hm]
        exact h3

lemma bounds (k : ℕ) : ∀ m, -lam / 3 ≤ D ((iter k).take m) ∧ D ((iter k).take m) ≤ lam + 1 / 3 := by
  have h1 := lam_gt
  have h2 := lam_lt
  have h3 := lam_sq
  induction k with
  | zero =>
    intro m
    cases m with
    | zero => simp [D]; constructor <;> linarith
    | succ m =>
      have e0 : D ((iter 0).take (m + 1)) = lam := by simp [iter_zero, D, f]
      rw [e0]; constructor <;> linarith
  | succ k ih =>
    intro m
    obtain ⟨j, t, e, ht, -⟩ := decomp (iter k) m
    rw [iter_succ, e, D_append, D_flat]
    obtain ⟨l, u⟩ := ih j
    have hD : 0 ≤ D t ∧ D t ≤ lam := by
      rcases ht with rfl | rfl | rfl | rfl <;> simp [D, f] <;>
        (try constructor) <;> linarith
    have p : 0 ≤ lam - 3 := by linarith
    have q1 := mul_le_mul_of_nonneg_left l p
    have q2 := mul_le_mul_of_nonneg_left u p
    constructor
    · nlinarith [hD.1]
    · nlinarith [hD.2]

lemma D_count (w : List ℕ) : D w = (lam + 1) * (w.count 0 : ℝ) - w.length := by
  induction w with
  | nil => simp [D]
  | cons c w ih =>
    have : D (c :: w) = f c + D w := by simp [D]
    rw [this, ih]
    by_cases h : c = 0
    · simp [f, h]; ring
    · simp [f, h]; ring

lemma counts (w : List ℕ) :
    (w.flatMap step).count 0 + w.count 0 = w.length ∧
    (w.flatMap step).length + 3 * (w.flatMap step).count 0 + w.count 0
      = (w.flatMap step).length + 3 * (w.flatMap step).count 0 + w.count 0 ∧
    (w.flatMap step).length + 3 * w.count 0 = 4 * w.length - 0 * w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    obtain ⟨i1, -, i3⟩ := ih
    by_cases h : c = 0
    · simp [step, h] at i1 i3 ⊢; omega
    · simp [step, h] at i1 i3 ⊢; omega

def ones (w : List ℕ) : ℕ := w.length - w.count 0

lemma ones_grow (k : ℕ) : 3 ^ k ≤ ones (iter (k + 1)) := by
  induction k with
  | zero => simp [ones, iter_succ, iter_zero, step]
  | succ k ih =>
    have e := iter_succ (k + 1)
    obtain ⟨c1, -, c3⟩ := counts (iter (k + 1))
    have := List.count_le_length (a := 0) (l := iter (k + 1))
    unfold ones at ih ⊢
    rw [e, pow_succ]
    omega

lemma enough (n : ℕ) : n ≤ (iter (2 * Nat.log 2 n + 5)).count 0 := by
  set L := Nat.log 2 n with hL
  have h1 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ (L + 1) ≤ 3 ^ (2 * L + 3) :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 := ones_grow (2 * L + 3)
  have e : iter (2 * L + 5) = (iter (2 * L + 3 + 1)).flatMap step := by
    rw [← iter_succ]
  obtain ⟨c1, -, -⟩ := counts (iter (2 * L + 3 + 1))
  unfold ones at h3
  rw [e]
  omega

lemma filt (p : ℕ → Bool) (N : ℕ) : ∀ k i, ((List.range N).filter p)[k]? = some i →
    i < N ∧ p i = true ∧ ((List.range i).filter p).length = k := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro k i h
    rw [List.range_succ, List.filter_append] at h
    by_cases hk : k < ((List.range N).filter p).length
    · rw [List.getElem?_append_left hk] at h
      obtain ⟨a, b, c⟩ := ih k i h
      exact ⟨by omega, b, c⟩
    · push Not at hk
      rw [List.getElem?_append_right hk] at h
      by_cases hp : p N = true
      · simp [hp, List.getElem?_singleton] at h
        obtain ⟨h0, rfl⟩ := h
        exact ⟨by omega, hp, by omega⟩
      · simp [hp] at h

lemma filt_count (w : List ℕ) : ∀ i, i ≤ w.length →
    ((List.range i).filter fun i => w.getD i 9 = 0).length = (w.take i).count 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have hi : i < w.length := by omega
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
      List.take_succ_eq_append_getElem hi, List.count_append]
    congr 1
    by_cases h0 : w[i] = 0
    · simp [hi, h0]
    · simp [hi, h0]

end A284678Sol

open A284678Sol OeisA284678

attribute [local irreducible] OeisA284678.iter in
public theorem solution : type_of% @_root_.OeisA284678.a_bounds := by
  intro n hn
  set K := 2 * Nat.log 2 n + 5 with hK
  set w := iter K with hw
  have hen : n ≤ w.count 0 := enough n
  have hlen : ((List.range w.length).filter fun i => w.getD i 9 = 0).length = w.count 0 := by
    rw [filt_count w _ le_rfl, List.take_length]
  have hlt : n - 1 < ((List.range w.length).filter fun i => w.getD i 9 = 0).length := by omega
  obtain ⟨i, hi⟩ : ∃ i, ((List.range w.length).filter fun i => w.getD i 9 = 0)[n - 1]? = some i :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨h1, h2, h3⟩ := filt _ _ _ _ hi
  have ha : a n = i + 1 := by
    unfold a
    simp only [← hK, ← hw]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hi]
    rfl
  have h0 : w[i]? = some 0 := by
    simp [h1] at h2
    simp [h1, h2]
  have hc : (w.take i).count 0 = n - 1 := by
    rw [← filt_count w i h1.le]; exact h3
  have ew : w = (iter (2 * Nat.log 2 n + 4)).flatMap step := by
    rw [← iter_succ]
  obtain ⟨j, t, e, -, ht⟩ := decomp (iter (2 * Nat.log 2 n + 4)) i
  have t0 : t = [] := ht (ew ▸ h0)
  rw [t0, List.append_nil, ← ew] at e
  have hD : D (w.take i) = -(lam - 3) * D ((iter (2 * Nat.log 2 n + 4)).take j) := by
    rw [e, D_flat]
  have hDc := D_count (w.take i)
  rw [hc, List.length_take, min_eq_left h1.le, Nat.cast_sub hn] at hDc
  have key : (n : ℝ) * ((5 + Real.sqrt 13) / 2) - a n = D (w.take i) + lam := by
    rw [hDc, ha]
    unfold lam
    push_cast
    ring
  rw [key, hD]
  obtain ⟨l, u⟩ := bounds (2 * Nat.log 2 n + 4) j
  have g1 := lam_gt
  have g2 := lam_lt
  have g3 := lam_sq
  have p : 0 ≤ lam - 3 := by linarith
  have q1 := mul_le_mul_of_nonneg_left l p
  have q2 := mul_le_mul_of_nonneg_left u p
  constructor
  · nlinarith
  · nlinarith
