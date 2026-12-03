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
import Blackdrome.Statements.OEIS_A285669_1

open OeisA285669

namespace BdrSol

noncomputable def lam : ℝ := (3 + Real.sqrt 17) / 2
noncomputable def mu : ℝ := (3 - Real.sqrt 17) / 2

noncomputable def val (c : ℕ) : ℝ := if c = 0 then lam else -1

def B (c : ℕ) (x : ℝ) : Prop :=
  if c = 0 then -4 ≤ x ∧ x ≤ 0 else -(28/10) ≤ x ∧ x ≤ 315/100

def Q : ℝ → List ℕ → Prop
  | _, [] => True
  | x, c :: u => B c x ∧ Q (x + val c) u

lemma s_bounds : (41231/10000 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 41232/10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma mu_lam : mu * lam = -2 := by
  have h : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  unfold mu lam
  linear_combination (-1/4 : ℝ) * h

lemma mu_add : mu + lam = 3 := by unfold mu lam; ring

lemma mu_bounds : -(5616/10000 : ℝ) ≤ mu ∧ mu ≤ -(5615/10000) := by
  obtain ⟨h1, h2⟩ := s_bounds
  unfold mu; constructor <;> linarith

lemma lam_bounds : (35615/10000 : ℝ) ≤ lam ∧ lam ≤ 35616/10000 := by
  obtain ⟨h1, h2⟩ := s_bounds
  unfold lam; constructor <;> linarith

lemma mul_range (x lo hi : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    -(5616/10000) * hi ≤ mu * x ∧ mu * x ≤ -(5616/10000) * lo := by
  obtain ⟨m1, m2⟩ := mu_bounds
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right m1 hhi,
      mul_le_mul_of_nonpos_left h2 (show mu ≤ 0 by linarith)]
  · nlinarith [mul_le_mul_of_nonpos_right m1 hlo,
      mul_le_mul_of_nonpos_left h1 (show mu ≤ 0 by linarith)]

lemma step (u : List ℕ) : ∀ x, Q x u → Q (mu * x) (u.flatMap sigma) := by
  induction u with
  | nil => intro x _; simp [Q]
  | cons c u ih =>
    intro x h
    obtain ⟨hb, hq⟩ := h
    have hrec := ih _ hq
    obtain ⟨l1, l2⟩ := lam_bounds
    by_cases hc : c = 0
    · subst hc
      simp only [B, if_true] at hb
      have e : mu * (x + val 0) = mu * x + -1 + -1 := by
        simp only [val, if_true]
        linear_combination mu_lam
      rw [e] at hrec
      obtain ⟨r1, r2⟩ := mul_range x (-4) 0 hb.1 hb.2 (by norm_num) (by norm_num)
      have hs : sigma 0 = [1, 1] := rfl
      rw [List.flatMap_cons, hs]
      simp only [List.cons_append, List.nil_append, Q, val, B, one_ne_zero, if_false]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hrec⟩ <;> linarith
    · simp only [B, if_neg hc] at hb
      have e : mu * (x + val c) = mu * x + -1 + -1 + lam + -1 := by
        simp only [val, if_neg hc]
        linear_combination (-1 : ℝ) * mu_add
      rw [e] at hrec
      obtain ⟨r1, r2⟩ := mul_range x _ _ hb.1 hb.2 (by norm_num) (by norm_num)
      have hs : sigma c = [1, 1, 0, 1] := by simp [sigma, hc]
      rw [List.flatMap_cons, hs]
      simp only [List.cons_append, List.nil_append, Q, val, B, one_ne_zero, if_false, if_true]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hrec⟩ <;> linarith

lemma Qw : ∀ k, Q 0 (w k) := by
  intro k
  induction k with
  | zero =>
    simp only [w, Q, B, one_ne_zero, if_false, and_true]
    norm_num
  | succ k ih =>
    have h := step _ _ (step _ _ ih)
    simpa [w] using h

lemma extract (u : List ℕ) : ∀ x, Q x u → ∀ i, i < u.length →
    B (u.getD i 0) (x + ((u.take i).map val).sum) := by
  induction u with
  | nil => intro x _ i hi; simp at hi
  | cons c u ih =>
    intro x h i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih _ h.2 i (by simpa using hi)
      simpa [add_assoc] using this

lemma flat_prefix {u v : List ℕ} (h : u <+: v) (f : ℕ → List ℕ) :
    u.flatMap f <+: v.flatMap f := by
  obtain ⟨s, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

lemma w_prefix_succ : ∀ k, w k <+: w (k+1) := by
  intro k
  induction k with
  | zero => exact ⟨[1,0,1,1,1,0,1,1,1,1,1,0,1].take ((w 1).length - 1), by decide⟩
  | succ k ih => exact flat_prefix (flat_prefix ih _) _

lemma w_prefix {k j : ℕ} (h : k ≤ j) : w k <+: w j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (w_prefix_succ _)

lemma len_sigma (u : List ℕ) : 2 * u.length ≤ (u.flatMap sigma).length := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have : 2 ≤ (sigma c).length := by
      unfold sigma; split <;> simp
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

lemma len_w : ∀ k, 2^k ≤ (w k).length := by
  intro k
  induction k with
  | zero => simp [w]
  | succ k ih =>
    have h1 := len_sigma (w k)
    have h2 := len_sigma ((w k).flatMap sigma)
    simp only [w, pow_succ]
    omega

lemma prefix_getD {u v : List ℕ} (h : u <+: v) (i : ℕ) (hi : i < u.length) :
    u.getD i 0 = v.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma t_eq (k i : ℕ) (hi : i < (w k).length) : t i = (w k).getD i 0 := by
  have h1 : i < (w (Nat.log 2 i + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) i) (len_w _)
  unfold t
  rw [prefix_getD (w_prefix (le_max_left (Nat.log 2 i + 1) k)) i h1,
    prefix_getD (w_prefix (le_max_right (Nat.log 2 i + 1) k)) i hi]

lemma sum_take (k : ℕ) : ∀ i, i ≤ (w k).length →
    (((w k).take i).map val).sum = (lam + 1) * (Nat.count (fun m => t m = 0) i : ℝ) - i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hlt : i < (w k).length := by omega
    have ht := t_eq k i hlt
    rw [List.getD_eq_getElem _ _ hlt] at ht
    rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append,
      ih (by omega), Nat.count_succ, ← ht]
    by_cases h0 : t i = 0
    · simp [val, h0]; ring
    · simp [val, h0]; ring

lemma main (i : ℕ) : B (t i) ((lam + 1) * (Nat.count (fun m => t m = 0) i : ℝ) - i) := by
  have hlt : i < (w (i+1)).length :=
    lt_of_lt_of_le (lt_trans (Nat.lt_succ_self i) Nat.lt_two_pow_self) (len_w _)
  have h := extract _ _ (Qw (i+1)) i hlt
  rw [zero_add, sum_take _ _ hlt.le, ← t_eq _ _ hlt] at h
  exact h

lemma lower (i : ℕ) : -4 ≤ (lam + 1) * (Nat.count (fun m => t m = 0) i : ℝ) - i := by
  have h := main i
  unfold B at h
  split at h
  · exact h.1
  · linarith [h.1]

lemma inf : (setOf (fun m => t m = 0)).Infinite := by
  intro hf
  set N := hf.toFinset.card with hN
  have hc : ∀ i, Nat.count (fun m => t m = 0) i ≤ N := by
    intro i
    exact Nat.count_le_card hf i
  have h := lower (5 * N + 5)
  have h2 : (Nat.count (fun m => t m = 0) (5*N+5) : ℝ) ≤ N := by exact_mod_cast hc _
  obtain ⟨l1, l2⟩ := lam_bounds
  have h3 : (lam + 1) * (Nat.count (fun m => t m = 0) (5*N+5) : ℝ) ≤ (46/10) * N :=
    mul_le_mul (by linarith) h2 (Nat.cast_nonneg _) (by norm_num)
  push_cast at h
  have : (0:ℝ) ≤ N := Nat.cast_nonneg _
  linarith

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA285669.a_approx := by
  intro n hn
  have hm : t (Nat.nth (fun m => t m = 0) (n-1)) = 0 := Nat.nth_mem_of_infinite inf _
  have hc := Nat.count_nth_of_infinite (p := fun m => t m = 0) inf (n-1)
  have h := main (Nat.nth (fun m => t m = 0) (n-1))
  rw [hc, hm] at h
  simp only [B, if_true] at h
  obtain ⟨l1, l2⟩ := lam_bounds
  have hr : Real.sqrt 17 / 2 + 5/2 = lam + 1 := by unfold lam; ring
  rw [hr]
  unfold a
  rw [Nat.cast_sub hn] at h
  push_cast at h ⊢
  constructor <;> nlinarith [h.1, h.2]
