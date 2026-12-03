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
import Blackdrome.Statements.OEIS_A284015_1

namespace OeisA284015Sol
open OeisA284015

noncomputable def cc : ℝ := (-1 + Real.sqrt 17) / 2

lemma cc_bounds : 1.5615 < cc ∧ cc < 1.5616 := by
  have h1 : (4.123:ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 17 < 4.1232 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold cc; constructor <;> linarith

lemma cc_sq : cc ^ 2 = 4 - cc := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  unfold cc; nlinarith

noncomputable def D (q : List ℕ) : ℝ := cc * (q.count 1 : ℝ) - q.length

lemma D_append (a b : List ℕ) : D (a ++ b) = D a + D b := by
  unfold D; simp [List.count_append]; ring

lemma D_flat (q : List ℕ) (hq : ∀ a ∈ q, a ≤ 1) :
    D (q.flatMap sigma) = (1 - cc) * D q := by
  induction q with
  | nil => simp [D]
  | cons a q ih =>
    rw [List.flatMap_cons, D_append, ih (fun b hb => hq b (List.mem_cons_of_mem _ hb)),
      show a :: q = [a] ++ q from rfl, D_append]
    have ha := hq a List.mem_cons_self
    have h2 := cc_sq
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp [D, sigma]; first | ring1 | linear_combination h2 | linear_combination (-1) * h2
    · simp [D, sigma]; first | ring1 | linear_combination h2 | linear_combination (-1) * h2

lemma w_le (K : ℕ) : ∀ a ∈ w K, a ≤ 1 := by
  induction K with
  | zero => simp [w]
  | succ K ih =>
    intro a ha
    simp only [w, List.mem_flatMap] at ha
    obtain ⟨b, _, hb⟩ := ha
    unfold sigma at hb
    split_ifs at hb <;> simp at hb <;> omega

lemma take_flat (l : List ℕ) : ∀ i, ∃ k s, (l.flatMap sigma).take i = (l.take k).flatMap sigma ++ s ∧
    (s = [] ∨ s = [1] ∨ s = [1,0] ∨ s = [1,0,1] ∨ s = [1,0,1,0]) := by
  induction l with
  | nil => intro i; exact ⟨0, [], by simp⟩
  | cons a l ih =>
    intro i
    rw [List.flatMap_cons, List.take_append]
    by_cases hi : i < (sigma a).length
    · refine ⟨0, (sigma a).take i, ?_, ?_⟩
      · have : i - (sigma a).length = 0 := by omega
        simp [this]
      · unfold sigma at hi ⊢
        split_ifs at hi ⊢ with h
        · simp at hi; subst hi; simp
        · simp at hi; interval_cases i <;> simp
    · obtain ⟨k, s, hk, hs⟩ := ih (i - (sigma a).length)
      refine ⟨k+1, s, ?_, hs⟩
      rw [List.take_of_length_le (by omega), hk]
      simp

lemma inv (K : ℕ) : ∀ i, -1.8 ≤ D ((w K).take i) ∧ D ((w K).take i) ≤ 1.6 := by
  obtain ⟨h1, h2⟩ := cc_bounds
  induction K with
  | zero =>
    intro i
    rcases i with _ | i
    · simp [D]; norm_num
    · simp [w, D]; constructor <;> linarith
  | succ K ih =>
    intro i
    obtain ⟨k, s, hk, hs⟩ := take_flat (w K) i
    simp only [w]
    rw [hk, D_append, D_flat _ (fun a ha => w_le K a (List.mem_of_mem_take ha))]
    obtain ⟨l1, l2⟩ := ih k
    generalize D ((w K).take k) = x at l1 l2 ⊢
    rcases hs with rfl|rfl|rfl|rfl|rfl <;> simp [D] <;> constructor <;> nlinarith

lemma inv1 (K i : ℕ) (q : List ℕ) (h : (w (K+1)).take i = q ++ [1]) :
    -1 < D ((w (K+1)).take i) ∧ D ((w (K+1)).take i) < 2 := by
  obtain ⟨h1, h2⟩ := cc_bounds
  obtain ⟨k, s, hk, hs⟩ := take_flat (w K) i
  simp only [w] at h ⊢
  rw [hk] at h ⊢
  rw [D_append, D_flat _ (fun a ha => w_le K a (List.mem_of_mem_take ha))]
  obtain ⟨l1, l2⟩ := inv K k
  generalize D ((w K).take k) = x at l1 l2 ⊢
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · simp [D]; constructor <;> nlinarith
  · simp [D]; constructor <;> nlinarith
  · exfalso; have := congrArg List.getLast? h; simp at this
  · simp [D]; constructor <;> nlinarith
  · exfalso; have := congrArg List.getLast? h; simp at this

lemma w_prefix (K : ℕ) : w K <+: w (K+1) := by
  induction K with
  | zero => simp [w, sigma]
  | succ K ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.flatMap sigma, ?_⟩
    show (w K).flatMap sigma ++ r.flatMap sigma = (w (K+1)).flatMap sigma
    rw [← hr, List.flatMap_append]

lemma w_prefix' (K K' : ℕ) (h : K ≤ K') : w K <+: w K' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (w_prefix _)

lemma count_flat (q : List ℕ) : 2 * q.count 1 ≤ (q.flatMap sigma).count 1 := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.flatMap_cons, List.count_append, List.count_cons]
    have : 2 * (if (a == 1) = true then 1 else 0) ≤ (sigma a).count 1 := by
      unfold sigma; split_ifs <;> simp_all
    split_ifs at this ⊢ <;> omega

lemma len_w (K : ℕ) : 2 ^ K ≤ (w K).count 1 := by
  induction K with
  | zero => simp [w]
  | succ K ih =>
    have := count_flat (w K)
    simp only [w]
    rw [pow_succ]; omega

lemma t_eq (K m : ℕ) (hm : m < (w K).length) : t m = (w K)[m] := by
  have hK0 : m < (w (Nat.log 2 m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m)
      (le_trans (len_w _) List.count_le_length)
  unfold t
  rw [List.getD_eq_getElem _ _ hK0]
  rcases le_total (Nat.log 2 m + 1) K with h | h
  · exact (w_prefix' _ _ h).getElem hK0
  · exact ((w_prefix' _ _ h).getElem hm).symm

lemma count_eq (K : ℕ) : ∀ i ≤ (w K).length,
    Nat.count (fun m => t m = 1) i = ((w K).take i).count 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Nat.count_succ, ih (by omega), List.take_succ, List.count_append,
      List.getElem?_eq_getElem (by omega), t_eq K i (by omega)]
    simp [List.count_singleton]

end OeisA284015Sol

open OeisA284015 OeisA284015Sol in
theorem solution : type_of% @_root_.OeisA284015.a_approx := by
  intro n hn
  have hfin : ∀ hf : (setOf (fun m => t m = 1)).Finite, n - 1 < hf.toFinset.card := by
    intro hf
    have h1 := (count_eq n _ le_rfl).symm
    rw [List.take_length] at h1
    have h2 := len_w n
    have h3 : Nat.count (fun m => t m = 1) (w n).length ≤ hf.toFinset.card := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro x; simp; intro _ h; exact h
    have := Nat.lt_two_pow_self (n := n)
    omega
  have hmem := Nat.nth_mem _ hfin
  have hcnt := Nat.count_nth hfin
  have ha : a n = Nat.nth (fun m => t m = 1) (n-1) + 1 := rfl
  generalize Nat.nth (fun m => t m = 1) (n-1) = P at hmem hcnt ha
  have hlen : P < (w (Nat.log 2 P + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) P)
      (le_trans (len_w _) List.count_le_length)
  have hc := count_eq (Nat.log 2 P + 1) (P+1) (by omega)
  rw [Nat.count_succ, hcnt] at hc
  simp [hmem] at hc
  have htake : (w (Nat.log 2 P + 1)).take (P+1) = (w (Nat.log 2 P + 1)).take P ++ [1] := by
    rw [List.take_succ, List.getElem?_eq_getElem hlen, ← t_eq _ _ hlen, hmem]; rfl
  obtain ⟨l1, l2⟩ := inv1 (Nat.log 2 P) (P+1) _ htake
  unfold D at l1 l2
  rw [← hc, List.length_take, min_eq_left (by omega)] at l1 l2
  rw [ha]
  have hn' : ((n - 1 + 1 : ℕ) : ℝ) = n := by congr 1; omega
  rw [hn'] at l1 l2
  unfold cc at l1 l2
  push_cast at l1 l2 ⊢
  constructor <;> linarith
