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
import Blackdrome.Statements.OEIS_A284365_1

namespace OeisA284365Sol

open OeisA284365

def S (l : List ℕ) : List ℕ := l.flatMap sigma

def F (i : ℕ) (l : List ℕ) : List ℕ := S^[i] l

lemma S_append (a b : List ℕ) : S (a ++ b) = S a ++ S b := by
  simp [S, List.flatMap_append]

lemma F_append (i : ℕ) : ∀ a b : List ℕ, F i (a ++ b) = F i a ++ F i b := by
  induction i with
  | zero => intro a b; rfl
  | succ i ih =>
    intro a b
    simp only [F, Function.iterate_succ_apply] at *
    rw [S_append, ih]

lemma F_nil (i : ℕ) : F i [] = [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [F, Function.iterate_succ_apply] at *
    have : S [] = [] := rfl
    rw [this, ih]

lemma F_flatMap (i : ℕ) (l : List ℕ) : F i l = l.flatMap (fun c => F i [c]) := by
  induction l with
  | nil => simp [F_nil]
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, F_append, ih]
    simp

lemma F_succ_single (i c : ℕ) : F (i + 1) [c] = F i (sigma c) := by
  simp only [F, Function.iterate_succ_apply]
  congr 1
  simp [S]

lemma w_eq (k : ℕ) : w k = F (2 * k) [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [F, Function.iterate_succ_apply'] at *
    rw [← ih]
    rfl

lemma w_prefix_succ (k : ℕ) : w k <+: w (k + 1) := by
  rw [w_eq, w_eq, show 2 * (k + 1) = 2 * k + 2 by ring]
  have h2 : F (2 * k + 2) [1] = F (2 * k) (F 2 [1]) := by
    simp only [F]
    rw [Function.iterate_add_apply]
  have h3 : F 2 [1] = [1] ++ (F 2 [1]).tail := by decide
  rw [h2, h3, F_append]
  exact List.prefix_append _ _

lemma w_mono {i j : ℕ} (h : i ≤ j) : w i <+: w j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (w_prefix_succ j)

lemma len_S2 (l : List ℕ) : 2 * l.length ≤ (S (S l)).length := by
  induction l with
  | nil => simp [S]
  | cons c l ih =>
    rw [show c :: l = [c] ++ l from rfl, S_append, S_append, List.length_append,
      List.length_append]
    have : 2 ≤ (S (S [c])).length := by
      by_cases hc : c = 0
      · subst hc; decide
      · simp [S, sigma, hc]
    simp only [List.length_cons, List.length_nil] at *
    omega

lemma w_succ (k : ℕ) : w (k + 1) = S (S (w k)) := rfl

lemma len_w (k : ℕ) : 2 ^ k ≤ (w k).length := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    rw [w_succ, pow_succ]
    have := len_S2 (w k)
    omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {m : ℕ} (hm : m < l₁.length) :
    l₁.getD m 0 = l₂.getD m 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hm]

lemma t_eq (K m : ℕ) (hm : m < (w K).length) : t m = (w K).getD m 0 := by
  unfold t
  have hj : m < (w (Nat.log 2 m + 1)).length :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) m) (len_w _)
  rcases le_total (Nat.log 2 m + 1) K with h | h
  · exact getD_prefix (w_mono h) hj
  · exact (getD_prefix (w_mono h) hm).symm

lemma count_eq (K : ℕ) : ∀ v, v ≤ (w K).length →
    Nat.count (fun m => t m = 0) v = ((w K).take v).count 0 := by
  intro v
  induction v with
  | zero => intro _; simp
  | succ v ih =>
    intro hv
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append]
    have hlt : v < (w K).length := by omega
    rw [List.getElem?_eq_getElem hlt, t_eq K v hlt, List.getD_eq_getElem _ _ hlt]
    simp [List.count_singleton]

def len : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i + 1, c => if c = 0 then len i 1 else 3 * len i 0 + 3 * len i 1

def zc : ℕ → ℕ → ℕ
  | 0, c => if c = 0 then 1 else 0
  | i + 1, c => if c = 0 then zc i 1 else 3 * zc i 0 + 3 * zc i 1

def pcList (f : ℕ → ℕ → ℕ) (lenf zf : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: l, v => if v ≤ lenf c then f c v else zf c + pcList f lenf zf l (v - lenf c)

def pc1 : ℕ → ℕ → ℕ → ℕ
  | 0, c, v => if v = 0 then 0 else if c = 0 then 1 else 0
  | i + 1, c, v => pcList (pc1 i) (len i) (zc i) (sigma c) v

lemma len_eq (i : ℕ) : ∀ c, len i c = (F i [c]).length := by
  induction i with
  | zero => intro c; rfl
  | succ i ih =>
    intro c
    rw [F_succ_single]
    by_cases hc : c = 0
    · simp [len, hc, sigma, ih]
    · simp only [len, hc, sigma, if_false]
      rw [F_flatMap]
      simp [ih]
      omega

lemma zc_eq (i : ℕ) : ∀ c, zc i c = (F i [c]).count 0 := by
  induction i with
  | zero =>
    intro c
    by_cases hc : c = 0
    · subst hc; rfl
    · simp [zc, hc, F]
  | succ i ih =>
    intro c
    rw [F_succ_single]
    by_cases hc : c = 0
    · simp [zc, hc, sigma, ih]
    · simp only [zc, hc, sigma, if_false]
      rw [F_flatMap]
      simp [ih, List.count_append]
      omega

lemma pcList_eq (f : ℕ → ℕ → ℕ) (lenf zf : ℕ → ℕ) (G : ℕ → List ℕ)
    (hf : ∀ c v, f c v = ((G c).take v).count 0) (hl : ∀ c, lenf c = (G c).length)
    (hz : ∀ c, zf c = (G c).count 0) :
    ∀ (l : List ℕ) (v : ℕ), pcList f lenf zf l v = ((l.flatMap G).take v).count 0 := by
  intro l
  induction l with
  | nil => intro v; simp [pcList]
  | cons c l ih =>
    intro v
    rw [pcList, List.flatMap_cons, List.take_append, List.count_append]
    split_ifs with h
    · rw [hf, show v - (G c).length = 0 by rw [← hl]; omega]
      simp
    · have hle : (G c).length ≤ v := by rw [← hl]; omega
      rw [List.take_of_length_le hle, ih, hz, hl]

lemma pc1_eq (i : ℕ) : ∀ c v, pc1 i c v = ((F i [c]).take v).count 0 := by
  induction i with
  | zero =>
    intro c v
    rcases v with _ | v
    · simp [pc1]
    · by_cases hc : c = 0
      · subst hc; simp [pc1, F]
      · simp [pc1, F, hc]
  | succ i ih =>
    intro c v
    rw [pc1, pcList_eq (pc1 i) (len i) (zc i) (fun d => F i [d]) ih (len_eq i) (zc_eq i),
      F_succ_single, F_flatMap i (sigma c)]

lemma big_len : 20222898 ≤ len 14 1 := by decide +kernel

lemma big_count : pc1 14 1 20222898 = 8933313 := by decide +kernel

lemma count_big : Nat.count (fun m => t m = 0) 20222898 = 8933313 := by
  have hl : 20222898 ≤ (w 7).length := by
    rw [w_eq]; rw [← len_eq]; exact big_len
  rw [count_eq 7 _ hl, w_eq, ← pc1_eq]
  exact big_count

lemma a_big : a 8933313 ≤ 20222898 := by
  unfold a
  have : Nat.nth (fun m => t m = 0) (8933313 - 1) < 20222898 := by
    apply Nat.nth_lt_of_lt_count
    rw [count_big]; norm_num
  omega

end OeisA284365Sol

open OeisA284365Sol in
theorem solution : ¬ (type_of% @_root_.OeisA284365.a_approx) := by
  intro h
  have h1 := (h 8933313 (by norm_num)).2
  have ha : ((OeisA284365.a 8933313 : ℕ) : ℝ) ≤ 20222898 := by exact_mod_cast a_big
  have hs : (40937583 / 8933313 : ℝ) < Real.sqrt 21 := by
    rw [Real.lt_sqrt (by positivity)]
    norm_num
  push_cast at h1
  linarith
