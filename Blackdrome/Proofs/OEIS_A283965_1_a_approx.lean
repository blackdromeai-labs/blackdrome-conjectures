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
import Blackdrome.Statements.OEIS_A283965_1

namespace BdrA283965

open OeisA283965

noncomputable def D (l : List ℕ) : ℝ := (l.length : ℝ) - Real.sqrt 3 * (l.count 1 : ℝ)

lemma D_append (a b : List ℕ) : D (a ++ b) = D a + D b := by
  simp only [D, List.length_append, List.count_append]; push_cast; ring

lemma D_nil : D [] = 0 := by simp [D]

def Bin (l : List ℕ) : Prop := ∀ c ∈ l, c = 0 ∨ c = 1

lemma s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3gt : 1 < Real.sqrt 3 := by
  rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
lemma s3lt : Real.sqrt 3 < 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma D_sigma (c : ℕ) (hc : c = 0 ∨ c = 1) :
    D (sigma c) = -(Real.sqrt 3 - 1) * D [c] := by
  have := s3
  rcases hc with rfl | rfl
  · simp [sigma, D]
  · simp [sigma, D]; norm_num; nlinarith

lemma key (l : List ℕ) (hl : Bin l) (d : ℝ)
    (h : ∀ j, -2 < d + D (l.take j) ∧ d + D (l.take j) < Real.sqrt 3) :
    ∀ L, -2 < -(Real.sqrt 3 - 1) * d + D ((l.flatMap sigma).take L) ∧
      -(Real.sqrt 3 - 1) * d + D ((l.flatMap sigma).take L) < Real.sqrt 3 := by
  have e2 := s3; have e3 := s3gt; have e4 := s3lt
  induction l generalizing d with
  | nil =>
    intro L
    have := h 0
    simp [D_nil] at this ⊢
    constructor <;> nlinarith [mul_pos (sub_pos.2 e3) (show (0:ℝ) < d + 2 by linarith),
      mul_pos (sub_pos.2 e3) (show (0:ℝ) < Real.sqrt 3 - d by linarith)]
  | cons c l ih =>
    intro L
    have h0 := h 0
    simp only [List.take_zero, D_nil, add_zero] at h0
    have hc : c = 0 ∨ c = 1 := hl c (by simp)
    have hl' : Bin l := fun x hx => hl x (by simp [hx])
    have p1 := mul_pos (sub_pos.2 e3) (show (0:ℝ) < d + 2 by linarith)
    have p2 := mul_pos (sub_pos.2 e3) (show (0:ℝ) < Real.sqrt 3 - d by linarith)
    rw [List.flatMap_cons, List.take_append]
    by_cases hL : L < (sigma c).length
    · rw [show L - (sigma c).length = 0 by omega, List.take_zero, List.append_nil]
      rcases hc with rfl | rfl
      · simp [sigma] at hL
        subst hL
        simp [D_nil]
        constructor <;> nlinarith
      · simp [sigma] at hL
        interval_cases L <;> simp [sigma, D] <;> norm_num <;> constructor <;> nlinarith
    · rw [List.take_of_length_le (by omega), D_append, D_sigma c hc]
      have := ih hl' (d + D [c]) (fun j => by
        have := h (j + 1)
        rw [List.take_succ_cons, show c :: l.take j = [c] ++ l.take j from rfl, D_append] at this
        constructor <;> linarith [this.1, this.2]) (L - (sigma c).length)
      constructor <;> nlinarith [this.1, this.2]

lemma bin_w (k : ℕ) : Bin (w k) := by
  induction k with
  | zero => intro c hc; simp [w] at hc; simp [hc]
  | succ k ih =>
    intro c hc
    simp only [w, List.mem_flatMap] at hc
    obtain ⟨x, -, hx⟩ := hc
    unfold sigma at hx
    split_ifs at hx <;> simp at hx <;> omega

lemma bound_w (k : ℕ) : ∀ j, -2 < D ((w k).take j) ∧ D ((w k).take j) < Real.sqrt 3 := by
  have e2 := s3; have e3 := s3gt; have e4 := s3lt
  induction k with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [w, D_nil]
    · simp [w, D]; constructor <;> linarith
  | succ k ih =>
    intro j
    have := key (w k) (bin_w k) 0 (fun j => by simpa using ih j) j
    simpa [w] using this

lemma count_flatMap (l : List ℕ) (hl : Bin l) :
    (l.flatMap sigma).count 1 = l.length + l.count 1 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : c = 0 ∨ c = 1 := hl c (by simp)
    rw [List.flatMap_cons, List.count_append, ih (fun x hx => hl x (by simp [hx]))]
    rcases hc with rfl | rfl <;> simp [sigma] <;> omega

lemma ones_w (k : ℕ) : 2 ^ k ≤ (w k).count 1 := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    simp only [w]
    rw [count_flatMap _ (bin_w k), pow_succ]
    have := List.count_le_length (a := 1) (l := w k)
    omega

lemma len_w (k : ℕ) : 2 ^ k ≤ (w k).length :=
  (ones_w k).trans (List.count_le_length)

lemma prefix_w (k : ℕ) : w k <+: w (k + 1) := by
  induction k with
  | zero => simp [w, sigma]
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    show (w k).flatMap sigma <+: (w (k+1)).flatMap sigma
    rw [← hr, List.flatMap_append]
    exact List.prefix_append _ _

lemma prefix_w' (k K : ℕ) (h : k ≤ K) : w k <+: w K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (prefix_w K)

lemma t_eq (m K : ℕ) (hK : m < K) (hm : m < (w K).length) :
    t m = (w K)[m] := by
  have h1 : m < (w (Nat.log 2 m + 1)).length :=
    (Nat.lt_pow_succ_log_self (by norm_num) m).trans_le (len_w _)
  have hle : Nat.log 2 m + 1 ≤ K := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp; omega
    · have := Nat.log_lt_self 2 (Nat.pos_iff_ne_zero.1 hpos); omega
  unfold t
  rw [List.getD_eq_getElem _ _ h1]
  exact (prefix_w' _ _ hle).getElem h1

lemma count_eq (K : ℕ) : ∀ v, v < K → v < (w K).length →
    Nat.count (fun m => t m = 1) v = ((w K).take v).count 1 := by
  intro v
  induction v with
  | zero => intros; simp
  | succ v ih =>
    intro h1 h2
    rw [Nat.count_succ, ih (by omega) (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega), List.count_append, t_eq v K (by omega) (by omega)]
    simp [List.count_singleton]

lemma D_take (K v : ℕ) (h1 : v < K) (h2 : v < (w K).length) :
    D ((w K).take v) = (v : ℝ) - Real.sqrt 3 * (Nat.count (fun m => t m = 1) v : ℝ) := by
  rw [count_eq K v h1 h2]; simp [D]; omega

lemma big (K : ℕ) : K < (w K).length :=
  (Nat.lt_two_pow_self).trans_le (len_w K)

lemma inf : (setOf (fun m => t m = 1)).Infinite := by
  intro hf
  have e3 := s3lt
  set C := hf.toFinset.card
  have hc := Nat.count_le_card hf (2 * C + 5)
  have hb := (bound_w (2 * C + 6) (2 * C + 5)).2
  rw [D_take _ _ (by omega) ((Nat.lt_succ_self _).trans (big _))] at hb
  have : (Nat.count (fun m => t m = 1) (2 * C + 5) : ℝ) ≤ C := by exact_mod_cast hc
  have h0 : (0:ℝ) ≤ Nat.count (fun m => t m = 1) (2 * C + 5) := by positivity
  push_cast at hb
  nlinarith [mul_le_mul_of_nonneg_right e3.le h0]

end BdrA283965

open BdrA283965 in
theorem solution : type_of% @_root_.OeisA283965.a_approx := by
  intro n hn
  have e3 := s3gt
  set v := Nat.nth (fun m => OeisA283965.t m = 1) (n - 1) with hv
  have hp : OeisA283965.t v = 1 := Nat.nth_mem_of_infinite inf (n - 1)
  have hc : Nat.count (fun m => OeisA283965.t m = 1) v = n - 1 := Nat.count_nth_of_infinite inf _
  have hc1 : Nat.count (fun m => OeisA283965.t m = 1) (v + 1) = n := by
    rw [Nat.count_succ, hc]; simp [hp]; omega
  have hK : v + 1 < v + 2 := by omega
  have hb1 := (bound_w (v + 2) (v + 1)).1
  rw [D_take _ _ hK (hK.trans (big _)), hc1] at hb1
  have hb2 := (bound_w (v + 2) v).2
  rw [D_take _ _ (by omega) ((show v < v + 2 by omega).trans (big _)), hc] at hb2
  have ha : (OeisA283965.a n : ℝ) = v + 1 := by simp [OeisA283965.a, hv]
  rw [ha]
  have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [this] at hb2
  push_cast at hb1
  constructor <;> nlinarith
