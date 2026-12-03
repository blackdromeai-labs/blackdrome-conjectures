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
import Blackdrome.Statements.OEIS_A284753_1

namespace OeisA284753Sol
open OeisA284753

def u : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (u k).flatMap sigma

lemma w_eq (k : ℕ) : w k = u (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k+1) = 2*k + 1 + 1 by ring]
    simp only [w, u, ih]

lemma sigma_len_pos (c : ℕ) : 2 ≤ (sigma c).length := by
  unfold sigma; split <;> simp

lemma len_flatMap_ge (L : List ℕ) : 2 * L.length ≤ (L.flatMap sigma).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := sigma_len_pos x
    omega

lemma u_len (k : ℕ) : 2 ^ k ≤ (u k).length := by
  induction k with
  | zero => simp [u]
  | succ k ih =>
    have := len_flatMap_ge (u k)
    simp only [u, pow_succ]
    omega

lemma flatMap_prefix {L L' : List ℕ} (h : L <+: L') : L.flatMap sigma <+: L'.flatMap sigma := by
  obtain ⟨R, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

lemma u_prefix_succ (k : ℕ) : u k <+: u (k+1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih => exact flatMap_prefix ih

lemma u_prefix {k k' : ℕ} (h : k ≤ k') : u k <+: u k' := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (u_prefix_succ _)

lemma prefix_getD {L L' : List ℕ} (h : L <+: L') {m : ℕ} (hm : m < L.length) :
    L.getD m 0 = L'.getD m 0 := by
  obtain ⟨R, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

lemma u_getD (k k' m : ℕ) (hk : m < (u k).length) (hk' : m < (u k').length) :
    (u k).getD m 0 = (u k').getD m 0 := by
  rcases le_total k k' with h | h
  · exact prefix_getD (u_prefix h) hk
  · exact (prefix_getD (u_prefix h) hk').symm

lemma t_eq (K m : ℕ) (hm : m < (u K).length) : t m = (u K).getD m 0 := by
  unfold t
  rw [w_eq]
  apply u_getD _ _ _ _ hm
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have h2 := u_len (2 * (Nat.log 2 m + 1))
  have h3 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ (2 * (Nat.log 2 m + 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma mem01 (k : ℕ) : ∀ x ∈ u k, x = 0 ∨ x = 1 := by
  induction k with
  | zero => intro x hx; simp [u] at hx; omega
  | succ k ih =>
    intro x hx
    simp only [u, List.mem_flatMap] at hx
    obtain ⟨y, _, hy⟩ := hx
    unfold sigma at hy
    split at hy <;> simp at hy <;> omega

lemma lt_len (m : ℕ) : m < (u m).length :=
  lt_of_lt_of_le (Nat.lt_two_pow_self) (u_len m)

lemma t01 (m : ℕ) : t m = 0 ∨ t m = 1 := by
  rw [t_eq m m (lt_len m), List.getD_eq_getElem _ _ (lt_len m)]
  exact mem01 m _ (List.getElem_mem _)

lemma flatMap_getD (L : List ℕ) (n j : ℕ) (hn : n < L.length) (hj : j < (sigma L[n]).length) :
    (L.flatMap sigma).getD (((L.take n).flatMap sigma).length + j) 0 = (sigma L[n]).getD j 0 := by
  conv_lhs => rw [← List.take_append_drop n L]
  rw [List.drop_eq_getElem_cons hn, List.flatMap_append, List.flatMap_cons]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, List.getElem?_append_left hj]

lemma blockStart_succ (L : List ℕ) (n : ℕ) (hn : n < L.length) :
    ((L.take (n+1)).flatMap sigma).length
      = ((L.take n).flatMap sigma).length + (sigma L[n]).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, List.flatMap_append, List.length_append]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]

def C (n : ℕ) : ℕ := Nat.count (fun m => t m = 1) n
def S (n : ℕ) : ℕ := 2 * n + 2 * C n

lemma S_succ (n : ℕ) : S (n+1) = S n + (sigma (t n)).length := by
  rcases t01 n with h | h <;> simp [S, C, Nat.count_succ, h, sigma] <;> ring

lemma blockStart_eq (K : ℕ) : ∀ n, n ≤ (u K).length →
    (((u K).take n).flatMap sigma).length = S n := by
  intro n
  induction n with
  | zero => intro _; simp [S, C]
  | succ n ih =>
    intro hn
    rw [blockStart_succ _ _ (by omega), ih (by omega), S_succ]
    congr 3
    rw [t_eq K n (by omega), List.getD_eq_getElem _ _ (by omega)]

lemma block (n j : ℕ) (hj : j < (sigma (t n)).length) :
    t (S n + j) = (sigma (t n)).getD j 0 := by
  have hn := lt_len n
  have hL : (u n)[n] = t n := by
    rw [t_eq n n hn, List.getD_eq_getElem _ _ hn]
  have hb := blockStart_eq n n hn.le
  have hb1 := blockStart_eq n (n+1) hn
  have hle : (((u n).take (n+1)).flatMap sigma).length ≤ ((u n).flatMap sigma).length :=
    (flatMap_prefix (List.take_prefix _ _)).length_le
  rw [S_succ] at hb1
  have hlt : S n + j < (u (n+1)).length := by
    show S n + j < ((u n).flatMap sigma).length
    omega
  rw [t_eq (n+1) _ hlt]
  show ((u n).flatMap sigma).getD (S n + j) 0 = _
  rw [← hb, flatMap_getD (u n) n j hn (by rw [hL]; exact hj), hL]

lemma t_zero : t 0 = 0 := by decide +kernel

lemma block_vals0 (n : ℕ) (h : t n = 0) : t (S n) = 0 ∧ t (S n + 1) = 1 := by
  have h0 := block n 0 (by simp [h, sigma])
  have h1 := block n 1 (by simp [h, sigma])
  simp [h, sigma] at h0 h1
  exact ⟨h0, h1⟩

lemma block_vals1 (n : ℕ) (h : t n = 1) :
    t (S n) = 0 ∧ t (S n + 1) = 0 ∧ t (S n + 2) = 0 ∧ t (S n + 3) = 1 := by
  have h0 := block n 0 (by simp [h, sigma])
  have h1 := block n 1 (by simp [h, sigma])
  have h2 := block n 2 (by simp [h, sigma])
  have h3 := block n 3 (by simp [h, sigma])
  simp [h, sigma] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

lemma C_S_add (n j : ℕ) (hj : j ≤ (sigma (t n)).length) :
    C (S n + j) = C (S n) + (if j = (sigma (t n)).length then 1 else 0) := by
  unfold C
  rw [Nat.count_add]
  congr 1
  rcases t01 n with h | h
  · obtain ⟨b0, b1⟩ := block_vals0 n h
    simp [h, sigma] at hj ⊢
    interval_cases j <;> simp [Nat.count_succ, b0, b1]
  · obtain ⟨b0, b1, b2, b3⟩ := block_vals1 n h
    simp [h, sigma] at hj ⊢
    interval_cases j <;> simp [Nat.count_succ, b0, b1, b2, b3]

lemma C_S (n : ℕ) : C (S n) = n := by
  induction n with
  | zero => simp [S, C]
  | succ n ih =>
    rw [S_succ, C_S_add n _ le_rfl, ih]; simp

lemma C_S_lt (n j : ℕ) (hj : j < (sigma (t n)).length) : C (S n + j) = n := by
  rw [C_S_add n j hj.le, C_S, if_neg (by omega)]; simp

lemma decomp (m : ℕ) : ∃ n j, m = S n + j ∧ j < (sigma (t n)).length := by
  induction m with
  | zero => exact ⟨0, 0, by simp [S, C], by have := sigma_len_pos (t 0); omega⟩
  | succ m ih =>
    obtain ⟨n, j, rfl, hj⟩ := ih
    by_cases h : j + 1 < (sigma (t n)).length
    · exact ⟨n, j+1, by ring, h⟩
    · refine ⟨n+1, 0, ?_, by have := sigma_len_pos (t (n+1)); omega⟩
      rw [S_succ]; omega

noncomputable def cc : ℝ := Real.sqrt 3 - 1

noncomputable def D (m : ℕ) : ℝ := (C m : ℝ) - m * cc / 2

lemma cc_facts : 0 < cc ∧ cc < 1 ∧ 1/2 < cc ∧ cc * cc = 2 - 2 * cc := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  unfold cc
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma D_step (n j : ℕ) (hj : j < (sigma (t n)).length) :
    D (S n + j) = -cc * D n - j * cc / 2 := by
  obtain ⟨_, _, _, hsq⟩ := cc_facts
  unfold D
  rw [C_S_lt n j hj]
  simp only [S]
  push_cast
  linear_combination (-(n:ℝ)/2) * hsq

lemma A0 (x : ℝ) (j : ℕ) (hj : j ≤ 1) (h1 : -1 < x) (h2 : x < 1) :
    -1 - cc/2 < -cc * x - j * cc / 2 ∧ -cc * x - j * cc / 2 < 1 ∧
    (j = 0 → -1 < -cc * x - j * cc / 2) ∧ (j = 1 → -cc * x - j * cc / 2 < cc/2) := by
  obtain ⟨hc0, hc1, hc2, hsq⟩ := cc_facts
  have hj' : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := by positivity
  have p1 := mul_pos hc0 (sub_pos.2 h1)
  have p2 := mul_pos hc0 (sub_pos.2 h2)
  refine ⟨by nlinarith, by nlinarith, fun h => ?_, fun h => ?_⟩
  · subst h; simp; nlinarith
  · subst h; simp; nlinarith

lemma A1 (x : ℝ) (j : ℕ) (hj : j ≤ 2) (h1 : -1 - cc/2 < x) (h2 : x < cc/2) :
    -1 < -cc * x - j * cc / 2 ∧ -cc * x - j * cc / 2 < 1 := by
  obtain ⟨hc0, hc1, hc2, hsq⟩ := cc_facts
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := by positivity
  have p1 := mul_pos hc0 (sub_pos.2 h1)
  have p2 := mul_pos hc0 (sub_pos.2 h2)
  constructor <;> nlinarith

lemma A3 (x : ℝ) (h1 : -1 - cc/2 < x) (h2 : x < cc/2) :
    -1 - cc/2 < -cc * x - ((3:ℕ):ℝ) * cc / 2 ∧ -cc * x - ((3:ℕ):ℝ) * cc / 2 < cc/2 := by
  obtain ⟨hc0, hc1, hc2, hsq⟩ := cc_facts
  have p1 := mul_pos hc0 (sub_pos.2 h1)
  have p2 := mul_pos hc0 (sub_pos.2 h2)
  push_cast
  constructor <;> nlinarith

lemma inv (m : ℕ) : (t m = 0 → -1 < D m ∧ D m < 1) ∧
    (t m = 1 → -1 - cc/2 < D m ∧ D m < cc/2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain ⟨hc0, hc1, hc2, hsq⟩ := cc_facts
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : D 0 = 0 := by simp [D, C]
    rw [this, t_zero]
    refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, fun h => by norm_num at h⟩
  obtain ⟨n, j, rfl, hj⟩ := decomp m
  have hnm : n < S n + j := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · simp only [S]; omega
  have IH := ih n hnm
  rw [D_step n j hj]
  rcases t01 n with h | h
  · have hb := block_vals0 n h
    have hD := IH.1 h
    simp [h, sigma] at hj
    have A := A0 (D n) j (by omega) hD.1 hD.2
    interval_cases j
    · try simp only [add_zero] at hb
      rw [Nat.add_zero, hb.1]
      exact ⟨fun _ => ⟨A.2.2.1 rfl, A.2.1⟩, fun h => by norm_num at h⟩
    · rw [hb.2]
      exact ⟨fun h => by norm_num at h, fun _ => ⟨A.1, A.2.2.2 rfl⟩⟩
  · have hb := block_vals1 n h
    have hD := IH.2 h
    simp [h, sigma] at hj
    interval_cases j
    · try simp only [add_zero] at hb
      rw [Nat.add_zero, hb.1]
      exact ⟨fun _ => A1 (D n) 0 (by omega) hD.1 hD.2, fun h => by norm_num at h⟩
    · rw [hb.2.1]
      exact ⟨fun _ => A1 (D n) 1 (by omega) hD.1 hD.2, fun h => by norm_num at h⟩
    · rw [hb.2.2.1]
      exact ⟨fun _ => A1 (D n) 2 (by omega) hD.1 hD.2, fun h => by norm_num at h⟩
    · rw [hb.2.2.2]
      exact ⟨fun h => by norm_num at h, fun _ => A3 (D n) hD.1 hD.2⟩

lemma a_eq_S (k : ℕ) : a (k+1) = S (k+1) := by
  apply a_eq_of
  · simp only [S]; omega
  · rw [S_succ]
    have hl := sigma_len_pos (t k)
    have := block k ((sigma (t k)).length - 1) (by omega)
    rw [show S k + (sigma (t k)).length - 1 = S k + ((sigma (t k)).length - 1) by omega, this]
    rcases t01 k with h | h <;> simp [h, sigma]
  · rw [S_succ]
    have hl := sigma_len_pos (t k)
    rw [show S k + (sigma (t k)).length - 1 = S k + ((sigma (t k)).length - 1) by omega]
    have := C_S_lt k ((sigma (t k)).length - 1) (by omega)
    unfold C at this
    rw [this]; simp

end OeisA284753Sol

open OeisA284753Sol in
theorem solution : type_of% @_root_.OeisA284753.a_approx := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_S]
  obtain ⟨hc0, hc1, hc2, hsq⟩ := cc_facts
  have hD : -1 - cc/2 < D (k+1) ∧ D (k+1) < 1 := by
    rcases t01 (k+1) with h | h
    · have := (inv (k+1)).1 h; constructor <;> linarith
    · have := (inv (k+1)).2 h; constructor <;> linarith
  have key : ((k+1 : ℕ) : ℝ) * (1 + Real.sqrt 3) - (S (k+1) : ℕ) = -2 * D (k+1) := by
    simp only [D, S, cc]; push_cast; ring
  rw [key]
  constructor <;> linarith
