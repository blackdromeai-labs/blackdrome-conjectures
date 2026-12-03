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
import Blackdrome.Statements.OEIS_A284507_1

namespace OeisA284507Sol
open OeisA284507

def C (m : ℕ) : ℕ := Nat.count (fun m => t m = 1) m

lemma w01 : ∀ k, ∀ x ∈ w k, x = 0 ∨ x = 1 := by
  intro k
  induction k with
  | zero => simp [w]
  | succ k ih =>
    simp only [w, List.mem_flatMap]
    rintro x ⟨y, hy, hx⟩
    unfold sigma at hx
    split_ifs at hx <;> simp at hx <;> omega

lemma flat_len (l : List ℕ) (h : ∀ x ∈ l, x = 0 ∨ x = 1) :
    (l.flatMap sigma).length = l.length + 3 * l.count 1 ∧
    (l.flatMap sigma).count 1 = l.length + l.count 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.length_append, List.count_append, List.count_cons]
    generalize (l.flatMap sigma) = L at ih' ⊢
    rcases h a (List.mem_cons_self) with rfl | rfl <;> simp [sigma] <;> omega

lemma len_w : ∀ k, 2 ^ k ≤ (w k).length ∧ 2 ^ k ≤ (w k).count 1 := by
  intro k
  induction k with
  | zero => simp [w]
  | succ k ih =>
    have := flat_len (w k) (w01 k)
    show 2 ^ (k+1) ≤ ((w k).flatMap sigma).length ∧ 2 ^ (k+1) ≤ ((w k).flatMap sigma).count 1
    rw [this.1, this.2, pow_succ]
    omega

lemma w_pre : ∀ k, w k <+: w (k+1) := by
  intro k
  induction k with
  | zero => exact ⟨[1, 0, 0], by simp [w, sigma]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r.flatMap sigma, ?_⟩
    show (w k).flatMap sigma ++ r.flatMap sigma = (w (k+1)).flatMap sigma
    rw [← hr, List.flatMap_append]

lemma w_pre_le {k k' : ℕ} (h : k ≤ k') : w k <+: w k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (w_pre n)

lemma getD_pre {l1 l2 : List ℕ} (h : l1 <+: l2) {m : ℕ} (hm : m < l1.length) :
    l1.getD m 0 = l2.getD m 0 := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

lemma t_eq (k m : ℕ) (hm : m < (w k).length) : t m = (w k).getD m 0 := by
  unfold t
  have h0 : m < (w (Nat.log 2 m + 1)).length := by
    have := (len_w (Nat.log 2 m + 1)).1
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m
    omega
  rw [getD_pre (w_pre_le (le_max_left _ k)) h0, getD_pre (w_pre_le (le_max_right _ k)) hm]

lemma countTake (W : List ℕ) (hW : ∀ j < W.length, t j = W.getD j 0) :
    ∀ i ≤ W.length, C i = (W.take i).count 1 := by
  intro i
  induction i with
  | zero => simp [C]
  | succ i ih =>
    intro hi
    have := hW i (by omega)
    rw [C, Nat.count_succ, ← C, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega), List.count_append]
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simp [this, List.count_singleton]

lemma t01 (m : ℕ) : t m = 0 ∨ t m = 1 := by
  have hm : m < (w m).length := by
    have := (len_w m).1
    have := Nat.lt_two_pow_self (n := m)
    omega
  rw [t_eq m m hm, List.getD_eq_getElem _ _ hm]
  exact w01 m _ (List.getElem_mem hm)

lemma fix (i j : ℕ) (hj : j < (sigma (t i)).length) :
    t (i + 3 * C i + j) = (sigma (t i)).getD j 0 := by
  have hi : i < (w i).length := by
    have := (len_w i).1
    have := Nat.lt_two_pow_self (n := i)
    omega
  have hW : ∀ j < (w i).length, t j = (w i).getD j 0 := fun j hj => t_eq i j hj
  have hti : t i = (w i)[i] := by rw [hW i hi, List.getD_eq_getElem _ _ hi]
  have hC : C i = ((w i).take i).count 1 := countTake (w i) hW i hi.le
  have hsplit : (w i).take i ++ (w i)[i] :: (w i).drop (i+1) = w i := by
    simp
  have hW' : w (i+1) = ((w i).take i).flatMap sigma ++
      (sigma (w i)[i] ++ ((w i).drop (i+1)).flatMap sigma) := by
    show (w i).flatMap sigma = _
    have := congrArg (List.flatMap sigma) hsplit
    rw [List.flatMap_append, List.flatMap_cons] at this
    exact this.symm
  have hQ : (((w i).take i).flatMap sigma).length = i + 3 * C i := by
    rw [(flat_len _ (fun x hx => w01 i x (List.mem_of_mem_take hx))).1, hC]
    simp; omega
  rw [← hti] at hW'
  have hlt : i + 3 * C i + j < (w (i+1)).length := by
    rw [hW']; simp only [List.length_append]; omega
  rw [t_eq (i+1) _ hlt, hW', ← hQ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by simpa using hj)]
  congr 2
  omega

def P (i : ℕ) : ℕ := i + 3 * C i

lemma C_succ (m : ℕ) : C (m+1) = C m + if t m = 1 then 1 else 0 := by
  simp [C, Nat.count_succ]

lemma F0 (i : ℕ) : t (P i) = 1 := by
  have := fix i 0 (by rcases t01 i with h | h <;> simp [h, sigma])
  rcases t01 i with h | h <;> simp [h, sigma] at this <;> simpa [P] using this

lemma F1 (i : ℕ) (h : t i = 1) :
    t (P i + 1) = 1 ∧ t (P i + 2) = 0 ∧ t (P i + 3) = 0 := by
  have h1 := fix i 1 (by simp [h, sigma])
  have h2 := fix i 2 (by simp [h, sigma])
  have h3 := fix i 3 (by simp [h, sigma])
  simp [h, sigma] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma P_succ (i : ℕ) : P (i+1) = P i + if t i = 1 then 4 else 1 := by
  simp only [P, C_succ]; split_ifs <;> omega

lemma cP (i : ℕ) : C (P i) = i + C i := by
  induction i with
  | zero => simp [P, C]
  | succ i ih =>
    rw [P_succ, C_succ i]
    rcases t01 i with h | h
    · simp [h, C_succ, F0 i, ih]; omega
    · obtain ⟨h1, h2, h3⟩ := F1 i h
      simp only [h, if_true]
      rw [show P i + 4 = P i + 3 + 1 by omega, C_succ, h3,
        show P i + 3 = P i + 2 + 1 by omega, C_succ, h2,
        show P i + 2 = P i + 1 + 1 by omega, C_succ, h1, C_succ, F0 i, ih]
      simp; omega

lemma cover (m : ℕ) : ∃ i, P i ≤ m ∧ m < P (i+1) := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _, by rw [P_succ]; split_ifs <;> omega⟩
  | succ m ih =>
    obtain ⟨i, h1, h2⟩ := ih
    by_cases h : m + 1 < P (i+1)
    · exact ⟨i, by omega, h⟩
    · refine ⟨i+1, by omega, ?_⟩
      rw [P_succ (i+1)]; split_ifs <;> omega

lemma s_lo : (1.732 : ℝ) ≤ Real.sqrt 3 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

lemma s_hi : Real.sqrt 3 ≤ (1.7321 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma mb (s Y U : ℝ) (hs1 : 1.732 ≤ s) (hs2 : s ≤ 1.7321) (hL : -12/5 ≤ Y) (hU : Y ≤ U)
    (hU0 : 0 ≤ U) : 0.7321 * (-12/5) ≤ (s-1)*Y ∧ (s-1)*Y ≤ 0.7321*U := by
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hL),
    mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hL),
    mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hU),
    mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hU)]

def Inv (m : ℕ) : Prop :=
  (-12/5 : ℝ) ≤ C m * Real.sqrt 3 - m ∧ (C m : ℝ) * Real.sqrt 3 - m ≤ 13/4 ∧
    (t m = 1 → (C m : ℝ) * Real.sqrt 3 - m ≤ 5/2)

lemma key (i k j : ℕ) :
    ((i + C i + k : ℕ) : ℝ) * Real.sqrt 3 - ((P i + j : ℕ) : ℝ) =
      -(Real.sqrt 3 - 1) * ((C i : ℝ) * Real.sqrt 3 - i) + (k * Real.sqrt 3 - j) := by
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [P]; push_cast
  linear_combination (C i : ℝ) * hs2

lemma inv_all : ∀ m, Inv m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain ⟨i, h1, h2⟩ := cover m
  have hs1 := s_lo
  have hs2 := s_hi
  have hi : i < m ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; omega
    · left
      have : 1 ≤ C i := by
        have := Nat.count_monotone (fun m => t m = 1) (show 1 ≤ i from h0)
        have h10 : Nat.count (fun m => t m = 1) 1 = 1 := by decide
        unfold C; omega
      simp only [P] at h1; omega
  rcases hi with hi | hm0
  swap
  · subst hm0; simp [Inv, C]; norm_num
  obtain ⟨A1, A2, A3⟩ := ih i hi
  set Y : ℝ := (C i : ℝ) * Real.sqrt 3 - i with hY
  rw [P_succ] at h2
  rcases t01 i with ht | ht
  · simp [ht] at h2
    have hm : m = P i + 0 := by omega
    have hc : C m = i + C i + 0 := by rw [hm]; simpa using cP i
    unfold Inv; rw [hc, hm, key]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;>
        linarith [mb _ _ _ hs1 hs2 A1 A2 (by norm_num)]
  · have A3' := A3 ht
    simp [ht] at h2
    obtain ⟨g1, g2, g3⟩ := F1 i ht
    have c0 := cP i
    have c1 : C (P i + 1) = i + C i + 1 := by rw [C_succ, F0, c0]; simp
    have c2 : C (P i + 2) = i + C i + 2 := by rw [C_succ, g1, c1]; simp
    have c3 : C (P i + 3) = i + C i + 2 := by rw [C_succ, g2, c2]; simp
    have hj : m = P i + 0 ∨ m = P i + 1 ∨ m = P i + 2 ∨ m = P i + 3 := by omega
    unfold Inv
    rcases hj with hm | hm | hm | hm <;> rw [hm]
    · rw [show P i + 0 = P i by rfl, c0, ← add_zero (i + C i), ← add_zero (P i), key]
      refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;>
        linarith [mb _ _ _ hs1 hs2 A1 A3' (by norm_num)]
    · rw [c1, key]
      refine ⟨?_, ?_, fun _ => ?_⟩ <;> push_cast <;>
        linarith [mb _ _ _ hs1 hs2 A1 A3' (by norm_num)]
    · rw [c2, key]
      refine ⟨?_, ?_, fun h => by rw [g2] at h; exact absurd h (by norm_num)⟩ <;> push_cast <;>
        linarith [mb _ _ _ hs1 hs2 A1 A3' (by norm_num)]
    · rw [c3, key]
      refine ⟨?_, ?_, fun h => by rw [g3] at h; exact absurd h (by norm_num)⟩ <;> push_cast <;>
        linarith [mb _ _ _ hs1 hs2 A1 A3' (by norm_num)]

lemma P_mono : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro i; rw [P_succ]; split_ifs <;> omega

lemma inf : {m | t m = 1}.Infinite :=
  Set.infinite_of_injective_forall_mem P_mono.injective F0

end OeisA284507Sol

open OeisA284507Sol in
theorem solution : type_of% @_root_.OeisA284507.a_approx := by
  intro n hn
  set v := Nat.nth (fun m => OeisA284507.t m = 1) (n - 1) with hvdef
  have hv : OeisA284507.t v = 1 := Nat.nth_mem_of_infinite inf (n-1)
  have hc : C v = n - 1 := Nat.count_nth_of_infinite inf (n-1)
  have ha : OeisA284507.a n = v + 1 := rfl
  obtain ⟨A1, -, A3⟩ := inv_all v
  have A3' := A3 hv
  rw [hc] at A1 A3'
  have hs1 := s_lo
  have hs2 := s_hi
  rw [ha]
  have hn' : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [hn'] at A1 A3'
  push_cast
  constructor <;> nlinarith
