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
import Blackdrome.Statements.OEIS_A377100_1

namespace OeisA377100Sol
open OeisA377100

def Inv (k : ℕ) (s : List ℤ × List ℤ) : Prop :=
  s.1.length = k ∧ s.2.length = k ∧
  (∀ j, ((s.1.getD j 0 : ℤ) : ZMod 3) = if j < k then 1 else 0) ∧
  (∀ j, ((s.2.getD j 0 : ℤ) : ZMod 3) = if j = 0 then 1 else if j = 1 ∧ 2 ≤ k then -1 else 0)

lemma getD_snoc (l : List ℤ) (x : ℤ) (j : ℕ) :
    (l ++ [x]).getD j 0 = if j < l.length then l.getD j 0 else if j = l.length then x else 0 := by
  rcases lt_trichotomy j l.length with h | h | h
  · simp [h, List.getElem?_append_left]
  · subst h; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [show ¬ j < l.length by omega, show j ≠ l.length by omega]

lemma step_inv (k : ℕ) (hk : 1 ≤ k) (s : List ℤ × List ℤ) (h : Inv k s) :
    Inv (k + 1) (step s) := by
  obtain ⟨c, ic⟩ := s
  obtain ⟨hc, hic, hcv, hicv⟩ := h
  simp only at hc hic hcv hicv

  have hsq : ((cv c c (k - 1) : ℤ) : ZMod 3) = k := by
    unfold cv
    push_cast
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 3))]
    · rw [Finset.sum_const, Finset.card_range, Nat.sub_add_cancel hk]; simp
    · intro i hi
      simp at hi
      rw [hcv, hcv, if_pos (by omega), if_pos (by omega)]; simp
  have ht : ((∑ i ∈ Finset.range (k / 3 + 1),
      if (k - 3 * i) % 2 = 0 then c.getD i 0 * ic.getD ((k - 3 * i) / 2) 0 else 0 : ℤ) : ZMod 3)
      = if k % 3 = 0 then 1 else if k % 3 = 2 then -1 else 0 := by
    push_cast
    rw [Finset.sum_congr rfl (g := fun i => if i = k / 3 then
      (if k % 3 = 0 then (1 : ZMod 3) else if k % 3 = 2 then -1 else 0) else 0)]
    · simp
    · intro i hi
      simp only [Finset.mem_range] at hi
      rw [hcv, hicv]
      split_ifs <;> first | (exfalso; omega) | simp
  set t := (∑ i ∈ Finset.range (k / 3 + 1),
      if (k - 3 * i) % 2 = 0 then c.getD i 0 * ic.getD ((k - 3 * i) / 2) 0 else 0 : ℤ) with ht_def
  have hnew : ((cv c c (k - 1) + t : ℤ) : ZMod 3) = 1 := by
    push_cast
    rw [hsq, ht, ← ZMod.natCast_mod k 3]
    have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases h3 : k % 3 <;> simp <;> decide
  have hc' : ∀ j, (((c ++ [cv c c (k - 1) + t]).getD j 0 : ℤ) : ZMod 3) = if j < k + 1 then 1 else 0 := by
    intro j
    rw [getD_snoc, hc]
    by_cases h1 : j < k
    · rw [if_pos h1, hcv, if_pos h1, if_pos (by omega)]
    · by_cases h2 : j = k
      · rw [if_neg h1, if_pos h2, if_pos (by omega)]; exact hnew
      · rw [if_neg h1, if_neg h2, if_neg (by omega)]; simp
  have hicn : ((-∑ j ∈ Finset.range k,
      (c ++ [cv c c (k - 1) + t]).getD (j + 1) 0 * ic.getD (k - 1 - j) 0 : ℤ) : ZMod 3)
      = if k = 1 then -1 else 0 := by
    push_cast
    rw [Finset.sum_congr rfl (g := fun j => ((ic.getD (k - 1 - j) 0 : ℤ) : ZMod 3))]
    · rw [Finset.sum_range_reflect (fun j => ((ic.getD j 0 : ℤ) : ZMod 3)) k]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases m with _ | m
      · simp [-List.getD_eq_getElem?_getD, hicv]
      · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
        · simp [-List.getD_eq_getElem?_getD, hicv]
        · intro i _; simp [-List.getD_eq_getElem?_getD, hicv]
    · intro j hj
      simp only [Finset.mem_range] at hj
      have := hc' (j + 1)
      rw [if_pos (by omega)] at this
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [this, one_mul]
  have hic' : ∀ j, (((ic ++ [-∑ j ∈ Finset.range k,
      (c ++ [cv c c (k - 1) + t]).getD (j + 1) 0 * ic.getD (k - 1 - j) 0]).getD j 0 : ℤ) : ZMod 3)
      = if j = 0 then 1 else if j = 1 ∧ 2 ≤ k + 1 then -1 else 0 := by
    intro j
    rw [getD_snoc, hic]
    by_cases h1 : j < k
    · rw [if_pos h1, hicv]; split_ifs <;> first | rfl | (exfalso; omega)
    · by_cases h2 : j = k
      · rw [if_neg h1, if_pos h2, hicn]; split_ifs <;> first | rfl | (exfalso; omega)
      · rw [if_neg h1, if_neg h2]; split_ifs <;> first | rfl | (exfalso; omega)
  subst hc
  unfold step Inv
  simp only []
  exact ⟨by simp, by simp [hic], hc', hic'⟩

lemma iter_inv : ∀ m, Inv (m + 1) (step^[m] ([1], [1]))
  | 0 => by
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro j <;> rcases j with _ | _ | j <;> simp
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact step_inv _ (by omega) _ (iter_inv m)

end OeisA377100Sol

theorem solution : type_of% @_root_.OeisA377100.a_mod_three := by
  intro n hn
  obtain ⟨-, -, hc, -⟩ := OeisA377100Sol.iter_inv (n - 1)
  have h1 : ((OeisA377100.a n : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by
    unfold OeisA377100.a
    rw [hc, if_pos (by omega)]; simp
  simpa using (ZMod.intCast_eq_intCast_iff' _ _ 3).mp h1
