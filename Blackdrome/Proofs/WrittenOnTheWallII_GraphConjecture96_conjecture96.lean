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
import FormalConjectures.WrittenOnTheWallII.GraphConjecture96

open SimpleGraph Finset

namespace BdrSol

set_option linter.unusedSectionVars false
set_option linter.style.moduleDocstring false

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma parent (G : SimpleGraph α) (h : G.Connected) (v w : α) (hw : w ≠ v) :
    ∃ p, G.Adj w p ∧ G.dist v p + 1 = G.dist v w := by
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist w v
  cases q with
  | nil => exact absurd rfl hw
  | @cons _ x _ hadj q' =>
    refine ⟨x, hadj, ?_⟩
    have h1 := dist_le q'
    have h2 : G.dist w v ≤ G.dist w x + G.dist x v := h.dist_triangle
    have h3 : G.dist w x = 1 := dist_eq_one_iff_adj.mpr hadj
    simp only [Walk.length_cons] at hq
    rw [dist_comm (u := v), dist_comm (u := v)]
    omega

lemma nbhd_le (G : SimpleGraph α) (u : α) (s : Finset α) (hs : ∀ x ∈ s, G.Adj u x)
    (hi : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) : s.card ≤ indepNeighborsCard G u := by
  classical
  unfold indepNeighborsCard
  have hmap : (s.subtype (· ∈ G.neighborSet u)).map (Function.Embedding.subtype _) = s :=
    Finset.subtype_map_of_mem (fun x hx => hs x hx)
  rw [← hmap, card_map]
  apply IsIndepSet.card_le_indepNum
  intro a ha b hb _
  rw [mem_coe, mem_subtype] at ha hb
  simp only [comap_adj, Function.Embedding.subtype_apply]
  exact hi _ ha _ hb

lemma nonadj_of_dist (G : SimpleGraph α) (v x y : α) (hd : G.dist v y + 2 = G.dist v x) :
    ¬ G.Adj x y := by
  intro hadj
  have := hadj.diff_dist_adj (u := v)
  omega

lemma main (G : SimpleGraph α) (h : G.Connected) (v : α) (I : Finset α) (hI : G.IsIndepSet I)
    (L : ℕ) (hL : ∀ u, indepNeighborsCard G u ≤ L) (hL1 : 1 ≤ L) :
    I.card ≤ 1 + distEven G v * (L - 1) := by
  classical
  have hInd : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hI hx hy (G.ne_of_adj hxy) hxy
  choose par hpar using parent G h v
  set P : α → α := fun w => if hw : w = v then v else par w hw with hPdef
  have hP : ∀ w, w ≠ v → G.Adj w (P w) ∧ G.dist v (P w) + 1 = G.dist v w := by
    intro w hw
    simp only [hPdef, dif_neg hw]
    exact hpar w hw
  have hd0 : ∀ w, G.dist v w = 0 → w = v := fun w hw => ((h.dist_eq_zero_iff).mp hw).symm
  set f : α → α := fun w => if Even (G.dist v w) then w else P w with hf
  set E := univ.filter (fun w => Even (G.dist v w)) with hE
  have hmaps : ∀ w ∈ I, f w ∈ E := by
    intro w _
    simp only [hf, hE, mem_filter, mem_univ, true_and]
    split_ifs with he
    · exact he
    · have hwv : w ≠ v := by rintro rfl; simp at he
      have := (hP w hwv).2
      rw [← this] at he
      simpa [Nat.even_add_one] using he
  rw [card_eq_sum_card_fiberwise hmaps]

  have hA : ∀ b a, a ∈ I.filter (fun a => f a = b) → ¬ Even (G.dist v a) →
      a ≠ v ∧ G.Adj b a ∧ G.dist v b + 1 = G.dist v a := by
    intro b a ha he
    simp only [mem_filter, hf, if_neg he] at ha
    have hav : a ≠ v := by rintro rfl; simp at he
    obtain ⟨h1, h2⟩ := hP a hav
    rw [ha.2] at h1 h2
    exact ⟨hav, h1.symm, h2⟩
  have hB : ∀ b a, a ∈ I.filter (fun a => f a = b) → Even (G.dist v a) → a = b := by
    intro b a ha he
    simp only [mem_filter, hf, if_pos he] at ha
    exact ha.2
  have hmemI : ∀ b a, a ∈ I.filter (fun a => f a = b) → a ∈ I := fun b a ha =>
    (mem_filter.mp ha).1

  have hin : ∀ b ∈ I, (I.filter (fun a => f a = b)).card ≤ 1 := by
    intro b hb
    apply card_le_one.mpr
    have : ∀ a ∈ I.filter (fun a => f a = b), a = b := by
      intro a ha
      by_cases he : Even (G.dist v a)
      · exact hB b a ha he
      · exact absurd (hA b a ha he).2.1 (hInd b hb a (hmemI b a ha))
    intro a ha c hc
    rw [this a ha, this c hc]

  have hout : ∀ b ∉ I, ∀ a ∈ I.filter (fun a => f a = b),
      G.Adj b a ∧ G.dist v b + 1 = G.dist v a := by
    intro b hb a ha
    by_cases he : Even (G.dist v a)
    · exact absurd (hB b a ha he ▸ hmemI b a ha) hb
    · exact (hA b a ha he).2
  have hfv : (I.filter (fun a => f a = v)).card ≤ L := by
    by_cases hv : v ∈ I
    · exact (hin v hv).trans hL1
    · refine le_trans ?_ (hL v)
      apply nbhd_le
      · exact fun a ha => (hout v hv a ha).1
      · exact fun x hx y hy => hInd x (hmemI _ _ hx) y (hmemI _ _ hy)
  have hfb : ∀ b ∈ E, b ≠ v → (I.filter (fun a => f a = b)).card ≤ L - 1 := by
    intro b hbE hbv
    simp only [hE, mem_filter, mem_univ, true_and] at hbE
    have hb0 : G.dist v b ≠ 0 := fun h0 => hbv (hd0 b h0)
    obtain ⟨hb1, hb2⟩ := hP b hbv
    by_cases hbI : b ∈ I
    ·
      have hPb : P b ≠ v := by
        intro hc; rw [hc, dist_self] at hb2
        rw [← hb2] at hbE; simp at hbE
      obtain ⟨hc1, hc2⟩ := hP (P b) hPb
      have h2 : ({b, P (P b)} : Finset α).card ≤ L := by
        refine le_trans (nbhd_le G (P b) _ ?_ ?_) (hL _)
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hb1.symm
          · exact hc1
        · intro x hx y hy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact G.irrefl
          · exact nonadj_of_dist G v _ _ (by omega)
          · exact fun hh => nonadj_of_dist G v _ _ (by omega) hh.symm
          · exact G.irrefl
      have hne : b ≠ P (P b) := by intro hc; rw [← hc] at hc2; omega
      rw [card_pair hne] at h2
      have := hin b hbI
      omega
    · have hnot : P b ∉ I.filter (fun a => f a = b) := by
        intro hm
        have := (hout b hbI _ hm).2
        omega
      have := nbhd_le G b (insert (P b) (I.filter (fun a => f a = b))) ?_ ?_
      · rw [card_insert_of_notMem hnot] at this
        have := hL b
        omega
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact hb1
        · exact (hout b hbI x hx).1
      · intro x hx y hy
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact G.irrefl
        · have := (hout b hbI y hy).2
          exact fun hh => nonadj_of_dist G v _ _ (by omega) hh.symm
        · have := (hout b hbI x hx).2
          exact nonadj_of_dist G v _ _ (by omega)
        · exact hInd x (hmemI _ _ hx) y (hmemI _ _ hy)
  have hvE : v ∈ E := by simp [hE]
  rw [← insert_erase hvE, sum_insert (notMem_erase v E)]
  have hsum : ∑ b ∈ E.erase v, (I.filter (fun a => f a = b)).card ≤
      ∑ _b ∈ E.erase v, (L - 1) :=
    sum_le_sum (fun b hb => hfb b (mem_of_mem_erase hb) (ne_of_mem_erase hb))
  rw [sum_const, card_erase_of_mem hvE, smul_eq_mul] at hsum
  have hdE : distEven G v = E.card := rfl
  rw [hdE]
  have hEpos : 1 ≤ E.card := card_pos.mpr ⟨v, hvE⟩
  obtain ⟨d, hd⟩ : ∃ d, E.card = d + 1 := ⟨E.card - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  rw [hd] at hsum ⊢
  simp only [Nat.add_sub_cancel] at hsum hfv ⊢
  nlinarith

end BdrSol

theorem solution : type_of% @_root_.WrittenOnTheWallII.GraphConjecture96.conjecture96 := by
  intro α _ _ _ G h minDistEven maxL
  classical
  obtain ⟨v, -, hv⟩ := mem_image.mp (min'_mem (univ.image (distEven G)) (by simp))
  have hL : ∀ u, indepNeighborsCard G u ≤ maxL := fun u =>
    le_max' _ _ (mem_image_of_mem _ (mem_univ u))
  obtain ⟨w, hwv⟩ := exists_ne v
  obtain ⟨p, hp1, -⟩ := BdrSol.parent G h v w hwv
  have hL1 : 1 ≤ maxL := by
    refine le_trans ?_ (hL p)
    have := BdrSol.nbhd_le G p {w} (by simpa using hp1.symm) (by simp)
    simpa using this
  obtain ⟨I, hI⟩ := exists_isNIndepSet_indepNum (G := G)
  have key := BdrSol.main G h v I hI.isIndepSet maxL hL hL1
  rw [hI.card_eq, hv] at key
  have : ((G.indepNum : ℕ) : ℝ) ≤ ((1 + minDistEven * (maxL - 1) : ℕ) : ℝ) := by
    exact_mod_cast key
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hL1] at this
  simpa using this
