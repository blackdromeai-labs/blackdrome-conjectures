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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture61
import FormalConjectures.WrittenOnTheWallII.GraphConjecture61

namespace WOWII61

theorem realCeilingBound (d r f : ℕ) (h : r + (d + 2) / 3 ≤ f) :
    (r : ℝ) + ⌈(d : ℝ) / 3⌉ ≤ (f : ℝ) := by
  have hmul : d ≤ ((d + 2) / 3) * 3 := by omega
  have hdiv : (d : ℝ) / 3 ≤ ((((d + 2) / 3 : ℕ) : ℤ) : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < (3 : ℕ) by decide) : (0 : ℝ) < 3)).2
    exact_mod_cast hmul
  have hceil : ⌈(d : ℝ) / 3⌉ ≤ (((d + 2) / 3 : ℕ) : ℤ) := Int.ceil_le.mpr hdiv
  have hcast : ((⌈(d : ℝ) / 3⌉ : ℤ) : ℝ) ≤ (((d + 2) / 3 : ℕ) : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hceil
  calc
    _ ≤ (r : ℝ) + (((d + 2) / 3 : ℕ) : ℝ) := add_le_add le_rfl hcast
    _ ≤ _ := by exact_mod_cast h

end WOWII61

namespace WOWII61.FirstIsolation

open SimpleGraph Finset

section TwoSwitch

variable {V : Type*}

def twoSwitch (Q : SimpleGraph V) (v x y w : V) : SimpleGraph V :=
  (Q.deleteEdges {s(v, x), s(w, y)}) ⊔ SimpleGraph.fromEdgeSet {s(v, w), s(x, y)}

instance instDecidableRelTwoSwitch [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (v x y w : V) : DecidableRel (twoSwitch Q v x y w).Adj := fun a b =>
  decidable_of_iff
    ((Q.Adj a b ∧ s(a, b) ≠ s(v, x) ∧ s(a, b) ≠ s(w, y)) ∨
      ((s(a, b) = s(v, w) ∨ s(a, b) = s(x, y)) ∧ a ≠ b))
    (by
      simp [twoSwitch, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
        SimpleGraph.fromEdgeSet_adj, not_or])

theorem twoSwitch_adj_iff (Q : SimpleGraph V) {v x y w : V}
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) (a b : V) :
    (twoSwitch Q v x y w).Adj a b ↔
      (Q.Adj a b ∧ s(a, b) ≠ s(v, x) ∧ s(a, b) ≠ s(w, y)) ∨
        s(a, b) = s(v, w) ∨ s(a, b) = s(x, y) := by
  simp only [twoSwitch, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro (h | ⟨h | h, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl h
    · refine Or.inr ⟨Or.inl h, ?_⟩
      intro hab
      subst hab
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne_vw rfl
    · refine Or.inr ⟨Or.inr h, ?_⟩
      intro hab
      subst hab
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne_xy rfl

theorem twoSwitch_distinct (Q : SimpleGraph V) {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    v ≠ x ∧ v ≠ y ∧ v ≠ w ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w := by
  refine ⟨hvx.ne, ?_, hne_vw, hne_xy, ?_, hyw.ne⟩
  · intro hvy; exact hvw (hvy ▸ hyw)
  · intro hxw; exact hxy (hxw ▸ hyw.symm)

theorem firstIsolation_distinct (Q : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    Q.Adj v x ∧ ¬ Q.Adj x y ∧
      (v ≠ x ∧ v ≠ y ∧ v ≠ w ∧ x ≠ y ∧ x ≠ w ∧ y ≠ w) := by
  have hvx : Q.Adj v x := ((hsole v).mpr rfl).symm
  have hxy : ¬ Q.Adj x y := by
    intro h
    have hy : y = v := (hsole y).mp h
    exact hvw (hy ▸ hyw)
  exact ⟨hvx, hxy, twoSwitch_distinct Q hvx hyw hvw hxy hne_vw hne_xy⟩

section DegreePreservation

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma card_insert_erase_eq {s : Finset V} {a b : V}
    (ha : a ∈ s) (hb : b ∉ s) : (insert b (s.erase a)).card = s.card := by
  have hb' : b ∉ s.erase a := fun h => hb (mem_of_mem_erase h)
  rw [card_insert_of_notMem hb', card_erase_add_one ha]

theorem twoSwitch_neighborFinset_v (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    (twoSwitch Q v x y w).neighborFinset v = insert w ((Q.neighborFinset v).erase x) := by
  obtain ⟨hvx_ne, hvy_ne, _, _, _, _⟩ :=
    twoSwitch_distinct Q hvx hyw hvw hxy hne_vw hne_xy
  ext z
  simp only [SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff Q hne_vw hne_xy, mem_insert,
    mem_erase, Sym2.eq_iff, ne_eq, true_and]
  constructor
  · rintro (⟨hz, h1, _⟩ | (rfl | ⟨hvw', _⟩) | (⟨hvx', _⟩ | ⟨hvy', _⟩))
    · right
      exact ⟨fun hzx => h1 (Or.inl hzx), hz⟩
    · exact Or.inl rfl
    · exact absurd hvw' hne_vw
    · exact absurd hvx' hvx_ne
    · exact absurd hvy' hvy_ne
  · rintro (rfl | ⟨hzx, hz⟩)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · refine Or.inl ⟨hz, ?_, ?_⟩
      · rintro (h | ⟨h, _⟩)
        · exact hzx h
        · exact hvx_ne h
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hne_vw h
        · exact hvy_ne h

theorem twoSwitch_neighborFinset_x (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    (twoSwitch Q v x y w).neighborFinset x = insert y ((Q.neighborFinset x).erase v) := by
  obtain ⟨hvx_ne, _, _, _, hxw_ne, _⟩ :=
    twoSwitch_distinct Q hvx hyw hvw hxy hne_vw hne_xy
  ext z
  simp only [SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff Q hne_vw hne_xy, mem_insert,
    mem_erase, Sym2.eq_iff, ne_eq, true_and]
  constructor
  · rintro (⟨hz, h1, _⟩ | (⟨hxv', _⟩ | ⟨hxw', _⟩) | (rfl | ⟨hxy', _⟩))
    · right
      exact ⟨fun hzv => h1 (Or.inr hzv), hz⟩
    · exact absurd hxv'.symm hvx_ne
    · exact absurd hxw' hxw_ne
    · exact Or.inl rfl
    · exact absurd hxy' hne_xy
  · rintro (rfl | ⟨hzv, hz⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inl ⟨hz, ?_, ?_⟩
      · rintro (⟨h, _⟩ | h)
        · exact hvx_ne h.symm
        · exact hzv h
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hxw_ne h
        · exact hne_xy h

theorem twoSwitch_neighborFinset_y (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    (twoSwitch Q v x y w).neighborFinset y = insert x ((Q.neighborFinset y).erase w) := by
  obtain ⟨_, hvy_ne, _, _, _, hyw_ne⟩ :=
    twoSwitch_distinct Q hvx hyw hvw hxy hne_vw hne_xy
  ext z
  simp only [SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff Q hne_vw hne_xy, mem_insert,
    mem_erase, Sym2.eq_iff, ne_eq, true_and]
  constructor
  · rintro (⟨hz, _, h2⟩ | (⟨hyv', _⟩ | ⟨hyw', _⟩) | (⟨hyx', _⟩ | rfl))
    · right
      exact ⟨fun hzw => h2 (Or.inr hzw), hz⟩
    · exact absurd hyv'.symm hvy_ne
    · exact absurd hyw' hyw_ne
    · exact absurd hyx'.symm hne_xy
    · exact Or.inl rfl
  · rintro (rfl | ⟨hzw, hz⟩)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inl ⟨hz, ?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hvy_ne h.symm
        · exact hne_xy h.symm
      · rintro (⟨h, _⟩ | h)
        · exact hyw_ne h
        · exact hzw h

theorem twoSwitch_neighborFinset_w (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    (twoSwitch Q v x y w).neighborFinset w = insert v ((Q.neighborFinset w).erase y) := by
  obtain ⟨_, _, _, _, hxw_ne, hyw_ne⟩ :=
    twoSwitch_distinct Q hvx hyw hvw hxy hne_vw hne_xy
  ext z
  simp only [SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff Q hne_vw hne_xy, mem_insert,
    mem_erase, Sym2.eq_iff, ne_eq, true_and]
  constructor
  · rintro (⟨hz, _, h2⟩ | (⟨hwv', _⟩ | rfl) | (⟨hwx', _⟩ | ⟨hwy', _⟩))
    · right
      exact ⟨fun hzy => h2 (Or.inl hzy), hz⟩
    · exact absurd hwv'.symm hne_vw
    · exact Or.inl rfl
    · exact absurd hwx'.symm hxw_ne
    · exact absurd hwy'.symm hyw_ne
  · rintro (rfl | ⟨hzy, hz⟩)
    · exact Or.inr (Or.inl (Or.inr rfl))
    · refine Or.inl ⟨hz, ?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hne_vw h.symm
        · exact hxw_ne h.symm
      · rintro (h | ⟨h, _⟩)
        · exact hzy h
        · exact hyw_ne h.symm

theorem twoSwitch_neighborFinset_other (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w u : V}
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huw : u ≠ w) :
    (twoSwitch Q v x y w).neighborFinset u = Q.neighborFinset u := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, twoSwitch_adj_iff Q hne_vw hne_xy, Sym2.eq_iff, ne_eq]
  constructor
  · rintro (⟨hz, _, _⟩ | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))
    · exact hz
    · exact absurd h huv
    · exact absurd h huw
    · exact absurd h hux
    · exact absurd h huy
  · intro hz
    refine Or.inl ⟨hz, ?_, ?_⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact huv h
      · exact hux h
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact huw h
      · exact huy h

theorem twoSwitch_degree_eq (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) (u : V) :
    (twoSwitch Q v x y w).degree u = Q.degree u := by
  simp only [SimpleGraph.degree]
  by_cases huv : u = v
  · rw [huv, twoSwitch_neighborFinset_v Q hvx hyw hvw hxy hne_vw hne_xy]
    exact card_insert_erase_eq ((Q.mem_neighborFinset v x).mpr hvx)
      (by simpa [SimpleGraph.mem_neighborFinset] using hvw)
  · by_cases hux : u = x
    · rw [hux, twoSwitch_neighborFinset_x Q hvx hyw hvw hxy hne_vw hne_xy]
      exact card_insert_erase_eq ((Q.mem_neighborFinset x v).mpr hvx.symm)
        (by simpa [SimpleGraph.mem_neighborFinset] using hxy)
    · by_cases huy : u = y
      · rw [huy, twoSwitch_neighborFinset_y Q hvx hyw hvw hxy hne_vw hne_xy]
        exact card_insert_erase_eq ((Q.mem_neighborFinset y w).mpr hyw)
          (by simpa [SimpleGraph.mem_neighborFinset] using fun h : Q.Adj y x => hxy h.symm)
      · by_cases huw : u = w
        · rw [huw, twoSwitch_neighborFinset_w Q hvx hyw hvw hxy hne_vw hne_xy]
          exact card_insert_erase_eq ((Q.mem_neighborFinset w y).mpr hyw.symm)
            (by simpa [SimpleGraph.mem_neighborFinset] using fun h : Q.Adj w v => hvw h.symm)
        · rw [twoSwitch_neighborFinset_other Q hne_vw hne_xy huv hux huy huw]

theorem twoSwitch_residue_eq (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    SimpleGraph.residue (twoSwitch Q v x y w) = SimpleGraph.residue Q := by
  unfold SimpleGraph.residue
  have hdeg : (fun u => (twoSwitch Q v x y w).degree u) = fun u => Q.degree u := by
    funext u
    exact twoSwitch_degree_eq Q hvx hyw hvw hxy hne_vw hne_xy u
  rw [hdeg]

theorem twoSwitch_maxDegree_preserved (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hvx : Q.Adj v x) (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    (hmax : ∀ u, Q.degree u ≤ Q.degree v) :
    ∀ u, (twoSwitch Q v x y w).degree u ≤ (twoSwitch Q v x y w).degree v := by
  intro u
  rw [twoSwitch_degree_eq Q hvx hyw hvw hxy hne_vw hne_xy u,
    twoSwitch_degree_eq Q hvx hyw hvw hxy hne_vw hne_xy v]
  exact hmax u

end DegreePreservation

end TwoSwitch

section FirstIsolationSwitch

variable {V : Type*} [DecidableEq V]

def replaceYWithX (x y : V) (I : Finset V) : Finset V :=
  if y ∈ I then insert x (I.erase y) else I

theorem replaceYWithX_not_mem_y {x y : V} (hne_xy : x ≠ y) (I : Finset V) :
    y ∉ replaceYWithX x y I := by
  unfold replaceYWithX
  split_ifs with hy
  · simp [hne_xy.symm]
  · exact hy

theorem replaceYWithX_not_mem_v {v x y : V} (hne_vx : v ≠ x) {I : Finset V} (hv : v ∉ I) :
    v ∉ replaceYWithX x y I := by
  unfold replaceYWithX
  split_ifs with hy
  · simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨hne_vx, fun _ => hv⟩
  · exact hv

theorem firstIsolation_replace_card (Q : SimpleGraph V) {v x y w : V}
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    {I : Finset V} (hI : (twoSwitch Q v x y w).IsIndepSet (I : Set V)) :
    (replaceYWithX x y I).card = I.card := by
  unfold replaceYWithX
  split_ifs with hy
  · have hxy_H : (twoSwitch Q v x y w).Adj x y :=
      (twoSwitch_adj_iff Q hne_vw hne_xy x y).mpr (Or.inr (Or.inr rfl))
    have hx_not_I : x ∉ I := by
      intro hx
      exact hI (mem_coe.mpr hx) (mem_coe.mpr hy) hne_xy hxy_H
    have hx_not_erase : x ∉ I.erase y := fun h => hx_not_I (mem_of_mem_erase h)
    rw [card_insert_of_notMem hx_not_erase, card_erase_add_one hy]
  · rfl

theorem firstIsolation_replace_isIndepSet (Q : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    {I : Finset V} (hI : (twoSwitch Q v x y w).IsIndepSet (I : Set V)) (hv : v ∉ I) :
    Q.IsIndepSet ((replaceYWithX x y I) : Set V) := by
  have hvx : Q.Adj v x := ((hsole v).mpr rfl).symm
  have hv_not_I' : v ∉ replaceYWithX x y I := replaceYWithX_not_mem_v hvx.ne hv
  have hy_not_I' : y ∉ replaceYWithX x y I := replaceYWithX_not_mem_y hne_xy I
  have mem_I_of_ne_x : ∀ z ∈ replaceYWithX x y I, z ≠ x → z ∈ I := by
    intro z hz hzx
    unfold replaceYWithX at hz
    split_ifs at hz with hy
    · simp only [mem_insert, mem_erase] at hz
      rcases hz with rfl | ⟨_, hzI⟩
      · exact absurd rfl hzx
      · exact hzI
    · exact hz
  intro a ha b hb hab hQab
  rw [mem_coe] at ha hb
  by_cases hax : a = x
  · subst hax
    have hbv : b = v := (hsole b).mp hQab
    exact hv_not_I' (hbv ▸ hb)
  · by_cases hbx : b = x
    · subst hbx
      have hav : a = v := (hsole a).mp hQab.symm
      exact hv_not_I' (hav ▸ ha)
    · have haI : a ∈ I := mem_I_of_ne_x a ha hax
      have hbI : b ∈ I := mem_I_of_ne_x b hb hbx
      have hav : a ≠ v := fun h => hv_not_I' (h ▸ ha)
      have hbv : b ≠ v := fun h => hv_not_I' (h ▸ hb)
      have hay : a ≠ y := fun h => hy_not_I' (h ▸ ha)
      have hby : b ≠ y := fun h => hy_not_I' (h ▸ hb)
      have hHab : (twoSwitch Q v x y w).Adj a b := by
        rw [twoSwitch_adj_iff Q hne_vw hne_xy]
        refine Or.inl ⟨hQab, ?_, ?_⟩
        · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
          exact ⟨fun h _ => hav h, fun _ h => hbv h⟩
        · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
          exact ⟨fun _ h => hby h, fun h _ => hay h⟩
      exact hI (mem_coe.mpr haI) (mem_coe.mpr hbI) hab hHab

theorem firstIsolation_switch [Fintype V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    let H := twoSwitch Q v x y w
    (∀ u, H.degree u = Q.degree u) ∧
    SimpleGraph.residue H = SimpleGraph.residue Q ∧
    ((∀ u, Q.degree u ≤ Q.degree v) → ∀ u, H.degree u ≤ H.degree v) ∧
    (∀ I : Finset V, H.IsIndepSet (I : Set V) → v ∉ I →
      let I' := replaceYWithX x y I
      Q.IsIndepSet (I' : Set V) ∧ v ∉ I' ∧ y ∉ I' ∧ I'.card = I.card) := by
  have hvx : Q.Adj v x := ((hsole v).mpr rfl).symm
  refine ⟨twoSwitch_degree_eq Q hvx hyw hvw hxy hne_vw hne_xy,
    twoSwitch_residue_eq Q hvx hyw hvw hxy hne_vw hne_xy,
    twoSwitch_maxDegree_preserved Q hvx hyw hvw hxy hne_vw hne_xy,
    fun I hI hv => ?_⟩
  exact ⟨firstIsolation_replace_isIndepSet Q hsole hne_vw hne_xy hI hv,
    replaceYWithX_not_mem_v hvx.ne hv,
    replaceYWithX_not_mem_y hne_xy I,
    firstIsolation_replace_card Q hne_vw hne_xy hI⟩

theorem firstIsolation_induce_indepSet_transfer (Q : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    (S : Finset { u : V // u ≠ v })
    (hS : ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).IsIndepSet (S : Set { u : V // u ≠ v })) :
    ∃ S' : Finset { u : V // u ≠ v ∧ u ≠ y },
      (Q.induce { u : V | u ≠ v ∧ u ≠ y }).IsIndepSet (S' : Set { u : V // u ≠ v ∧ u ≠ y }) ∧
        S'.card = S.card := by
  have hvx : Q.Adj v x := ((hsole v).mpr rfl).symm
  let I : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_indep : (twoSwitch Q v x y w).IsIndepSet (I : Set V) := by
    intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨⟨a', ha'⟩, haS, rfl⟩
    rcases hb with ⟨⟨b', hb'⟩, hbS, rfl⟩
    have hne : (⟨a', ha'⟩ : { u : V // u ≠ v }) ≠ ⟨b', hb'⟩ := fun h =>
      hab (congrArg Subtype.val h)
    exact hS (mem_coe.mpr haS) (mem_coe.mpr hbS) hne
  have hv_not_I : v ∉ I := by
    simp only [I, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    rintro ⟨u, hu⟩ _ huv
    exact hu huv
  let I' : Finset V := replaceYWithX x y I
  have hI'_indep : Q.IsIndepSet (I' : Set V) :=
    firstIsolation_replace_isIndepSet Q hsole hne_vw hne_xy hI_indep hv_not_I
  have hv_not_I' : v ∉ I' := replaceYWithX_not_mem_v hvx.ne hv_not_I
  have hy_not_I' : y ∉ I' := replaceYWithX_not_mem_y hne_xy I
  have hI'_card : I'.card = S.card := by
    rw [firstIsolation_replace_card Q hne_vw hne_xy hI_indep, card_map]
  have hmem_pred : ∀ u ∈ I', u ≠ v ∧ u ≠ y := fun u hu =>
    ⟨fun h => hv_not_I' (h ▸ hu), fun h => hy_not_I' (h ▸ hu)⟩
  let S' : Finset { u : V // u ≠ v ∧ u ≠ y } :=
    I'.attach.map ⟨fun u => ⟨u.1, hmem_pred u.1 u.2⟩, by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun z : { u : V // u ≠ v ∧ u ≠ y } => z.1) hab⟩
  refine ⟨S', ?_, ?_⟩
  · intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨a0, _, rfl⟩
    rcases hb with ⟨b0, _, rfl⟩
    have hne : a0.1 ≠ b0.1 := fun h => hab (Subtype.ext h)
    exact hI'_indep (mem_coe.mpr a0.2) (mem_coe.mpr b0.2) hne
  · simp [S', hI'_card]

theorem firstIsolation_indepNum_le [Fintype V] (Q : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).indepNum ≤
      (Q.induce { u : V | u ≠ v ∧ u ≠ y }).indepNum := by
  obtain ⟨S, hS⟩ := ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).exists_isNIndepSet_indepNum
  obtain ⟨S', hS'_indep, hS'_card⟩ :=
    firstIsolation_induce_indepSet_transfer Q hsole hne_vw hne_xy S hS.isIndepSet
  calc
    ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).indepNum = S.card := hS.card_eq.symm
    _ = S'.card := hS'_card.symm
    _ ≤ (Q.induce { u : V | u ≠ v ∧ u ≠ y }).indepNum := hS'_indep.card_le_indepNum

theorem firstIsolation_indepNum_le_erase_y [Fintype V] (Q : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y) :
    ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).indepNum ≤
      (Q.induce { u : V | u ≠ y }).indepNum := by
  obtain ⟨S, hS⟩ := (Q.induce { u : V | u ≠ v ∧ u ≠ y }).exists_isNIndepSet_indepNum
  let T : Finset { u : V // u ≠ y } :=
    S.map ⟨fun (u : { u : V // u ≠ v ∧ u ≠ y }) => ⟨u.1, u.2.2⟩, fun a b h =>
      Subtype.ext (congrArg (fun z : { u : V // u ≠ y } => z.1) h)⟩
  have hT_indep : (Q.induce { u : V | u ≠ y }).IsIndepSet (T : Set { u : V // u ≠ y }) := by
    intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨a0, ha0, rfl⟩
    rcases hb with ⟨b0, hb0, rfl⟩
    have hne : a0 ≠ b0 := fun h => hab (by subst h; rfl)
    exact hS.isIndepSet (mem_coe.mpr ha0) (mem_coe.mpr hb0) hne
  have hle : (Q.induce { u : V | u ≠ v ∧ u ≠ y }).indepNum ≤
      (Q.induce { u : V | u ≠ y }).indepNum := by
    calc
      (Q.induce { u : V | u ≠ v ∧ u ≠ y }).indepNum = S.card := hS.card_eq.symm
      _ = T.card := (card_map _).symm
      _ ≤ (Q.induce { u : V | u ≠ y }).indepNum := hT_indep.card_le_indepNum
  exact (firstIsolation_indepNum_le Q hsole hne_vw hne_xy).trans hle

theorem firstIsolation_residue_le_indepNum_erase_vy_of_fms [Fintype V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] {v x y w : V}
    (hsole : ∀ u, Q.Adj x u ↔ u = v)
    (hyw : Q.Adj y w)
    (hvw : ¬ Q.Adj v w) (hxy : ¬ Q.Adj x y)
    (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    (hFMS_del :
      SimpleGraph.residue (twoSwitch Q v x y w) ≤
        ((twoSwitch Q v x y w).induce { u : V | u ≠ v }).indepNum) :
    SimpleGraph.residue Q ≤ (Q.induce { u : V | u ≠ v ∧ u ≠ y }).indepNum ∧
      SimpleGraph.residue Q ≤ (Q.induce { u : V | u ≠ y }).indepNum := by
  have hvx : Q.Adj v x := ((hsole v).mpr rfl).symm
  have hres : SimpleGraph.residue Q = SimpleGraph.residue (twoSwitch Q v x y w) :=
    (twoSwitch_residue_eq Q hvx hyw hvw hxy hne_vw hne_xy).symm
  constructor
  · exact hres ▸ hFMS_del.trans (firstIsolation_indepNum_le Q hsole hne_vw hne_xy)
  · exact hres ▸ hFMS_del.trans (firstIsolation_indepNum_le_erase_y Q hsole hne_vw hne_xy)

end FirstIsolationSwitch

section DisjointUnionTwoSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsForcedInPart (Q : SimpleGraph V) (P : V → Prop) (u : V) : Prop :=
  ∀ S : Finset V, (∀ z ∈ S, P z) → Q.IsIndepSet (S : Set V) → u ∉ S →
    S.card + 1 ≤ (Q.induce { z : V | P z }).indepNum

omit [DecidableEq V] in
private lemma card_le_indepNum_induce_of_subset (Q : SimpleGraph V) (P : V → Prop)
    {S : Finset V} (hP : ∀ z ∈ S, P z) (hS : Q.IsIndepSet (S : Set V)) :
    S.card ≤ (Q.induce { z : V | P z }).indepNum := by
  let S' : Finset { z : V // P z } :=
    S.attach.map ⟨fun (z : { z : V // z ∈ S }) => ⟨z.1, hP z.1 z.2⟩, fun a b h =>
      Subtype.ext (congrArg (fun x : { z : V // P z } => x.1) h)⟩
  have hS'_indep : (Q.induce { z : V | P z }).IsIndepSet (S' : Set { z : V // P z }) := by
    intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨a0, _, rfl⟩
    rcases hb with ⟨b0, _, rfl⟩
    have hne : a0.1 ≠ b0.1 := fun h => hab (Subtype.ext h)
    exact hS (mem_coe.mpr a0.2) (mem_coe.mpr b0.2) hne
  calc
    S.card = S'.card := by simp [S']
    _ ≤ (Q.induce { z : V | P z }).indepNum := hS'_indep.card_le_indepNum

theorem disjointUnion_forced_twoSwitch_indepNum_le
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (P : V → Prop) [DecidablePred P]
    {a₁ b₁ a₂ b₂ : V}
    (hsplit : ∀ u w, Q.Adj u w → (P u ↔ P w))
    (ha₁ : P a₁) (hb₁ : P b₁) (ha₂ : ¬ P a₂) (hb₂ : ¬ P b₂)
    (he₁ : Q.Adj a₁ b₁) (he₂ : Q.Adj a₂ b₂)
    (hforced₁ : IsForcedInPart Q P b₁)
    (hforced₂ : IsForcedInPart Q (fun z => ¬ P z) a₂) :
    let H := twoSwitch Q a₁ b₁ a₂ b₂
    (∀ u, H.degree u = Q.degree u) ∧
    SimpleGraph.residue H = SimpleGraph.residue Q ∧
    H.indepNum + 1 ≤
      (Q.induce { z : V | P z }).indepNum + (Q.induce { z : V | ¬ P z }).indepNum := by
  have hne_a1b2 : a₁ ≠ b₂ := fun h => hb₂ (h ▸ ha₁)
  have hne_b1a2 : b₁ ≠ a₂ := fun h => ha₂ (h ▸ hb₁)
  have hna1b2 : ¬ Q.Adj a₁ b₂ := fun h => hb₂ ((hsplit a₁ b₂ h).mp ha₁)
  have hnb1a2 : ¬ Q.Adj b₁ a₂ := fun h => ha₂ ((hsplit b₁ a₂ h).mp hb₁)
  refine ⟨twoSwitch_degree_eq Q he₁ he₂ hna1b2 hnb1a2 hne_a1b2 hne_b1a2,
    twoSwitch_residue_eq Q he₁ he₂ hna1b2 hnb1a2 hne_a1b2 hne_b1a2, ?_⟩
  let H := twoSwitch Q a₁ b₁ a₂ b₂
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  have hI_indep : H.IsIndepSet (I : Set V) := hI.isIndepSet
  rw [← hI.card_eq]
  let I₁ : Finset V := I.filter P
  let I₂ : Finset V := I.filter (fun z => ¬ P z)
  have hcard_split : I.card = I₁.card + I₂.card := by
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (mem_filter.mp hz2).2 (mem_filter.mp hz1).2
    have hunion : I₁ ∪ I₂ = I := by
      ext z
      simp only [I₁, I₂, mem_union, mem_filter]
      tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have hI₁_P : ∀ z ∈ I₁, P z := fun z hz => (mem_filter.mp hz).2
  have hI₂_nP : ∀ z ∈ I₂, ¬ P z := fun z hz => (mem_filter.mp hz).2
  have hH_a1b2 : H.Adj a₁ b₂ :=
    (twoSwitch_adj_iff Q hne_a1b2 hne_b1a2 a₁ b₂).mpr (Or.inr (Or.inl rfl))
  have hH_b1a2 : H.Adj b₁ a₂ :=
    (twoSwitch_adj_iff Q hne_a1b2 hne_b1a2 b₁ a₂).mpr (Or.inr (Or.inr rfl))
  have hQ_sub_part1 : ∀ S : Finset V, S ⊆ I₁ → ¬ (a₁ ∈ S ∧ b₁ ∈ S) → Q.IsIndepSet (S : Set V) := by
    intro S hSI hnotboth u hu w hw huw hQuw
    rw [mem_coe] at hu hw
    have huI₁ : u ∈ I₁ := hSI hu
    have hwI₁ : w ∈ I₁ := hSI hw
    have huI : u ∈ I := (mem_filter.mp huI₁).1
    have hwI : w ∈ I := (mem_filter.mp hwI₁).1
    have hHu : H.Adj u w := by
      rw [twoSwitch_adj_iff Q hne_a1b2 hne_b1a2]
      refine Or.inl ⟨hQuw, ?_, ?_⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h1 h2 => hnotboth ⟨h1 ▸ hu, h2 ▸ hw⟩, fun h1 h2 => hnotboth ⟨h2 ▸ hw, h1 ▸ hu⟩⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h _ => hb₂ (h ▸ hI₁_P u huI₁), fun h _ => ha₂ (h ▸ hI₁_P u huI₁)⟩
    exact hI_indep (mem_coe.mpr huI) (mem_coe.mpr hwI) huw hHu
  have hQ_sub_part2 : ∀ S : Finset V, S ⊆ I₂ → ¬ (a₂ ∈ S ∧ b₂ ∈ S) → Q.IsIndepSet (S : Set V) := by
    intro S hSI hnotboth u hu w hw huw hQuw
    rw [mem_coe] at hu hw
    have huI₂ : u ∈ I₂ := hSI hu
    have hwI₂ : w ∈ I₂ := hSI hw
    have huI : u ∈ I := (mem_filter.mp huI₂).1
    have hwI : w ∈ I := (mem_filter.mp hwI₂).1
    have hHu : H.Adj u w := by
      rw [twoSwitch_adj_iff Q hne_a1b2 hne_b1a2]
      refine Or.inl ⟨hQuw, ?_, ?_⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h _ => hI₂_nP u huI₂ (h ▸ ha₁), fun h _ => hI₂_nP u huI₂ (h ▸ hb₁)⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h1 h2 => hnotboth ⟨h2 ▸ hw, h1 ▸ hu⟩, fun h1 h2 => hnotboth ⟨h1 ▸ hu, h2 ▸ hw⟩⟩
    exact hI_indep (mem_coe.mpr huI) (mem_coe.mpr hwI) huw hHu
  rw [hcard_split]
  by_cases h1 : a₁ ∈ I₁ ∧ b₁ ∈ I₁
  · have hb₁I : b₁ ∈ I := (mem_filter.mp h1.2).1
    have ha₂_not : a₂ ∉ I₂ := fun h =>
      hI_indep (mem_coe.mpr hb₁I) (mem_coe.mpr (mem_filter.mp h).1) hne_b1a2 hH_b1a2
    have hI₂_indep : Q.IsIndepSet (I₂ : Set V) :=
      hQ_sub_part2 I₂ Subset.rfl (fun h => ha₂_not h.1)
    have h2_le : I₂.card + 1 ≤ (Q.induce { z : V | ¬ P z }).indepNum :=
      hforced₂ I₂ hI₂_nP hI₂_indep ha₂_not
    have hI₁_erase_indep : Q.IsIndepSet ((I₁.erase b₁) : Set V) :=
      hQ_sub_part1 (I₁.erase b₁) (erase_subset _ _) (fun h => (notMem_erase b₁ I₁) h.2)
    have h1_le' : (I₁.erase b₁).card + 1 ≤ (Q.induce { z : V | P z }).indepNum :=
      hforced₁ (I₁.erase b₁) (fun z hz => hI₁_P z (mem_of_mem_erase hz))
        hI₁_erase_indep (notMem_erase b₁ I₁)
    have h1_le : I₁.card ≤ (Q.induce { z : V | P z }).indepNum := by
      rwa [card_erase_add_one h1.2] at h1_le'
    omega
  · by_cases h2 : a₂ ∈ I₂ ∧ b₂ ∈ I₂
    · have ha₂I : a₂ ∈ I := (mem_filter.mp h2.1).1
      have hb₁_not : b₁ ∉ I₁ := fun h =>
        hI_indep (mem_coe.mpr (mem_filter.mp h).1) (mem_coe.mpr ha₂I) hne_b1a2 hH_b1a2
      have hI₁_indep : Q.IsIndepSet (I₁ : Set V) :=
        hQ_sub_part1 I₁ Subset.rfl (fun h => hb₁_not h.2)
      have h1_le : I₁.card + 1 ≤ (Q.induce { z : V | P z }).indepNum :=
        hforced₁ I₁ hI₁_P hI₁_indep hb₁_not
      have hI₂_erase_indep : Q.IsIndepSet ((I₂.erase a₂) : Set V) :=
        hQ_sub_part2 (I₂.erase a₂) (erase_subset _ _) (fun h => (notMem_erase a₂ I₂) h.1)
      have h2_le' : (I₂.erase a₂).card + 1 ≤ (Q.induce { z : V | ¬ P z }).indepNum :=
        hforced₂ (I₂.erase a₂) (fun z hz => hI₂_nP z (mem_of_mem_erase hz))
          hI₂_erase_indep (notMem_erase a₂ I₂)
      have h2_le : I₂.card ≤ (Q.induce { z : V | ¬ P z }).indepNum := by
        rwa [card_erase_add_one h2.1] at h2_le'
      omega
    · have hI₁_indep : Q.IsIndepSet (I₁ : Set V) := hQ_sub_part1 I₁ Subset.rfl h1
      have hI₂_indep : Q.IsIndepSet (I₂ : Set V) := hQ_sub_part2 I₂ Subset.rfl h2
      by_cases hb₁_mem : b₁ ∈ I₁
      · have ha₂_not : a₂ ∉ I₂ := fun h =>
          hI_indep (mem_coe.mpr (mem_filter.mp hb₁_mem).1)
            (mem_coe.mpr (mem_filter.mp h).1) hne_b1a2 hH_b1a2
        have h1_le := card_le_indepNum_induce_of_subset Q P hI₁_P hI₁_indep
        have h2_le : I₂.card + 1 ≤ (Q.induce { z : V | ¬ P z }).indepNum :=
          hforced₂ I₂ hI₂_nP hI₂_indep ha₂_not
        omega
      · have h1_le := hforced₁ I₁ hI₁_P hI₁_indep hb₁_mem
        have h2_le : I₂.card ≤ (Q.induce { z : V | ¬ P z }).indepNum :=
          card_le_indepNum_induce_of_subset Q (fun z => ¬ P z) hI₂_nP hI₂_indep
        omega

theorem disjointUnion_forced_residue_le_of_fms
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (P : V → Prop) [DecidablePred P]
    {a₁ b₁ a₂ b₂ : V}
    (hsplit : ∀ u w, Q.Adj u w → (P u ↔ P w))
    (ha₁ : P a₁) (hb₁ : P b₁) (ha₂ : ¬ P a₂) (hb₂ : ¬ P b₂)
    (he₁ : Q.Adj a₁ b₁) (he₂ : Q.Adj a₂ b₂)
    (hforced₁ : IsForcedInPart Q P b₁)
    (hforced₂ : IsForcedInPart Q (fun z => ¬ P z) a₂)
    (hFMS : SimpleGraph.residue (twoSwitch Q a₁ b₁ a₂ b₂) ≤ (twoSwitch Q a₁ b₁ a₂ b₂).indepNum) :
    SimpleGraph.residue Q + 1 ≤
      (Q.induce { z : V | P z }).indepNum + (Q.induce { z : V | ¬ P z }).indepNum := by
  obtain ⟨_, hres, hind⟩ :=
    disjointUnion_forced_twoSwitch_indepNum_le Q P hsplit ha₁ hb₁ ha₂ hb₂ he₁ he₂ hforced₁ hforced₂
  omega

end DisjointUnionTwoSwitch

end WOWII61.FirstIsolation

namespace WOWII61.PackingForest

open SimpleGraph Finset

variable {V : Type*}

def IsThreePacking (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ w ∈ W, u ≠ w → (3 : ℕ∞) ≤ G.edist u w

theorem IsThreePacking.isIndepSet {G : SimpleGraph V} {W : Finset V} (hW : IsThreePacking G W) :
    G.IsIndepSet (W : Set V) := by
  intro u hu w hw huw hadj
  have h3 : (3 : ℕ∞) ≤ G.edist u w := hW u (mem_coe.mp hu) w (mem_coe.mp hw) huw
  have h1 : G.edist u w = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  rw [h1] at h3
  exact absurd h3 (by decide)

theorem isAcyclic_induce_union_of_isThreePacking [DecidableEq V]
    (G : SimpleGraph V) {I W : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hW : IsThreePacking G W) :
    (G.induce ((I ∪ W : Finset V) : Set V)).IsAcyclic := by
  have hW_indep : G.IsIndepSet (W : Set V) := hW.isIndepSet
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.edges.Nodup := hc.edges_nodup
  match c with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons (u := a) (v := b) h1 (.cons (v := d) h2 (.cons (v := e) h3 rest)) =>
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
    have hab_ne_bd : s(a, b) ≠ s(b, d) := hnodup.1.1
    have hbd_ne_de : s(b, d) ≠ s(d, e) := hnodup.2.1.1
    have had : a.1 ≠ d.1 := by
      intro h
      have heq : a = d := Subtype.ext h
      subst heq
      exact hab_ne_bd Sym2.eq_swap
    have hbe : b.1 ≠ e.1 := by
      intro h
      have heq : b = e := Subtype.ext h
      subst heq
      exact hbd_ne_de Sym2.eq_swap
    have h1' : G.Adj a.1 b.1 := h1
    have h2' : G.Adj b.1 d.1 := h2
    have h3' : G.Adj d.1 e.1 := h3
    by_cases hbI : b.1 ∈ I
    · have ha_notI : a.1 ∉ I := fun h => hI (mem_coe.mpr h) (mem_coe.mpr hbI) h1'.ne h1'
      have hd_notI : d.1 ∉ I := fun h => hI (mem_coe.mpr hbI) (mem_coe.mpr h) h2'.ne h2'
      have haW : a.1 ∈ W := (mem_union.mp (mem_coe.mp a.2)).resolve_left ha_notI
      have hdW : d.1 ∈ W := (mem_union.mp (mem_coe.mp d.2)).resolve_left hd_notI
      have h3le : (3 : ℕ∞) ≤ G.edist a.1 d.1 := hW a.1 haW d.1 hdW had
      have hle2 : G.edist a.1 d.1 ≤ (2 : ℕ∞) := by
        calc
          G.edist a.1 d.1 ≤ G.edist a.1 b.1 + G.edist b.1 d.1 := G.edist_triangle
          _ = (1 : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1',
              SimpleGraph.edist_eq_one_iff_adj.mpr h2']
          _ = 2 := rfl
      exact absurd (h3le.trans hle2) (by decide)
    · have hbW : b.1 ∈ W := (mem_union.mp (mem_coe.mp b.2)).resolve_left hbI
      have hd_notW : d.1 ∉ W := fun h => hW_indep (mem_coe.mpr hbW) (mem_coe.mpr h) h2'.ne h2'
      have hdI : d.1 ∈ I := (mem_union.mp (mem_coe.mp d.2)).resolve_right hd_notW
      have he_notI : e.1 ∉ I := fun h => hI (mem_coe.mpr hdI) (mem_coe.mpr h) h3'.ne h3'
      have heW : e.1 ∈ W := (mem_union.mp (mem_coe.mp e.2)).resolve_left he_notI
      have h3le : (3 : ℕ∞) ≤ G.edist b.1 e.1 := hW b.1 hbW e.1 heW hbe
      have hle2 : G.edist b.1 e.1 ≤ (2 : ℕ∞) := by
        calc
          G.edist b.1 e.1 ≤ G.edist b.1 d.1 + G.edist d.1 e.1 := G.edist_triangle
          _ = (1 : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr h2',
              SimpleGraph.edist_eq_one_iff_adj.mpr h3']
          _ = 2 := rfl
      exact absurd (h3le.trans hle2) (by decide)

theorem card_le_largestInducedForestSize [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : (G.induce (S : Set V)).IsAcyclic) :
    S.card ≤ G.largestInducedForestSize := by
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  · exact ⟨S, hS, rfl⟩

theorem card_indep_add_threePacking_le_largestInducedForestSize [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {I W : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hW : IsThreePacking G W) (hdisj : Disjoint I W) :
    I.card + W.card ≤ G.largestInducedForestSize := by
  have hacyc := isAcyclic_induce_union_of_isThreePacking G hI hW
  have hle := card_le_largestInducedForestSize G hacyc
  rwa [card_union_of_disjoint hdisj] at hle

theorem indepNum_compl_add_card_le_largestInducedForestSize [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) (hW : IsThreePacking G W) :
    (G.induce { u : V | u ∉ W }).indepNum + W.card ≤ G.largestInducedForestSize := by
  obtain ⟨S, hS⟩ := (G.induce { u : V | u ∉ W }).exists_isNIndepSet_indepNum
  let I : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨a0, ha0, rfl⟩
    rcases hb with ⟨b0, hb0, rfl⟩
    have hne : a0 ≠ b0 := fun h => hab (congrArg Subtype.val h)
    exact hS.isIndepSet (mem_coe.mpr ha0) (mem_coe.mpr hb0) hne
  have hdisj : Disjoint I W := by
    rw [Finset.disjoint_left]
    intro u hu
    rcases mem_map.mp hu with ⟨⟨u0, hu0⟩, _, rfl⟩
    exact hu0
  have hcard : I.card = (G.induce { u : V | u ∉ W }).indepNum := by
    rw [card_map, hS.card_eq]
  rw [← hcard]
  exact card_indep_add_threePacking_le_largestInducedForestSize G hI_indep hW hdisj

private lemma dist_getVert_le_sub {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (w : G.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ w.length → G.dist (w.getVert i) (w.getVert j) ≤ j - i := by
  intro i j hij hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : G.Adj (w.getVert (i + k)) (w.getVert (i + k + 1)) := by
      have := w.adj_getVert_succ (i := i + k) (by omega)
      simpa [Nat.add_assoc] using this
    have htri : G.dist (w.getVert i) (w.getVert (i + k + 1)) ≤
        G.dist (w.getVert i) (w.getVert (i + k)) + G.dist (w.getVert (i + k)) (w.getVert (i + k + 1)) :=
      (hconn (w.getVert i) (w.getVert (i + k))).dist_triangle_left (w.getVert (i + k + 1))
    have hdist1 : G.dist (w.getVert (i + k)) (w.getVert (i + k + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hstep
    have ih' := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    omega

theorem exists_diametral_geodesic [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ p : Fin (G.diam + 1) → V,
      (∀ i : Fin G.diam, G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ i j : Fin (G.diam + 1), i.val ≤ j.val → G.dist (p i) (p j) = j.val - i.val) ∧
      (∀ i j : Fin (G.diam + 1), i.val ≤ j.val →
        G.edist (p i) (p j) = ((j.val - i.val : ℕ) : ℕ∞)) := by
  have hne_top : G.ediam ≠ ⊤ := by
    obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
    rw [← huv, SimpleGraph.edist_ne_top_iff_reachable]
    exact hconn u v
  obtain ⟨u, v, huv_edist⟩ := G.exists_edist_eq_ediam_of_ne_top hne_top
  have huv_dist : G.dist u v = G.diam := by
    have hcoe : (G.dist u v : ℕ∞) = G.ediam := by
      rw [(hconn u v).coe_dist_eq_edist, huv_edist]
    simpa [SimpleGraph.diam] using congrArg ENat.toNat hcoe
  obtain ⟨w, _, hw_len⟩ := hconn.exists_path_of_dist u v
  have hw_diam : w.length = G.diam := hw_len.trans huv_dist
  let p : Fin (G.diam + 1) → V := fun i => w.getVert i.val
  have hp_adj : ∀ i : Fin G.diam, G.Adj (p i.castSucc) (p i.succ) := by
    intro i
    simpa [p] using w.adj_getVert_succ (i := i.val) (hw_diam.symm ▸ i.isLt)
  have hp_dist : ∀ i j : Fin (G.diam + 1), i.val ≤ j.val → G.dist (p i) (p j) = j.val - i.val := by
    intro i j hij
    have h0i : G.dist u (p i) ≤ i.val := by
      simpa [p, Walk.getVert_zero] using
        dist_getVert_le_sub hconn w (i := 0) (j := i.val) (Nat.zero_le _) (by omega)
    have hij_le : G.dist (p i) (p j) ≤ j.val - i.val :=
      dist_getVert_le_sub hconn w hij (by omega)
    have hjD : G.dist (p j) v ≤ G.diam - j.val := by
      have h := dist_getVert_le_sub hconn w (i := j.val) (j := w.length) (by omega) le_rfl
      rw [Walk.getVert_length, hw_diam] at h
      exact h
    have htri1 : G.dist u v ≤ G.dist u (p i) + G.dist (p i) v :=
      (hconn u (p i)).dist_triangle_left v
    have htri2 : G.dist (p i) v ≤ G.dist (p i) (p j) + G.dist (p j) v :=
      (hconn (p i) (p j)).dist_triangle_left v
    omega
  refine ⟨p, hp_adj, hp_dist, fun i j hij => ?_⟩
  rw [← (hconn (p i) (p j)).coe_dist_eq_edist, hp_dist i j hij]

private def greedyIdx (p : Fin (D + 1) → V) (I : Finset V) [DecidableEq V] : ℕ → ℕ
  | 0 => if h : 0 < D + 1 then (if p ⟨0, h⟩ ∈ I then 1 else 0) else 0
  | t + 1 =>
    let prev := greedyIdx p I t
    if h : prev + 3 < D + 1 then
      if p ⟨prev + 3, h⟩ ∈ I then prev + 4 else prev + 3
    else prev + 3

private lemma greedyIdx_le (p : Fin (D + 1) → V) (I : Finset V) [DecidableEq V] (t : ℕ) :
    greedyIdx p I t ≤ 4 * t + 1 := by
  induction t with
  | zero =>
    rw [greedyIdx]
    split_ifs <;> omega
  | succ t ih =>
    rw [greedyIdx]
    split_ifs <;> omega

private lemma greedyIdx_step (p : Fin (D + 1) → V) (I : Finset V) [DecidableEq V] (t : ℕ) :
    greedyIdx p I t + 3 ≤ greedyIdx p I (t + 1) := by
  rw [greedyIdx]
  split_ifs <;> omega

private lemma greedyIdx_gap (p : Fin (D + 1) → V) (I : Finset V) [DecidableEq V]
    {a b : ℕ} (hab : a < b) :
    greedyIdx p I a + 3 ≤ greedyIdx p I b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction k with
  | zero => exact greedyIdx_step p I a
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := greedyIdx_step p I (a + k + 1)
    have h3 : a + (k + 1) + 1 = a + k + 1 + 1 := by omega
    rw [h3]
    omega

private lemma greedyIdx_not_mem (G : SimpleGraph V) [DecidableEq V]
    {D : ℕ} (p : Fin (D + 1) → V)
    (hp_adj : ∀ i : Fin D, G.Adj (p i.castSucc) (p i.succ))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {t : ℕ} (ht : 4 * t + 1 ≤ D) :
    ∃ hlt : greedyIdx p I t < D + 1, p ⟨greedyIdx p I t, hlt⟩ ∉ I := by
  have hle : greedyIdx p I t ≤ 4 * t + 1 := greedyIdx_le p I t
  have hlt : greedyIdx p I t < D + 1 := by omega
  refine ⟨hlt, ?_⟩
  cases t with
  | zero =>
    have hD : 0 < D := by omega
    have h0 : 0 < D + 1 := Nat.zero_lt_succ D
    simp only [greedyIdx, h0, ↓reduceDIte]
    split_ifs with hmem
    · intro hmem1
      have hadj : G.Adj (p ⟨0, h0⟩) (p ⟨1, by omega⟩) := hp_adj ⟨0, hD⟩
      exact hI (mem_coe.mpr hmem) (mem_coe.mpr hmem1) hadj.ne hadj
    · exact hmem
  | succ t =>
    have hprev_le : greedyIdx p I t ≤ 4 * t + 1 := greedyIdx_le p I t
    have h3lt : greedyIdx p I t + 3 < D + 1 := by omega
    have h3ltD : greedyIdx p I t + 3 < D := by omega
    simp only [greedyIdx, h3lt, ↓reduceDIte]
    split_ifs with hmem
    · intro hmem4
      have hadj : G.Adj (p ⟨greedyIdx p I t + 3, h3lt⟩) (p ⟨greedyIdx p I t + 4, by omega⟩) :=
        hp_adj ⟨greedyIdx p I t + 3, h3ltD⟩
      exact hI (mem_coe.mpr hmem) (mem_coe.mpr hmem4) hadj.ne hadj
    · exact hmem

theorem indepNum_add_ceil_diam_div_four_le_largestInducedForestSize
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    G.indepNum + (G.diam + 3) / 4 ≤ G.largestInducedForestSize := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨p, hp_adj, _, hp_edist⟩ := exists_diametral_geodesic G hconn
  set r := (G.diam + 3) / 4
  have hr_bound : ∀ t : Fin r, 4 * t.val + 1 ≤ G.diam := by
    intro t
    have : t.val < (G.diam + 3) / 4 := t.isLt
    omega
  have hlt_all : ∀ t : Fin r, greedyIdx p I t.val < G.diam + 1 := fun t =>
    (greedyIdx_not_mem G p hp_adj hI.isIndepSet (hr_bound t)).1
  let f : Fin r → V := fun t => p ⟨greedyIdx p I t.val, hlt_all t⟩
  have hf_edist : ∀ a b : Fin r, a ≠ b → (3 : ℕ∞) ≤ G.edist (f a) (f b) := by
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hgap := greedyIdx_gap p I hlt
      have hle : (⟨greedyIdx p I a.val, hlt_all a⟩ : Fin (G.diam + 1)).val ≤
          (⟨greedyIdx p I b.val, hlt_all b⟩ : Fin (G.diam + 1)).val := by
        dsimp only; omega
      rw [hp_edist _ _ hle]
      dsimp only
      exact_mod_cast (by omega : 3 ≤ greedyIdx p I b.val - greedyIdx p I a.val)
    · have hgap := greedyIdx_gap p I hgt
      have hle : (⟨greedyIdx p I b.val, hlt_all b⟩ : Fin (G.diam + 1)).val ≤
          (⟨greedyIdx p I a.val, hlt_all a⟩ : Fin (G.diam + 1)).val := by
        dsimp only; omega
      rw [SimpleGraph.edist_comm, hp_edist _ _ hle]
      dsimp only
      exact_mod_cast (by omega : 3 ≤ greedyIdx p I a.val - greedyIdx p I b.val)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have h3 := hf_edist a b hne
    rw [hab, SimpleGraph.edist_self] at h3
    exact absurd h3 (by decide)
  let W : Finset V := Finset.univ.image f
  have hW_card : W.card = r := by
    rw [card_image_of_injective _ hf_inj, card_fin]
  have hW_pack : IsThreePacking G W := by
    intro u hu w hw huw
    rcases mem_image.mp hu with ⟨a, _, rfl⟩
    rcases mem_image.mp hw with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => huw (congrArg f h)
    exact hf_edist a b hab
  have hdisj : Disjoint I W := by
    rw [Finset.disjoint_right]
    intro u hu
    rcases mem_image.mp hu with ⟨t, _, rfl⟩
    exact (greedyIdx_not_mem G p hp_adj hI.isIndepSet (hr_bound t)).2
  have hbound := card_indep_add_threePacking_le_largestInducedForestSize G hI.isIndepSet hW_pack hdisj
  rwa [hI.card_eq, hW_card] at hbound

theorem ceil_div_four_eq_ceil_div_three_of_small_diam {D : ℕ}
    (hD : D = 0 ∨ D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 5 ∨ D = 6 ∨ D = 9) :
    (D + 3) / 4 = (D + 2) / 3 := by
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem indepNum_add_ceil_diam_div_three_le_of_small_diam
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hD : G.diam = 0 ∨ G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 ∨
      G.diam = 5 ∨ G.diam = 6 ∨ G.diam = 9) :
    G.indepNum + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  rw [← ceil_div_four_eq_ceil_div_three_of_small_diam hD]
  exact indepNum_add_ceil_diam_div_four_le_largestInducedForestSize G hconn

theorem wowii61_of_small_diam_conditional
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hD : G.diam = 0 ∨ G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 ∨
      G.diam = 5 ∨ G.diam = 6 ∨ G.diam = 9)
    (hFMS : SimpleGraph.residue G ≤ G.indepNum) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  have h := indepNum_add_ceil_diam_div_three_le_of_small_diam G hconn hD
  omega

structure InducedMatching [DecidableEq V] (G : SimpleGraph V) (k : ℕ) where
  a : Fin k → V
  b : Fin k → V
  A : Finset V
  B : Finset V
  A_eq : A = Finset.univ.image a
  B_eq : B = Finset.univ.image b
  A_card : A.card = k
  B_card : B.card = k
  disjoint_AB : Disjoint A B
  A_indep : G.IsIndepSet (A : Set V)
  B_indep : G.IsIndepSet (B : Set V)
  adj_iff : ∀ i j : Fin k, G.Adj (a i) (b j) ↔ i = j

theorem exists_diametral_monotone_threePackings_and_inducedMatching
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    let k := (G.diam + 2) / 3
    ∃ (W : Fin (k + 1) → Finset V) (M : InducedMatching G k),
      M.A = W ⟨k, Nat.lt_succ_self k⟩ ∧
      M.B = W ⟨0, Nat.zero_lt_succ k⟩ ∧
      (∀ r : Fin (k + 1), IsThreePacking G (W r) ∧ (W r).card = k ∧
        (G.induce { u : V | u ∉ W r }).indepNum + k ≤ G.largestInducedForestSize) := by
  have : Nonempty V := inferInstance
  have hdiam_pos : 1 ≤ G.diam := by
    have hne_top : G.ediam ≠ ⊤ := by
      obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
      rw [← huv, SimpleGraph.edist_ne_top_iff_reachable]
      exact hconn u v
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have h1 : (1 : ℕ∞) ≤ G.edist u v :=
      Order.one_le_iff_pos.mpr (G.edist_pos_of_ne huv)
    have hle : G.edist u v ≤ G.ediam := SimpleGraph.edist_le_ediam
    have h1' : (1 : ℕ∞) ≤ G.ediam := h1.trans hle
    have hcoe : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hne_top
    rw [← hcoe] at h1'
    exact_mod_cast h1'
  obtain ⟨p, hp_adj, hp_dist, hp_edist⟩ := exists_diametral_geodesic G hconn
  set k := (G.diam + 2) / 3
  have hk_bound : ∀ i : Fin k, 3 * i.val + 1 ≤ G.diam := by
    intro i
    have hi : i.val < (G.diam + 2) / 3 := i.isLt
    omega
  let pos (r : Fin (k + 1)) (i : Fin k) : Fin (G.diam + 1) :=
    ⟨if i.val < r.val then 3 * i.val else 3 * i.val + 1, by
      have := hk_bound i
      split_ifs <;> omega⟩
  have hpos_gap : ∀ (r : Fin (k + 1)) (i j : Fin k), i.val < j.val →
      (pos r i).val + 3 ≤ (pos r j).val := by
    intro r i j hij
    dsimp only [pos]
    split_ifs <;> omega
  let f (r : Fin (k + 1)) (i : Fin k) : V := p (pos r i)
  have hf_edist : ∀ (r : Fin (k + 1)) (i j : Fin k), i ≠ j →
      (3 : ℕ∞) ≤ G.edist (f r i) (f r j) := by
    intro r i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hgap := hpos_gap r i j hlt
      rw [hp_edist (pos r i) (pos r j) (by omega)]
      exact_mod_cast (by omega : 3 ≤ (pos r j).val - (pos r i).val)
    · have hgap := hpos_gap r j i hgt
      rw [SimpleGraph.edist_comm, hp_edist (pos r j) (pos r i) (by omega)]
      exact_mod_cast (by omega : 3 ≤ (pos r i).val - (pos r j).val)
  have hf_inj : ∀ r : Fin (k + 1), Function.Injective (f r) := by
    intro r i j hij
    by_contra hne
    have h3 := hf_edist r i j hne
    rw [hij, SimpleGraph.edist_self] at h3
    exact absurd h3 (by decide)
  let W : Fin (k + 1) → Finset V := fun r => Finset.univ.image (f r)
  have hW_pack : ∀ r : Fin (k + 1), IsThreePacking G (W r) := by
    intro r u hu w hw huw
    rcases mem_image.mp hu with ⟨i, _, rfl⟩
    rcases mem_image.mp hw with ⟨j, _, rfl⟩
    exact hf_edist r i j (fun h => huw (congrArg (f r) h))
  have hW_card : ∀ r : Fin (k + 1), (W r).card = k := by
    intro r
    rw [card_image_of_injective _ (hf_inj r), card_fin]
  let rk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let r0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hpos_rk : ∀ i : Fin k, (pos rk i).val = 3 * i.val := by
    intro i; simp [pos, rk, i.isLt]
  have hpos_r0 : ∀ i : Fin k, (pos r0 i).val = 3 * i.val + 1 := by
    intro i; simp [pos, r0]
  have hdisj_AB : Disjoint (W rk) (W r0) := by
    rw [Finset.disjoint_left]
    intro u huA huB
    rcases mem_image.mp huA with ⟨i, _, rfl⟩
    rcases mem_image.mp huB with ⟨j, _, hj⟩
    have hdist0 : G.dist (p (pos rk i)) (p (pos r0 j)) = 0 := by
      change G.dist (f rk i) (f r0 j) = 0
      rw [hj, SimpleGraph.dist_self]
    have hi := hpos_rk i
    have hj' := hpos_r0 j
    rcases le_total (pos rk i).val (pos r0 j).val with hle | hle
    · have h := hp_dist (pos rk i) (pos r0 j) hle
      omega
    · have h := hp_dist (pos r0 j) (pos rk i) hle
      rw [SimpleGraph.dist_comm] at hdist0
      omega
  have hadj_AB : ∀ i j : Fin k, G.Adj (f rk i) (f r0 j) ↔ i = j := by
    intro i j
    constructor
    · intro hadj
      have hdist1 : G.dist (p (pos rk i)) (p (pos r0 j)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      have hi := hpos_rk i
      have hj' := hpos_r0 j
      rcases le_total (pos rk i).val (pos r0 j).val with hle | hle
      · have h := hp_dist (pos rk i) (pos r0 j) hle
        exact Fin.ext (by omega)
      · have h := hp_dist (pos r0 j) (pos rk i) hle
        rw [SimpleGraph.dist_comm] at hdist1
        exact Fin.ext (by omega)
    · rintro rfl
      have hidx : 3 * i.val < G.diam := by have := hk_bound i; omega
      have h1 : pos rk i = (⟨3 * i.val, hidx⟩ : Fin G.diam).castSucc := by
        apply Fin.ext; simpa using hpos_rk i
      have h2 : pos r0 i = (⟨3 * i.val, hidx⟩ : Fin G.diam).succ := by
        apply Fin.ext; simpa using hpos_r0 i
      change G.Adj (p (pos rk i)) (p (pos r0 i))
      rw [h1, h2]
      exact hp_adj ⟨3 * i.val, hidx⟩
  let M : InducedMatching G k :=
    { a := f rk
      b := f r0
      A := W rk
      B := W r0
      A_eq := rfl
      B_eq := rfl
      A_card := hW_card rk
      B_card := hW_card r0
      disjoint_AB := hdisj_AB
      A_indep := (hW_pack rk).isIndepSet
      B_indep := (hW_pack r0).isIndepSet
      adj_iff := hadj_AB }
  refine ⟨W, M, rfl, rfl, fun r => ⟨hW_pack r, hW_card r, ?_⟩⟩
  rw [← hW_card r]
  exact indepNum_compl_add_card_le_largestInducedForestSize G (W r) (hW_pack r)

theorem wowii61_of_imr_premise
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hIMR : ∀ M : InducedMatching G ((G.diam + 2) / 3),
      SimpleGraph.residue G ≤
        max (G.induce { u : V | u ∉ M.A }).indepNum
            (G.induce { u : V | u ∉ M.B }).indepNum) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  obtain ⟨W, M, hA, hB, hW⟩ :=
    exists_diametral_monotone_threePackings_and_inducedMatching G hconn
  have h1 := hIMR M
  rcases le_max_iff.mp h1 with hleA | hleB
  · have hbound := (hW ⟨(G.diam + 2) / 3, Nat.lt_succ_self _⟩).2.2
    rw [← hA] at hbound
    omega
  · have hbound := (hW ⟨0, Nat.zero_lt_succ _⟩).2.2
    rw [← hB] at hbound
    omega

theorem wowii61_of_monotone_imr_premise
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hMono : ∀ W : Fin ((G.diam + 2) / 3 + 1) → Finset V,
      (∀ r, IsThreePacking G (W r) ∧ (W r).card = (G.diam + 2) / 3) →
      ∃ r, SimpleGraph.residue G ≤ (G.induce { u : V | u ∉ W r }).indepNum) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  obtain ⟨W, _, _, _, hW⟩ :=
    exists_diametral_monotone_threePackings_and_inducedMatching G hconn
  obtain ⟨r, hr⟩ := hMono W (fun r => ⟨(hW r).1, (hW r).2.1⟩)
  have hbound := (hW r).2.2
  omega

private lemma adj_both_of_distinct_in_pair {G : SimpleGraph V} {a b x y z : V}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hxy : x ≠ y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) : G.Adj a z ∧ G.Adj b z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨hxz, hyz⟩
  · exact ⟨hyz, hxz⟩
  · exact absurd rfl hxy

private lemma third_eq_first_of_pair {a b x y z : V}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b)
    (hxy : x ≠ y) (hyz : y ≠ z) : z = x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hyz

private lemma isAcyclic_induce_union_pair_of_at_most_one_common [DecidableEq V]
    (G : SimpleGraph V) {I : Finset V} {a b : V}
    (hI : G.IsIndepSet (I : Set V)) (hnab : ¬ G.Adj a b)
    (hcommon : ∀ x ∈ I, ∀ y ∈ I, G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) :
    (G.induce ((insert a (insert b I) : Finset V) : Set V)).IsAcyclic := by
  intro u c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup_e : c.edges.Nodup := hc.edges_nodup
  have hnodup_s : c.support.tail.Nodup := hc.support_nodup
  have mem_ab_of_not_I : ∀ x : { z : V // z ∈ (insert a (insert b I) : Finset V) },
      x.1 ∉ I → x.1 = a ∨ x.1 = b := by
    intro x hx
    rcases mem_insert.mp (mem_coe.mp x.2) with h | h
    · exact Or.inl h
    · exact Or.inr ((mem_insert.mp h).resolve_right hx)
  have pair_adj_imp : ∀ x y : { z : V // z ∈ (insert a (insert b I) : Finset V) },
      G.Adj x.1 y.1 → (x.1 ∈ I ↔ y.1 ∉ I) := by
    intro x y hxy
    constructor
    · intro hx hy
      exact hI (mem_coe.mpr hx) (mem_coe.mpr hy) hxy.ne hxy
    · intro hy_not
      by_contra hx_not
      have hx_ab := mem_ab_of_not_I x hx_not
      have hy_ab := mem_ab_of_not_I y hy_not
      rcases hx_ab with hx' | hx' <;> rcases hy_ab with hy' | hy'
      · exact hxy.ne (hx'.trans hy'.symm)
      · rw [hx', hy'] at hxy; exact hnab hxy
      · rw [hx', hy'] at hxy; exact hnab hxy.symm
      · exact hxy.ne (hx'.trans hy'.symm)
  match c with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons (u := v₀) (v := v₁) h01 (.cons (v := v₂) h12 (.cons (v := v₃) h23 rest)) =>
    have h01' : G.Adj v₀.1 v₁.1 := h01
    have h12' : G.Adj v₁.1 v₂.1 := h12
    have h23' : G.Adj v₂.1 v₃.1 := h23
    cases rest with
    | nil =>
      have h1 := pair_adj_imp v₀ v₁ h01'
      have h2 := pair_adj_imp v₁ v₂ h12'
      have h3 := pair_adj_imp v₂ v₀ h23'
      tauto
    | @cons _ v₄ _ h34 rest' =>
      have h34' : G.Adj v₃.1 v₄.1 := h34
      simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup_e
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons,
        not_or] at hnodup_s
      have hv0_ne_v2 : v₀.1 ≠ v₂.1 := by
        intro h; exact hnodup_e.1.1 (by rw [Subtype.ext h]; exact Sym2.eq_swap)
      have hv1_ne_v3 : v₁.1 ≠ v₃.1 := fun h => hnodup_s.1.2.1 (Subtype.ext h)
      have hv2_ne_v4 : v₂.1 ≠ v₄.1 := by
        intro h; exact hnodup_e.2.2.1.1 (by rw [Subtype.ext h]; exact Sym2.eq_swap)
      by_cases hv0I : v₀.1 ∈ I
      · have hv1_notI : v₁.1 ∉ I := (pair_adj_imp v₀ v₁ h01').mp hv0I
        have hv2I : v₂.1 ∈ I := (pair_adj_imp v₂ v₁ h12'.symm).mpr hv1_notI
        have hv3_notI : v₃.1 ∉ I := (pair_adj_imp v₂ v₃ h23').mp hv2I
        have hv4I : v₄.1 ∈ I := (pair_adj_imp v₄ v₃ h34'.symm).mpr hv3_notI
        have hv1_ab := mem_ab_of_not_I v₁ hv1_notI
        have hv3_ab := mem_ab_of_not_I v₃ hv3_notI
        have ⟨hv2_a, hv2_b⟩ := adj_both_of_distinct_in_pair hv1_ab hv3_ab hv1_ne_v3 h12' h23'.symm
        cases rest' with
        | nil =>
          have ⟨hv0_a, hv0_b⟩ := adj_both_of_distinct_in_pair hv1_ab hv3_ab hv1_ne_v3 h01'.symm h34'
          exact hv0_ne_v2 (hcommon v₀.1 hv0I v₂.1 hv2I hv0_a hv0_b hv2_a hv2_b)
        | @cons _ v₅ _ h45 rest'' =>
          have h45' : G.Adj v₄.1 v₅.1 := h45
          have hv5_notI : v₅.1 ∉ I := (pair_adj_imp v₄ v₅ h45').mp hv4I
          have hv5_ab := mem_ab_of_not_I v₅ hv5_notI
          have hv3_ne_v5 : v₃.1 ≠ v₅.1 := by
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hnodup_e
            intro h
            exact hnodup_e.2.2.2.1.1 (by rw [Subtype.ext h]; exact Sym2.eq_swap)
          have hv5_eq_v1 : v₅ = v₁ :=
            Subtype.ext (third_eq_first_of_pair hv1_ab hv3_ab hv5_ab hv1_ne_v3 hv3_ne_v5)
          simp only [Walk.support_cons, List.mem_cons, not_or] at hnodup_s
          exact hnodup_s.1.2.2.2 (hv5_eq_v1 ▸ rest''.start_mem_support)
      · have hv1I : v₁.1 ∈ I := (pair_adj_imp v₁ v₀ h01'.symm).mpr hv0I
        have hv2_notI : v₂.1 ∉ I := (pair_adj_imp v₁ v₂ h12').mp hv1I
        have hv3I : v₃.1 ∈ I := (pair_adj_imp v₃ v₂ h23'.symm).mpr hv2_notI
        have hv4_notI : v₄.1 ∉ I := (pair_adj_imp v₃ v₄ h34').mp hv3I
        have hv0_ab := mem_ab_of_not_I v₀ hv0I
        have hv2_ab := mem_ab_of_not_I v₂ hv2_notI
        have hv4_ab := mem_ab_of_not_I v₄ hv4_notI
        have hv4_eq_v0 : v₄.1 = v₀.1 :=
          third_eq_first_of_pair hv0_ab hv2_ab hv4_ab hv0_ne_v2 hv2_ne_v4
        have ⟨hv1_a, hv1_b⟩ := adj_both_of_distinct_in_pair hv0_ab hv2_ab hv0_ne_v2 h01' h12'.symm
        have h03 : G.Adj v₀.1 v₃.1 := by rw [← hv4_eq_v0]; exact h34'.symm
        have ⟨hv3_a, hv3_b⟩ := adj_both_of_distinct_in_pair hv0_ab hv2_ab hv0_ne_v2 h03 h23'
        exact hv1_ne_v3 (hcommon v₁.1 hv1I v₃.1 hv3I hv1_a hv1_b hv3_a hv3_b)

theorem diam_four_tight_anatomy [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (htight : G.largestInducedForestSize ≤ G.indepNum + 1)
    {I : Finset V} (hI : G.IsNIndepSet G.indepNum I)
    {u w : V} (hd : G.dist u w = 4) :
    u ∈ I ∧ w ∈ I ∧
    Disjoint (G.neighborFinset u) (G.neighborFinset w) ∧
    (∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset w, ¬ G.Adj a b) ∧
    (∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset w,
      2 ≤ ((G.neighborFinset a ∩ G.neighborFinset b) ∩ I).card) := by
  have hed : G.edist u w = (4 : ℕ∞) := by
    rw [← (hconn u w).coe_dist_eq_edist, hd]
    rfl
  have huw_ne : u ≠ w := by
    intro h; subst h; simp at hd
  obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist u w
  have hp4 : p.length = 4 := hp_len.trans hd
  have hp_end : p.getVert 4 = w := by
    rw [← hp4, Walk.getVert_length]
  have huI : u ∈ I := by
    by_contra hu_not
    set v₃ := p.getVert 3
    have hv₃_adj_w : G.Adj v₃ w := by
      have h := p.adj_getVert_succ (i := 3) (by omega)
      simpa [v₃, hp_end] using h
    have hd_u_v3 : G.dist u v₃ = 3 := by
      have hle1 : G.dist u v₃ ≤ 3 := by
        simpa [v₃, Walk.getVert_zero] using
          dist_getVert_le_sub hconn p (i := 0) (j := 3) (by omega) (by omega)
      have htri : G.dist u w ≤ G.dist u v₃ + G.dist v₃ w :=
        (hconn u v₃).dist_triangle_left w
      have h1 : G.dist v₃ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv₃_adj_w
      omega
    have hed_u_v3 : (3 : ℕ∞) ≤ G.edist u v₃ := by
      rw [← (hconn u v₃).coe_dist_eq_edist, hd_u_v3]
      exact le_rfl
    have hpair : ∃ z, z ∉ I ∧ u ≠ z ∧ (3 : ℕ∞) ≤ G.edist u z := by
      by_cases hv3I : v₃ ∈ I
      · have hw_not : w ∉ I := fun hwI =>
          hI.isIndepSet (mem_coe.mpr hv3I) (mem_coe.mpr hwI) hv₃_adj_w.ne hv₃_adj_w
        exact ⟨w, hw_not, huw_ne, by rw [hed]; decide⟩
      · have huv3 : u ≠ v₃ := by intro h; rw [h, SimpleGraph.dist_self] at hd_u_v3; omega
        exact ⟨v₃, hv3I, huv3, hed_u_v3⟩
    rcases hpair with ⟨z, hz_not, huz, h3⟩
    let W : Finset V := {u, z}
    have hW_pack : IsThreePacking G W := by
      intro x hx y hy hxy
      simp only [W, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h3
      · exact SimpleGraph.edist_comm ▸ h3
      · exact absurd rfl hxy
    have hdisj : Disjoint I W := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [W, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hW_card : W.card = 2 := card_pair huz
    have hbound :=
      card_indep_add_threePacking_le_largestInducedForestSize G hI.isIndepSet hW_pack hdisj
    rw [hI.card_eq, hW_card] at hbound
    omega
  have hwI : w ∈ I := by
    by_contra hw_not
    set v₁ := p.getVert 1
    have hu_adj_v1 : G.Adj u v₁ := by
      have h := p.adj_getVert_succ (i := 0) (by omega)
      simpa [v₁, Walk.getVert_zero] using h
    have hd_v1_w : G.dist v₁ w = 3 := by
      have hle1 : G.dist v₁ w ≤ 3 := by
        have h := dist_getVert_le_sub hconn p (i := 1) (j := 4) (by omega) (by omega)
        simpa [v₁, hp_end] using h
      have htri : G.dist u w ≤ G.dist u v₁ + G.dist v₁ w :=
        (hconn u v₁).dist_triangle_left w
      have h1 : G.dist u v₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu_adj_v1
      omega
    have hed_w_v1 : (3 : ℕ∞) ≤ G.edist w v₁ := by
      rw [SimpleGraph.edist_comm, ← (hconn v₁ w).coe_dist_eq_edist, hd_v1_w]
      exact le_rfl
    have hv1_not : v₁ ∉ I := fun hv1I =>
      hI.isIndepSet (mem_coe.mpr huI) (mem_coe.mpr hv1I) hu_adj_v1.ne hu_adj_v1
    have hwv1 : w ≠ v₁ := by intro h; rw [← h, SimpleGraph.dist_self] at hd_v1_w; omega
    let W : Finset V := {w, v₁}
    have hW_pack : IsThreePacking G W := by
      intro x hx y hy hxy
      simp only [W, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hed_w_v1
      · exact SimpleGraph.edist_comm ▸ hed_w_v1
      · exact absurd rfl hxy
    have hdisj : Disjoint I W := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [W, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hW_card : W.card = 2 := card_pair hwv1
    have hbound :=
      card_indep_add_threePacking_le_largestInducedForestSize G hI.isIndepSet hW_pack hdisj
    rw [hI.card_eq, hW_card] at hbound
    omega
  have hdisj_N : Disjoint (G.neighborFinset u) (G.neighborFinset w) := by
    rw [Finset.disjoint_left]
    intro a hau haw
    rw [SimpleGraph.mem_neighborFinset] at hau haw
    have htri : G.dist u w ≤ G.dist u a + G.dist a w := (hconn u a).dist_triangle_left w
    have h1 : G.dist u a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hau
    have h2 : G.dist a w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr haw.symm
    omega
  have hno_edge : ∀ a ∈ G.neighborFinset u, ∀ b ∈ G.neighborFinset w, ¬ G.Adj a b := by
    intro a hau b hbw hab
    rw [SimpleGraph.mem_neighborFinset] at hau hbw
    have htri1 : G.dist u w ≤ G.dist u a + G.dist a w := (hconn u a).dist_triangle_left w
    have htri2 : G.dist a w ≤ G.dist a b + G.dist b w := (hconn a b).dist_triangle_left w
    have h1 : G.dist u a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hau
    have h2 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
    have h3 : G.dist b w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hbw.symm
    omega
  refine ⟨huI, hwI, hdisj_N, hno_edge, ?_⟩
  intro a hau b hbw
  by_contra hlt
  have hle1 : ((G.neighborFinset a ∩ G.neighborFinset b) ∩ I).card ≤ 1 := by omega
  have hcommon : ∀ x ∈ I, ∀ y ∈ I, G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y := by
    intro x hx y hy hax hbx hay hby
    have hx' : x ∈ (G.neighborFinset a ∩ G.neighborFinset b) ∩ I := by
      simp [mem_inter, SimpleGraph.mem_neighborFinset, hax, hbx, hx]
    have hy' : y ∈ (G.neighborFinset a ∩ G.neighborFinset b) ∩ I := by
      simp [mem_inter, SimpleGraph.mem_neighborFinset, hay, hby, hy]
    exact Finset.card_le_one.mp hle1 x hx' y hy'
  have hau' : G.Adj u a := (G.mem_neighborFinset u a).mp hau
  have hbw' : G.Adj w b := (G.mem_neighborFinset w b).mp hbw
  have haI : a ∉ I := fun ha => hI.isIndepSet (mem_coe.mpr huI) (mem_coe.mpr ha) hau'.ne hau'
  have hbI : b ∉ I := fun hb => hI.isIndepSet (mem_coe.mpr hwI) (mem_coe.mpr hb) hbw'.ne hbw'
  have hab : a ≠ b := fun h => (Finset.disjoint_left.mp hdisj_N) hau (h ▸ hbw)
  have hnab : ¬ G.Adj a b := hno_edge a hau b hbw
  have hacyc :=
    isAcyclic_induce_union_pair_of_at_most_one_common G hI.isIndepSet hnab hcommon
  have hcard_le := card_le_largestInducedForestSize G hacyc
  have ha_not : a ∉ insert b I := by simp [hab, haI]
  rw [card_insert_of_notMem ha_not, card_insert_of_notMem hbI, hI.card_eq] at hcard_le
  omega

end WOWII61.PackingForest

namespace WOWII61.PackingBound

open SimpleGraph Finset WOWII61.PackingForest

section TerminalPairs

variable {V : Type*}

structure TerminalPairs [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (V × V)) : Prop where
  pos_deg : ∀ p ∈ T, 0 < G.degree p.1 ∧ 0 < G.degree p.2
  within_pair : ∀ p ∈ T, (4 : ℕ∞) ≤ G.edist p.1 p.2
  between_pairs : ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
    (3 : ℕ∞) ≤ G.edist p.1 q.1 ∧ (3 : ℕ∞) ≤ G.edist p.1 q.2 ∧
    (3 : ℕ∞) ≤ G.edist p.2 q.1 ∧ (3 : ℕ∞) ≤ G.edist p.2 q.2

def addPairs (G : SimpleGraph V) (T : Finset (V × V)) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet { e : Sym2 V | ∃ p ∈ T, e = s(p.1, p.2) }

theorem TerminalPairs.ne_of_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (V × V)}
    (hT : TerminalPairs G T) {p : V × V} (hp : p ∈ T) : p.1 ≠ p.2 := by
  intro heq
  have h4 := hT.within_pair p hp
  rw [heq, SimpleGraph.edist_self] at h4
  exact absurd h4 (by decide)

theorem TerminalPairs.edist_ge_three_of_terminals [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : Finset (V × V)}
    (hT : TerminalPairs G T) {p q : V × V} (hp : p ∈ T) (hq : q ∈ T)
    {u w : V} (hu : u = p.1 ∨ u = p.2) (hw : w = q.1 ∨ w = q.2) (huw : u ≠ w) :
    (3 : ℕ∞) ≤ G.edist u w := by
  by_cases hpq : p = q
  · subst hpq
    have h4 : (4 : ℕ∞) ≤ G.edist p.1 p.2 := hT.within_pair p hp
    have h34 : (3 : ℕ∞) ≤ 4 := by decide
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl huw
    · exact h34.trans h4
    · rw [SimpleGraph.edist_comm]; exact h34.trans h4
    · exact absurd rfl huw
  · obtain ⟨h11, h12, h21, h22⟩ := hT.between_pairs p hp q hq hpq
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact h11
    · exact h12
    · exact h21
    · exact h22

theorem addPairs_isIndepSet_iff {G : SimpleGraph V} {T : Finset (V × V)}
    (hne : ∀ p ∈ T, p.1 ≠ p.2) (I : Finset V) :
    (addPairs G T).IsIndepSet (I : Set V) ↔
      G.IsIndepSet (I : Set V) ∧ ∀ p ∈ T, ¬ (p.1 ∈ I ∧ p.2 ∈ I) := by
  constructor
  · intro hI
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab hadj
      exact hI ha hb hab (Or.inl hadj)
    · intro p hp ⟨h1, h2⟩
      have hadj : (addPairs G T).Adj p.1 p.2 :=
        Or.inr ⟨⟨p, hp, rfl⟩, hne p hp⟩
      exact hI (mem_coe.mpr h1) (mem_coe.mpr h2) (hne p hp) hadj
  · rintro ⟨hG, hT⟩ a ha b hb hab hadj
    rw [addPairs, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj with hGab | ⟨⟨p, hp, heq⟩, _⟩
    · exact hG ha hb hab hGab
    · rw [Sym2.eq_iff] at heq
      rw [mem_coe] at ha hb
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hT p hp ⟨ha, hb⟩
      · exact hT p hp ⟨hb, ha⟩

def SatisfiesTerminalPairProperty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ T : Finset (V × V), TerminalPairs G T →
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      (∀ p ∈ T, ¬ (p.1 ∈ I ∧ p.2 ∈ I)) ∧
      SimpleGraph.residue G ≤ I.card

end TerminalPairs

section DiametralBlockPacking

variable {V : Type*}

theorem one_le_diam_of_connected [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) : 1 ≤ G.diam := by
  have : Nonempty V := inferInstance
  have hne_top : G.ediam ≠ ⊤ := by
    obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
    rw [← huv, SimpleGraph.edist_ne_top_iff_reachable]
    exact hconn u v
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have h1 : (1 : ℕ∞) ≤ G.edist u v :=
    Order.one_le_iff_pos.mpr (G.edist_pos_of_ne huv)
  have hle : G.edist u v ≤ G.ediam := SimpleGraph.edist_le_ediam
  have h1' : (1 : ℕ∞) ≤ G.ediam := h1.trans hle
  have hcoe : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hne_top
  rw [← hcoe] at h1'
  exact_mod_cast h1'

private lemma block_end_le_diam {D j : ℕ}
    (hj : j < ((2 * D + 6) / 7) / 2) : 7 * j + 4 ≤ D := by
  omega

private lemma tail_end_le_diam {D : ℕ}
    (hodd : ((2 * D + 6) / 7) % 2 = 1) :
    7 * (((2 * D + 6) / 7) / 2) + 1 ≤ D := by
  omega

private def blockPickIdx [DecidableEq V] {D : ℕ}
    (p : Fin (D + 1) → V) (I : Finset V) (k : Fin ((2 * D + 6) / 7)) : Fin (D + 1) :=
  let t := (2 * D + 6) / 7
  let h := t / 2
  let j := k.val / 2
  if hj : j < h then
    have hj4 : 7 * j + 4 ≤ D := block_end_le_diam hj
    if k.val % 2 = 0 then
      if p ⟨7 * j, by omega⟩ ∈ I then ⟨7 * j + 1, by omega⟩ else ⟨7 * j, by omega⟩
    else
      if p ⟨7 * j, by omega⟩ ∈ I then ⟨7 * j + 4, by omega⟩
      else if p ⟨7 * j + 3, by omega⟩ ∈ I then ⟨7 * j + 4, by omega⟩
      else ⟨7 * j + 3, by omega⟩
  else
    have hodd : t % 2 = 1 := by omega
    have htail : 7 * h + 1 ≤ D := tail_end_le_diam hodd
    if p ⟨7 * h, by omega⟩ ∈ I then ⟨7 * h + 1, by omega⟩ else ⟨7 * h, by omega⟩

private lemma blockPickIdx_lower [DecidableEq V] {D : ℕ}
    (p : Fin (D + 1) → V) (I : Finset V) (k : Fin ((2 * D + 6) / 7)) :
    7 * (k.val / 2) ≤ (blockPickIdx p I k).val := by
  have hk := k.isLt
  unfold blockPickIdx
  dsimp only
  split_ifs <;> dsimp only <;> omega

private lemma blockPickIdx_upper_of_lt [DecidableEq V] {D : ℕ}
    (p : Fin (D + 1) → V) (I : Finset V) (k : Fin ((2 * D + 6) / 7))
    (hj : k.val / 2 < ((2 * D + 6) / 7) / 2) :
    (blockPickIdx p I k).val ≤ 7 * (k.val / 2) + 4 := by
  unfold blockPickIdx
  dsimp only
  rw [dif_pos hj]
  split_ifs <;> dsimp only <;> omega

private lemma blockPickIdx_gap [DecidableEq V] {D : ℕ}
    (p : Fin (D + 1) → V) (I : Finset V)
    {a b : Fin ((2 * D + 6) / 7)} (hab : a.val < b.val) :
    (blockPickIdx p I a).val + 3 ≤ (blockPickIdx p I b).val := by
  by_cases hdiv : a.val / 2 = b.val / 2
  · have hja : a.val / 2 < ((2 * D + 6) / 7) / 2 := by
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      omega
    have hjb : b.val / 2 < ((2 * D + 6) / 7) / 2 := hdiv ▸ hja
    have ha_mod : a.val % 2 = 0 := by omega
    have hb_mod : b.val % 2 = 1 := by omega
    have hj4 : 7 * (a.val / 2) + 4 ≤ D := block_end_le_diam hja
    have hpt_eq : (⟨7 * (a.val / 2), by omega⟩ : Fin (D + 1)) =
        ⟨7 * (b.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
    unfold blockPickIdx
    dsimp only
    rw [dif_pos hja, dif_pos hjb, if_pos ha_mod, if_neg (by omega : ¬ b.val % 2 = 0)]
    rw [← hpt_eq]
    by_cases hmem : p ⟨7 * (a.val / 2), by omega⟩ ∈ I
    · rw [if_pos hmem, if_pos hmem]
      dsimp only
      omega
    · rw [if_neg hmem, if_neg hmem]
      split_ifs <;> dsimp only <;> omega
  · have hlt_div : a.val / 2 < b.val / 2 := by omega
    have hja : a.val / 2 < ((2 * D + 6) / 7) / 2 := by
      have hb_lt := b.isLt
      omega
    have hup := blockPickIdx_upper_of_lt p I a hja
    have hlo := blockPickIdx_lower p I b
    omega

private lemma blockPickIdx_not_mem [DecidableEq V] {D : ℕ}
    (G : SimpleGraph V) (p : Fin (D + 1) → V)
    (hp_adj : ∀ i : Fin D, G.Adj (p i.castSucc) (p i.succ))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI_pairs : ∀ j : Fin (((2 * D + 6) / 7) / 2),
      ¬ (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩ ∈ I ∧
         p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩ ∈ I))
    (k : Fin ((2 * D + 6) / 7)) :
    p (blockPickIdx p I k) ∉ I := by
  unfold blockPickIdx
  dsimp only
  split_ifs with hj hmod hmem0 hmem0' hmem3 htailmem
  ·
    have hj4 : 7 * (k.val / 2) + 4 ≤ D := block_end_le_diam hj
    have hadj : G.Adj (p ⟨7 * (k.val / 2), by omega⟩) (p ⟨7 * (k.val / 2) + 1, by omega⟩) :=
      hp_adj ⟨7 * (k.val / 2), by omega⟩
    exact fun h1 => hI (mem_coe.mpr hmem0) (mem_coe.mpr h1) hadj.ne hadj
  ·
    exact hmem0
  ·
    exact fun h4 => hI_pairs ⟨k.val / 2, hj⟩ ⟨hmem0', h4⟩
  ·
    have hj4 : 7 * (k.val / 2) + 4 ≤ D := block_end_le_diam hj
    have hadj : G.Adj (p ⟨7 * (k.val / 2) + 3, by omega⟩) (p ⟨7 * (k.val / 2) + 4, by omega⟩) :=
      hp_adj ⟨7 * (k.val / 2) + 3, by omega⟩
    exact fun h4 => hI (mem_coe.mpr hmem3) (mem_coe.mpr h4) hadj.ne hadj
  ·
    exact hmem3
  ·
    have hodd : ((2 * D + 6) / 7) % 2 = 1 := by omega
    have htail : 7 * (((2 * D + 6) / 7) / 2) + 1 ≤ D := tail_end_le_diam hodd
    have hadj : G.Adj (p ⟨7 * (((2 * D + 6) / 7) / 2), by omega⟩)
        (p ⟨7 * (((2 * D + 6) / 7) / 2) + 1, by omega⟩) :=
      hp_adj ⟨7 * (((2 * D + 6) / 7) / 2), by omega⟩
    exact fun h1 => hI (mem_coe.mpr htailmem) (mem_coe.mpr h1) hadj.ne hadj
  ·
    exact htailmem

theorem exists_threePacking_of_diametral_pairs_avoiding [DecidableEq V]
    {D : ℕ} (G : SimpleGraph V) (p : Fin (D + 1) → V)
    (hp_adj : ∀ i : Fin D, G.Adj (p i.castSucc) (p i.succ))
    (hp_edist : ∀ i j : Fin (D + 1), i.val ≤ j.val →
      G.edist (p i) (p j) = ((j.val - i.val : ℕ) : ℕ∞))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI_pairs : ∀ j : Fin (((2 * D + 6) / 7) / 2),
      ¬ (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩ ∈ I ∧
         p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩ ∈ I)) :
    ∃ W : Finset V,
      IsThreePacking G W ∧ Disjoint I W ∧ W.card = (2 * D + 6) / 7 := by
  let f : Fin ((2 * D + 6) / 7) → V := fun k => p (blockPickIdx p I k)
  have hf_edist : ∀ a b : Fin ((2 * D + 6) / 7), a ≠ b → (3 : ℕ∞) ≤ G.edist (f a) (f b) := by
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hgap := blockPickIdx_gap p I hlt
      rw [hp_edist _ _ (by omega)]
      exact_mod_cast (by omega : 3 ≤ (blockPickIdx p I b).val - (blockPickIdx p I a).val)
    · have hgap := blockPickIdx_gap p I hgt
      rw [SimpleGraph.edist_comm, hp_edist _ _ (by omega)]
      exact_mod_cast (by omega : 3 ≤ (blockPickIdx p I a).val - (blockPickIdx p I b).val)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have h3 := hf_edist a b hne
    rw [hab, SimpleGraph.edist_self] at h3
    exact absurd h3 (by decide)
  let W : Finset V := Finset.univ.image f
  refine ⟨W, ?_, ?_, ?_⟩
  · intro u hu w hw huw
    rcases mem_image.mp hu with ⟨a, _, rfl⟩
    rcases mem_image.mp hw with ⟨b, _, rfl⟩
    exact hf_edist a b (fun h => huw (congrArg f h))
  · rw [Finset.disjoint_right]
    intro u hu
    rcases mem_image.mp hu with ⟨k, _, rfl⟩
    exact blockPickIdx_not_mem G p hp_adj hI hI_pairs k
  · rw [card_image_of_injective _ hf_inj, card_fin]

theorem card_add_two_diam_add_six_div_seven_le_largestInducedForestSize
    [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (p : Fin (G.diam + 1) → V)
    (hp_adj : ∀ i : Fin G.diam, G.Adj (p i.castSucc) (p i.succ))
    (hp_edist : ∀ i j : Fin (G.diam + 1), i.val ≤ j.val →
      G.edist (p i) (p j) = ((j.val - i.val : ℕ) : ℕ∞))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI_pairs : ∀ j : Fin (((2 * G.diam + 6) / 7) / 2),
      ¬ (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩ ∈ I ∧
         p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩ ∈ I)) :
    I.card + (2 * G.diam + 6) / 7 ≤ G.largestInducedForestSize := by
  obtain ⟨W, hW_pack, hdisj, hW_card⟩ :=
    exists_threePacking_of_diametral_pairs_avoiding G p hp_adj hp_edist hI hI_pairs
  have hbound := card_indep_add_threePacking_le_largestInducedForestSize G hI hW_pack hdisj
  rwa [hW_card] at hbound

theorem diametral_pairs_valid [Fintype V] [DecidableEq V]
    {D : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (p : Fin (D + 1) → V)
    (hp_adj : ∀ i : Fin D, G.Adj (p i.castSucc) (p i.succ))
    (hp_edist : ∀ i j : Fin (D + 1), i.val ≤ j.val →
      G.edist (p i) (p j) = ((j.val - i.val : ℕ) : ℕ∞)) :
    let h := ((2 * D + 6) / 7) / 2
    let pairOf : Fin h → V × V := fun j =>
      (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩,
       p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩)
    TerminalPairs G (Finset.univ.image pairOf) := by
  intro h pairOf
  have edist_ge_of_abs : ∀ (a b : Fin (D + 1)) (m : ℕ),
      (a.val + m ≤ b.val ∨ b.val + m ≤ a.val) → (m : ℕ∞) ≤ G.edist (p a) (p b) := by
    intro a b m hsep
    rcases hsep with h1 | h2
    · rw [hp_edist a b (by omega)]
      exact_mod_cast (by omega : m ≤ b.val - a.val)
    · rw [SimpleGraph.edist_comm, hp_edist b a (by omega)]
      exact_mod_cast (by omega : m ≤ a.val - b.val)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases mem_image.mp hq with ⟨j, _, rfl⟩
    have hj4 : 7 * j.val + 4 ≤ D := block_end_le_diam j.isLt
    have hadj1 : G.Adj (p ⟨7 * j.val, by omega⟩) (p ⟨7 * j.val + 1, by omega⟩) :=
      hp_adj ⟨7 * j.val, by omega⟩
    have hadj2 : G.Adj (p ⟨7 * j.val + 4, by omega⟩) (p ⟨7 * j.val + 3, by omega⟩) :=
      (hp_adj ⟨7 * j.val + 3, by omega⟩).symm
    exact ⟨Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj1⟩,
           Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj2⟩⟩
  · intro q hq
    rcases mem_image.mp hq with ⟨j, _, rfl⟩
    exact edist_ge_of_abs _ _ 4 (Or.inl (by dsimp only; omega))
  · intro q₁ hq₁ q₂ hq₂ hne
    rcases mem_image.mp hq₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hq₂ with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun heq => hne (congrArg pairOf heq)
    have hval : j₁.val < j₂.val ∨ j₂.val < j₁.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hjne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact edist_ge_of_abs _ _ 3 (by rcases hval with hlt | hgt <;> [left; right] <;> dsimp only <;> omega)
    · exact edist_ge_of_abs _ _ 3 (by rcases hval with hlt | hgt <;> [left; right] <;> dsimp only <;> omega)
    · exact edist_ge_of_abs _ _ 3 (by rcases hval with hlt | hgt <;> [left; right] <;> dsimp only <;> omega)
    · exact edist_ge_of_abs _ _ 3 (by rcases hval with hlt | hgt <;> [left; right] <;> dsimp only <;> omega)

theorem uniform_diam_bound_of_pair_property
    [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hPair : SatisfiesTerminalPairProperty G) :
    SimpleGraph.residue G + (2 * G.diam + 6) / 7 ≤ G.largestInducedForestSize := by
  obtain ⟨p, hp_adj, _, hp_edist⟩ := exists_diametral_geodesic G hconn
  let h := ((2 * G.diam + 6) / 7) / 2
  let pairOf : Fin h → V × V := fun j =>
    (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩,
     p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩)
  let T : Finset (V × V) := Finset.univ.image pairOf
  have hT : TerminalPairs G T := diametral_pairs_valid G p hp_adj hp_edist
  obtain ⟨I, hI_indep, hI_avoid, hI_card⟩ := hPair T hT
  have hI_pairs : ∀ j : Fin h,
      ¬ (p ⟨7 * j.val, by have := block_end_le_diam j.isLt; omega⟩ ∈ I ∧
         p ⟨7 * j.val + 4, by have := block_end_le_diam j.isLt; omega⟩ ∈ I) := by
    intro j
    exact hI_avoid (pairOf j) (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  have hbound :=
    card_add_two_diam_add_six_div_seven_le_largestInducedForestSize
      G p hp_adj hp_edist hI_indep hI_pairs
  omega

theorem ceil_div_three_eq_two_diam_add_six_div_seven_of_twelve_diams {D : ℕ}
    (hD : D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨
          D = 8 ∨ D = 9 ∨ D = 11 ∨ D = 12 ∨ D = 15 ∨ D = 18) :
    (D + 2) / 3 = (2 * D + 6) / 7 := by
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wowii61_of_twelve_diams_of_pair_property
    [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hD : G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 ∨ G.diam = 4 ∨ G.diam = 5 ∨ G.diam = 6 ∨
          G.diam = 8 ∨ G.diam = 9 ∨ G.diam = 11 ∨ G.diam = 12 ∨ G.diam = 15 ∨ G.diam = 18)
    (hPair : SatisfiesTerminalPairProperty G) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  rw [ceil_div_three_eq_two_diam_add_six_div_seven_of_twelve_diams hD]
  exact uniform_diam_bound_of_pair_property G hconn hPair

end DiametralBlockPacking

end WOWII61.PackingBound

namespace WOWII61.PackingBound

open SimpleGraph Finset WOWII61.FirstIsolation WOWII61.PackingForest

def MaxDegDeletionResiduePremise : Prop :=
  ∀ (n : ℕ) (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj] (v : Fin n),
    (∀ u, Q.degree u ≤ Q.degree v) → 0 < Q.degree v →
    SimpleGraph.residue Q ≤
      SimpleGraph.residue (Q.induce { u : Fin n | u ≠ v })

section ResidueInvariance

theorem residue_eq_of_decidableRel {V : Type*} [Fintype V]
    (G : SimpleGraph V) (inst₁ inst₂ : DecidableRel G.Adj) :
    @SimpleGraph.residue V _ G inst₁ = @SimpleGraph.residue V _ G inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

theorem iso_degree_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  have hnb : H.neighborFinset (e v) = (G.neighborFinset v).map e.toEquiv.toEmbedding := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have : H.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact e.map_rel_iff.mp this
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
  simp only [SimpleGraph.degree, hnb, card_map]

theorem residue_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : SimpleGraph.residue G = SimpleGraph.residue H := by
  unfold SimpleGraph.residue
  have hmap : Finset.univ.val.map (fun w : W => H.degree w) =
      Finset.univ.val.map (fun v : V => G.degree v) := by
    have huniv : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
      ext w
      simp only [mem_map, mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
      exact ⟨e.symm w, e.apply_symm_apply w⟩
    have hval : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map e.toEquiv := by
      rw [← huniv, Finset.map_val]
      rfl
    rw [hval, Multiset.map_map]
    congr 1
    funext v
    exact iso_degree_eq e v
  rw [hmap]

theorem MaxDegDeletionResiduePremise.apply {V : Type*} [Fintype V] [DecidableEq V]
    (hDel : MaxDegDeletionResiduePremise)
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V)
    (hmax : ∀ u, Q.degree u ≤ Q.degree v) (hpos : 0 < Q.degree v) :
    SimpleGraph.residue Q ≤ SimpleGraph.residue (Q.induce { u : V | u ≠ v }) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Q_fin : SimpleGraph (Fin (Fintype.card V)) := Q.comap e.symm
  let _ : DecidableRel Q_fin.Adj := fun a b =>
    decidable_of_iff (Q.Adj (e.symm a) (e.symm b)) Iff.rfl
  let iso : Q ≃g Q_fin :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change Q.Adj (e.symm (e a)) (e.symm (e b)) ↔ Q.Adj a b
        simp }
  let e_sub : { u : V // u ≠ v } ≃ { u : Fin (Fintype.card V) // u ≠ e v } :=
    { toFun := fun u => ⟨e u.1, fun h => u.2 (e.injective h)⟩
      invFun := fun u => ⟨e.symm u.1, fun h => u.2 (by simpa using congrArg e h)⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
  let iso_sub : Q.induce { u : V | u ≠ v } ≃g Q_fin.induce { u : Fin (Fintype.card V) | u ≠ e v } :=
    { toEquiv := e_sub
      map_rel_iff' := by
        intro a b
        change Q.Adj (e.symm (e a.1)) (e.symm (e b.1)) ↔ Q.Adj a.1 b.1
        simp }
  have hdeg_v : Q_fin.degree (e v) = Q.degree v := iso_degree_eq iso v
  have hmax_fin : ∀ u, Q_fin.degree u ≤ Q_fin.degree (e v) := by
    intro u
    have h1 : Q_fin.degree u = Q.degree (e.symm u) := by
      have h := iso_degree_eq iso (e.symm u)
      change Q_fin.degree (e (e.symm u)) = Q.degree (e.symm u) at h
      rwa [e.apply_symm_apply] at h
    rw [h1, hdeg_v]
    exact hmax (e.symm u)
  have hpos_fin : 0 < Q_fin.degree (e v) := by
    rw [hdeg_v]
    exact hpos
  have h1 := residue_eq_of_iso iso
  have h2 := residue_eq_of_iso iso_sub
  rw [h1, h2]
  exact hDel (Fintype.card V) Q_fin (e v) hmax_fin hpos_fin

theorem residue_eq_card_of_all_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : ∀ u : V, G.degree u = 0) :
    SimpleGraph.residue G = Fintype.card V := by
  unfold SimpleGraph.residue
  set l : List ℕ := (Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·)
  have hlen : l.length = Fintype.card V := by
    simp [l, Multiset.length_sort]
  have hall : ∀ d ∈ l, d = 0 := by
    intro d hd
    have hmem : d ∈ Finset.univ.val.map (fun v => G.degree v) :=
      (Multiset.mem_sort (r := (· ≥ ·))).mp hd
    rcases Multiset.mem_map.mp hmem with ⟨v, _, rfl⟩
    exact h0 v
  cases hl : l with
  | nil =>
    rw [hl] at hlen
    simpa [SimpleGraph.residueAux] using hlen
  | cons d s =>
    have hd0 : d = 0 := hall d (by simp [hl])
    subst hd0
    rw [hl] at hlen
    simp only [SimpleGraph.residueAux, List.length_cons] at hlen ⊢
    omega

end ResidueInvariance

section DistancePreservation

variable {V : Type*}

theorem edist_le_induce_edist (G : SimpleGraph V) (S : Set V) (a b : S) :
    G.edist a.1 b.1 ≤ (G.induce S).edist a b := by
  by_cases htop : (G.induce S).edist a b = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨w, hw⟩ := (G.induce S).exists_walk_of_edist_ne_top htop
    rw [← hw]
    have hle := G.edist_le (w.map (SimpleGraph.Embedding.induce S).toHom)
    rw [SimpleGraph.Walk.length_map] at hle
    exact hle

theorem twoSwitch_sole_neighbor_x (G : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, G.Adj x u ↔ u = v) (hyw : G.Adj y w)
    (hvw : ¬ G.Adj v w) (hne_vw : v ≠ w) (hne_xy : x ≠ y) (u : V) :
    (twoSwitch G v x y w).Adj x u ↔ u = y := by
  obtain ⟨_, _, hvx_ne, _, _, _, hxw_ne, _⟩ :=
    firstIsolation_distinct G hsole hyw hvw hne_vw hne_xy
  rw [twoSwitch_adj_iff G hne_vw hne_xy]
  constructor
  · rintro (⟨hG, h1, _⟩ | h2 | h3)
    · have huv : u = v := (hsole u).mp hG
      subst huv
      exact absurd Sym2.eq_swap h1
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨hxv, _⟩ | ⟨hxw, _⟩
      · exact absurd hxv.symm hvx_ne
      · exact absurd hxw hxw_ne
    · rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨_, rfl⟩ | ⟨hxy', _⟩
      · rfl
      · exact absurd hxy' hne_xy
  · rintro rfl
    exact Or.inr (Or.inr rfl)

private lemma exists_walk_G_of_twoSwitch_induce_path (G : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, G.Adj x u ↔ u = v) (hyw : G.Adj y w)
    (hvw : ¬ G.Adj v w) (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    {a b : { u : V // u ≠ v }}
    (π : ((twoSwitch G v x y w).induce { u : V | u ≠ v }).Walk a b)
    (hπ : π.IsPath) (ha : a.1 ≠ x) (hb : b.1 ≠ x) :
    ∃ wG : G.Walk a.1 b.1, wG.length = π.length := by
  have hsole_H : ∀ u, (twoSwitch G v x y w).Adj x u ↔ u = y :=
    twoSwitch_sole_neighbor_x G hsole hyw hvw hne_vw hne_xy
  induction π with
  | nil =>
    exact ⟨.nil, rfl⟩
  | @cons a c b hac rest ih =>
    have hc : c.1 ≠ x := by
      intro hcx
      cases rest with
      | nil => exact hb hcx
      | @cons _ d _ hcd rest' =>
        have ha_adj : (twoSwitch G v x y w).Adj x a.1 := by
          have h' : (twoSwitch G v x y w).Adj c.1 a.1 := hac.symm
          rwa [hcx] at h'
        have hd_adj : (twoSwitch G v x y w).Adj x d.1 := by
          have h' : (twoSwitch G v x y w).Adj c.1 d.1 := hcd
          rwa [hcx] at h'
        have hay : a.1 = y := (hsole_H a.1).mp ha_adj
        have hdy : d.1 = y := (hsole_H d.1).mp hd_adj
        have had : a = d := Subtype.ext (hay.trans hdy.symm)
        have hnodup := hπ.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        exact hnodup.1.2 (had ▸ rest'.start_mem_support)
    have hacG : G.Adj a.1 c.1 := by
      have hH : (twoSwitch G v x y w).Adj a.1 c.1 := hac
      rw [twoSwitch_adj_iff G hne_vw hne_xy] at hH
      rcases hH with ⟨hG, _, _⟩ | hvw' | hxy'
      · exact hG
      · rw [Sym2.eq_iff] at hvw'
        rcases hvw' with ⟨hav, _⟩ | ⟨_, hcv⟩
        · exact absurd hav a.2
        · exact absurd hcv c.2
      · rw [Sym2.eq_iff] at hxy'
        rcases hxy' with ⟨hax, _⟩ | ⟨_, hcx⟩
        · exact absurd hax ha
        · exact absurd hcx hc
    obtain ⟨wRest, hwRest⟩ := ih hπ.of_cons hc hb
    exact ⟨.cons hacG wRest, by simp [hwRest]⟩

theorem edist_le_twoSwitch_induce_edist [DecidableEq V] (G : SimpleGraph V) {v x y w : V}
    (hsole : ∀ u, G.Adj x u ↔ u = v) (hyw : G.Adj y w)
    (hvw : ¬ G.Adj v w) (hne_vw : v ≠ w) (hne_xy : x ≠ y)
    (a b : { u : V // u ≠ v }) (ha : a.1 ≠ x) (hb : b.1 ≠ x) :
    G.edist a.1 b.1 ≤ ((twoSwitch G v x y w).induce { u : V | u ≠ v }).edist a b := by
  let H' := (twoSwitch G v x y w).induce { u : V | u ≠ v }
  by_cases htop : H'.edist a b = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨walk, hwalk⟩ := H'.exists_walk_of_edist_ne_top htop
    have hpath : walk.bypass.IsPath := walk.bypass_isPath
    obtain ⟨wG, hwG⟩ :=
      exists_walk_G_of_twoSwitch_induce_path G hsole hyw hvw hne_vw hne_xy walk.bypass hpath ha hb
    have hle1 : G.edist a.1 b.1 ≤ (wG.length : ℕ∞) := G.edist_le wG
    have hle2 : (walk.bypass.length : ℕ∞) ≤ (walk.length : ℕ∞) :=
      Nat.cast_le.mpr walk.length_bypass_le_length
    calc
      G.edist a.1 b.1 ≤ (wG.length : ℕ∞) := hle1
      _ = (walk.bypass.length : ℕ∞) := by rw [hwG]
      _ ≤ (walk.length : ℕ∞) := hle2
      _ = H'.edist a b := hwalk

end DistancePreservation

section SimultaneousAdditionalEdges

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card { u : V // u ≠ v } + 1 = Fintype.card V := by
  have h := Fintype.card_subtype_compl (fun u : V => u = v)
  have h1 : Fintype.card { u : V // u = v } = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  change Fintype.card { u : V // ¬ u = v } + 1 = Fintype.card V
  omega

private lemma sole_neighbor_of_induce_deg_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v x : V} (hxv : x ≠ v)
    (hpos : 0 < G.degree x)
    (hzero : (G.induce { u : V | u ≠ v }).degree ⟨x, hxv⟩ = 0) :
    ∀ u : V, G.Adj x u ↔ u = v := by
  have hno_other : ∀ u : V, u ≠ v → ¬ G.Adj x u := by
    intro u huv hadj
    have hmem : (⟨u, huv⟩ : { z : V // z ≠ v }) ∈
        (G.induce { z : V | z ≠ v }).neighborFinset ⟨x, hxv⟩ := by
      simpa [SimpleGraph.mem_neighborFinset] using hadj
    have hpos' : 0 < (G.induce { z : V | z ≠ v }).degree ⟨x, hxv⟩ :=
      Finset.card_pos.mpr ⟨⟨u, huv⟩, hmem⟩
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hz
  have hzv : z = v := by
    by_contra hne
    exact hno_other z hne hxz
  have hxv_adj : G.Adj x v := hzv ▸ hxz
  intro u
  constructor
  · intro hadj
    by_contra huv
    exact hno_other u huv hadj
  · rintro rfl
    exact hxv_adj

private lemma edist_ge_four_implies_switch_conds {V : Type*} (G : SimpleGraph V) {v x y w : V}
    (hvx : G.Adj v x) (hyw : G.Adj y w) (h4 : (4 : ℕ∞) ≤ G.edist x y) :
    ¬ G.Adj v w ∧ ¬ G.Adj x y ∧ v ≠ w ∧ x ≠ y := by
  have hne_xy : x ≠ y := by
    intro h; rw [h, SimpleGraph.edist_self] at h4; exact absurd h4 (by decide)
  have hxy : ¬ G.Adj x y := by
    intro h
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr h] at h4
    exact absurd h4 (by decide)
  have hne_vw : v ≠ w := by
    intro h
    subst h
    have hle : G.edist x y ≤ 2 := by
      calc
        G.edist x y ≤ G.edist x v + G.edist v y := G.edist_triangle
        _ = (1 : ℕ∞) + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvx.symm,
              SimpleGraph.edist_eq_one_iff_adj.mpr hyw.symm]
        _ = 2 := rfl
    exact absurd (h4.trans hle) (by decide)
  have hvw : ¬ G.Adj v w := by
    intro h
    have hle : G.edist x y ≤ 3 := by
      calc
        G.edist x y ≤ G.edist x v + G.edist v y := G.edist_triangle
        _ ≤ G.edist x v + (G.edist v w + G.edist w y) := add_le_add le_rfl G.edist_triangle
        _ = (1 : ℕ∞) + ((1 : ℕ∞) + 1) := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvx.symm,
              SimpleGraph.edist_eq_one_iff_adj.mpr h,
              SimpleGraph.edist_eq_one_iff_adj.mpr hyw.symm]
        _ = 3 := rfl
    exact absurd (h4.trans hle) (by decide)
  exact ⟨hvw, hxy, hne_vw, hne_xy⟩

private lemma replaceYWithX_mem_imp {V : Type*} [DecidableEq V] {x y z : V} {I : Finset V}
    (hz : z ∈ replaceYWithX x y I) (hzx : z ≠ x) : z ∈ I := by
  unfold replaceYWithX at hz
  split_ifs at hz with hy
  · simp only [mem_insert, mem_erase] at hz
    rcases hz with rfl | ⟨_, hzI⟩
    · exact absurd rfl hzx
    · exact hzI
  · exact hz

private theorem simultaneous_additional_edges_aux (hDel : MaxDegDeletionResiduePremise) :
    ∀ (n : ℕ) (V : Type u) [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset (V × V)),
        TerminalPairs G T →
        ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
          (∀ p ∈ T, ¬ (p.1 ∈ I ∧ p.2 ∈ I)) ∧
          SimpleGraph.residue G ≤ I.card := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard G _ T hT
    refine ⟨∅, by simp [SimpleGraph.IsIndepSet], ?_, ?_⟩
    · intro p _ ⟨h1, _⟩; exact absurd h1 (notMem_empty _)
    · have h0 : ∀ u : V, G.degree u = 0 := fun u =>
        (Fintype.card_eq_zero_iff.mp hcard).elim u
      rw [residue_eq_card_of_all_deg_zero G h0, hcard]
      exact le_rfl
  | succ m ih =>
    intro V _ _ hcard G _ T hT

    by_cases hall0 : ∀ u : V, G.degree u = 0
    · refine ⟨Finset.univ, ?_, ?_, ?_⟩
      · intro a _ b _ _ hadj
        have hpos : 0 < G.degree a := Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset a b).mpr hadj⟩
        have ha0 := hall0 a
        omega
      · intro p hp _
        have hpos := (hT.pos_deg p hp).1
        have hp0 := hall0 p.1
        omega
      · rw [residue_eq_card_of_all_deg_zero G hall0, Finset.card_univ]

    · push Not at hall0
      obtain ⟨u₀, hu₀⟩ := hall0
      have hne : (Finset.univ : Finset V).Nonempty := ⟨u₀, mem_univ u₀⟩
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.degree u) hne
      have hv_max' : ∀ u : V, G.degree u ≤ G.degree v := fun u => hv_max u (mem_univ u)
      have hv_pos : 0 < G.degree v := by
        have := hv_max' u₀
        omega
      let V' := { u : V // u ≠ v }
      have hcard_V' : Fintype.card V' = m := by
        have h := card_subtype_ne v
        dsimp only [V']
        omega
      let G' : SimpleGraph V' := G.induce { u : V | u ≠ v }
      let T₁ : Finset (V × V) := T.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)
      have hT₁_sub : ∀ p ∈ T₁, p ∈ T ∧ p.1 ≠ v ∧ p.2 ≠ v := fun p hp => by
        simpa [T₁] using hp

      by_cases hiso : ∃ p, ∃ hp : p ∈ T₁,
          G'.degree ⟨p.1, (hT₁_sub p hp).2.1⟩ = 0 ∨ G'.degree ⟨p.2, (hT₁_sub p hp).2.2⟩ = 0
      ·
        rcases hiso with ⟨p₀, hp₀_T₁, hdeg0⟩
        obtain ⟨hp₀_T, hp₀1_ne_v, hp₀2_ne_v⟩ := hT₁_sub p₀ hp₀_T₁

        have hxy_spec : ∃ x y : V, (p₀ = (x, y) ∨ p₀ = (y, x)) ∧
            x ≠ v ∧ y ≠ v ∧
            (∀ u : V, G.Adj x u ↔ u = v) ∧
            0 < G.degree y ∧ (4 : ℕ∞) ≤ G.edist x y := by
          rcases hdeg0 with h1 | h2
          · refine ⟨p₀.1, p₀.2, Or.inl rfl, hp₀1_ne_v, hp₀2_ne_v, ?_,
              (hT.pos_deg p₀ hp₀_T).2, hT.within_pair p₀ hp₀_T⟩
            exact sole_neighbor_of_induce_deg_zero G hp₀1_ne_v (hT.pos_deg p₀ hp₀_T).1 h1
          · refine ⟨p₀.2, p₀.1, Or.inr rfl, hp₀2_ne_v, hp₀1_ne_v, ?_,
              (hT.pos_deg p₀ hp₀_T).1, SimpleGraph.edist_comm ▸ hT.within_pair p₀ hp₀_T⟩
            exact sole_neighbor_of_induce_deg_zero G hp₀2_ne_v (hT.pos_deg p₀ hp₀_T).2 h2
        rcases hxy_spec with ⟨x, y, hp₀_eq, hxv, hyv, hsole, hy_pos, hed_xy⟩
        have hvx : G.Adj v x := ((hsole v).mpr rfl).symm
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hy_pos
        have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw_mem
        obtain ⟨hvw, hxy, hne_vw, hne_xy⟩ := edist_ge_four_implies_switch_conds G hvx hyw hed_xy
        let H : SimpleGraph V := twoSwitch G v x y w
        let H' : SimpleGraph V' := H.induce { u : V | u ≠ v }
        let T₂ : Finset (V × V) := T₁.erase p₀

        have hterm_props : ∀ q ∈ T₂, ∀ z : V, (z = q.1 ∨ z = q.2) →
            z ≠ v ∧ z ≠ x ∧ z ≠ y ∧ z ≠ w := by
          intro q hq z hz
          have hq_ne : q ≠ p₀ := (mem_erase.mp hq).1
          have hq_T₁ : q ∈ T₁ := (mem_erase.mp hq).2
          obtain ⟨hq_T, hq1v, hq2v⟩ := hT₁_sub q hq_T₁
          have hzv : z ≠ v := by rcases hz with rfl | rfl <;> assumption
          have hx_in_p0 : x = p₀.1 ∨ x = p₀.2 := by
            rcases hp₀_eq with h | h <;> simp [h]
          have hy_in_p0 : y = p₀.1 ∨ y = p₀.2 := by
            rcases hp₀_eq with h | h <;> simp [h]
          have hzx : z ≠ x := by
            intro h
            have h3 := hT.between_pairs q hq_T p₀ hp₀_T hq_ne
            have h3' : (3 : ℕ∞) ≤ G.edist z x := by
              rcases hz with rfl | rfl <;> rcases hx_in_p0 with rfl | rfl
              · exact h3.1
              · exact h3.2.1
              · exact h3.2.2.1
              · exact h3.2.2.2
            rw [h, SimpleGraph.edist_self] at h3'
            exact absurd h3' (by decide)
          have hzy : z ≠ y := by
            intro h
            have h3 := hT.between_pairs q hq_T p₀ hp₀_T hq_ne
            have h3' : (3 : ℕ∞) ≤ G.edist z y := by
              rcases hz with rfl | rfl <;> rcases hy_in_p0 with rfl | rfl
              · exact h3.1
              · exact h3.2.1
              · exact h3.2.2.1
              · exact h3.2.2.2
            rw [h, SimpleGraph.edist_self] at h3'
            exact absurd h3' (by decide)
          have hzw : z ≠ w := by
            intro h
            have hed_yz : (3 : ℕ∞) ≤ G.edist y z :=
              hT.edist_ge_three_of_terminals hp₀_T hq_T hy_in_p0 hz (by rw [h]; exact hyw.ne)
            rw [h, SimpleGraph.edist_eq_one_iff_adj.mpr hyw] at hed_yz
            exact absurd hed_yz (by decide)
          exact ⟨hzv, hzx, hzy, hzw⟩
        have hterm_pos_H' : ∀ q, ∀ hq : q ∈ T₂, ∀ z : V, (hz : z = q.1 ∨ z = q.2) →
            0 < H'.degree ⟨z, (hterm_props q hq z hz).1⟩ := by
          intro q hq z hz
          obtain ⟨hzv, hzx, hzy, hzw⟩ := hterm_props q hq z hz
          have hq_T : q ∈ T := (hT₁_sub q (mem_erase.mp hq).2).1
          have hz_pos_G : 0 < G.degree z := by
            rcases hz with rfl | rfl
            · exact (hT.pos_deg q hq_T).1
            · exact (hT.pos_deg q hq_T).2

          have hz_pos_G' : 0 < G'.degree ⟨z, hzv⟩ := by
            by_contra hle
            have hdeg0' : G'.degree ⟨z, hzv⟩ = 0 := by omega
            have hsole_z := sole_neighbor_of_induce_deg_zero G hzv hz_pos_G hdeg0'
            have hzv_adj : G.Adj z v := (hsole_z v).mpr rfl
            have hx_in_p0 : x = p₀.1 ∨ x = p₀.2 := by
              rcases hp₀_eq with h | h <;> simp [h]
            have h3 : (3 : ℕ∞) ≤ G.edist x z :=
              hT.edist_ge_three_of_terminals hp₀_T hq_T hx_in_p0 hz hzx.symm
            have hle2 : G.edist x z ≤ 2 := by
              calc
                G.edist x z ≤ G.edist x v + G.edist v z := G.edist_triangle
                _ = (1 : ℕ∞) + 1 := by
                  rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvx.symm,
                      SimpleGraph.edist_eq_one_iff_adj.mpr hzv_adj.symm]
                _ = 2 := rfl
            exact absurd (h3.trans hle2) (by decide)
          obtain ⟨u', hu'⟩ := Finset.card_pos.mp hz_pos_G'
          have hGzu : G.Adj z u'.1 := (G'.mem_neighborFinset ⟨z, hzv⟩ u').mp hu'
          have hHzu : H.Adj z u'.1 := by
            have hnb := twoSwitch_neighborFinset_other G hne_vw hne_xy hzv hzx hzy hzw
            have : u'.1 ∈ H.neighborFinset z := by
              rw [hnb]; exact (G.mem_neighborFinset z u'.1).mpr hGzu
            exact (H.mem_neighborFinset z u'.1).mp this
          exact Finset.card_pos.mpr ⟨u', (H'.mem_neighborFinset ⟨z, hzv⟩ u').mpr hHzu⟩

        let liftPair : { q : V × V // q ∈ T₂ } → V' × V' := fun q =>
          (⟨q.1.1, (hterm_props q.1 q.2 q.1.1 (Or.inl rfl)).1⟩,
           ⟨q.1.2, (hterm_props q.1 q.2 q.1.2 (Or.inr rfl)).1⟩)
        let T₂' : Finset (V' × V') := T₂.attach.image liftPair
        have hT₂'_valid : TerminalPairs H' T₂' := by
          refine ⟨?_, ?_, ?_⟩
          · intro q' hq'
            rcases mem_image.mp hq' with ⟨⟨q, hq⟩, _, rfl⟩
            exact ⟨hterm_pos_H' q hq q.1 (Or.inl rfl), hterm_pos_H' q hq q.2 (Or.inr rfl)⟩
          · intro q' hq'
            rcases mem_image.mp hq' with ⟨⟨q, hq⟩, _, rfl⟩
            have hq_T : q ∈ T := (hT₁_sub q (mem_erase.mp hq).2).1
            have h1x : q.1 ≠ x := (hterm_props q hq q.1 (Or.inl rfl)).2.1
            have h2x : q.2 ≠ x := (hterm_props q hq q.2 (Or.inr rfl)).2.1
            exact (hT.within_pair q hq_T).trans
              (edist_le_twoSwitch_induce_edist G hsole hyw hvw hne_vw hne_xy
                (liftPair ⟨q, hq⟩).1 (liftPair ⟨q, hq⟩).2 h1x h2x)
          · intro q₁' hq₁' q₂' hq₂' hne'
            rcases mem_image.mp hq₁' with ⟨⟨q₁, hq₁⟩, _, rfl⟩
            rcases mem_image.mp hq₂' with ⟨⟨q₂, hq₂⟩, _, rfl⟩
            have hqne : q₁ ≠ q₂ := by
              intro heq
              apply hne'
              cases q₁; cases q₂
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rfl
            have hq₁_T : q₁ ∈ T := (hT₁_sub q₁ (mem_erase.mp hq₁).2).1
            have hq₂_T : q₂ ∈ T := (hT₁_sub q₂ (mem_erase.mp hq₂).2).1
            obtain ⟨h11, h12, h21, h22⟩ := hT.between_pairs q₁ hq₁_T q₂ hq₂_T hqne
            have hq11x := (hterm_props q₁ hq₁ q₁.1 (Or.inl rfl)).2.1
            have hq12x := (hterm_props q₁ hq₁ q₁.2 (Or.inr rfl)).2.1
            have hq21x := (hterm_props q₂ hq₂ q₂.1 (Or.inl rfl)).2.1
            have hq22x := (hterm_props q₂ hq₂ q₂.2 (Or.inr rfl)).2.1
            exact ⟨h11.trans (edist_le_twoSwitch_induce_edist G hsole hyw hvw hne_vw hne_xy
                     (liftPair ⟨q₁, hq₁⟩).1 (liftPair ⟨q₂, hq₂⟩).1 hq11x hq21x),
                   h12.trans (edist_le_twoSwitch_induce_edist G hsole hyw hvw hne_vw hne_xy
                     (liftPair ⟨q₁, hq₁⟩).1 (liftPair ⟨q₂, hq₂⟩).2 hq11x hq22x),
                   h21.trans (edist_le_twoSwitch_induce_edist G hsole hyw hvw hne_vw hne_xy
                     (liftPair ⟨q₁, hq₁⟩).2 (liftPair ⟨q₂, hq₂⟩).1 hq12x hq21x),
                   h22.trans (edist_le_twoSwitch_induce_edist G hsole hyw hvw hne_vw hne_xy
                     (liftPair ⟨q₁, hq₁⟩).2 (liftPair ⟨q₂, hq₂⟩).2 hq12x hq22x)⟩

        obtain ⟨I', hI'_indep, hI'_pairs, hI'_card⟩ := ih V' hcard_V' H' T₂' hT₂'_valid
        let I_H : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hIH_indep : H.IsIndepSet (I_H : Set V) := by
          intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          rcases ha with ⟨a0, ha0, rfl⟩
          rcases hb with ⟨b0, hb0, rfl⟩
          exact hI'_indep (mem_coe.mpr ha0) (mem_coe.mpr hb0) (fun h => hab (congrArg Subtype.val h))
        have hv_not_IH : v ∉ I_H := by
          simp only [I_H, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          rintro ⟨u, hu⟩ _ huv
          exact hu huv
        have hIH_card : I_H.card = I'.card := card_map _

        obtain ⟨hH_deg, hH_res, hH_max, hSwitch⟩ :=
          firstIsolation_switch G hsole hyw hvw hxy hne_vw hne_xy
        obtain ⟨hIG_indep, hv_not_IG, hy_not_IG, hIG_card⟩ := hSwitch I_H hIH_indep hv_not_IH
        let I_G : Finset V := replaceYWithX x y I_H
        refine ⟨I_G, hIG_indep, ?_, ?_⟩
        · intro q hq ⟨hq1, hq2⟩
          by_cases hqv : q.1 = v ∨ q.2 = v
          · rcases hqv with h1 | h2
            · exact hv_not_IG (h1 ▸ hq1)
            · exact hv_not_IG (h2 ▸ hq2)
          · push Not at hqv
            have hq_T₁ : q ∈ T₁ := mem_filter.mpr ⟨hq, hqv⟩
            by_cases hqp0 : q = p₀
            · subst hqp0
              rcases hp₀_eq with heq | heq
              · rw [heq] at hq2; exact hy_not_IG hq2
              · rw [heq] at hq1; exact hy_not_IG hq1
            · have hq_T₂ : q ∈ T₂ := mem_erase.mpr ⟨hqp0, hq_T₁⟩
              have hq1x : q.1 ≠ x := (hterm_props q hq_T₂ q.1 (Or.inl rfl)).2.1
              have hq2x : q.2 ≠ x := (hterm_props q hq_T₂ q.2 (Or.inr rfl)).2.1
              have hq1_IH : q.1 ∈ I_H := replaceYWithX_mem_imp hq1 hq1x
              have hq2_IH : q.2 ∈ I_H := replaceYWithX_mem_imp hq2 hq2x
              have hq1_I' : (⟨q.1, hqv.1⟩ : V') ∈ I' := by
                rcases mem_map.mp hq1_IH with ⟨u, hu, hu_eq⟩
                have : u = ⟨q.1, hqv.1⟩ := Subtype.ext hu_eq
                exact this ▸ hu
              have hq2_I' : (⟨q.2, hqv.2⟩ : V') ∈ I' := by
                rcases mem_map.mp hq2_IH with ⟨u, hu, hu_eq⟩
                have : u = ⟨q.2, hqv.2⟩ := Subtype.ext hu_eq
                exact this ▸ hu
              have hmem_T₂' : liftPair ⟨q, hq_T₂⟩ ∈ T₂' :=
                mem_image.mpr ⟨⟨q, hq_T₂⟩, mem_attach _ _, rfl⟩
              exact hI'_pairs (liftPair ⟨q, hq_T₂⟩) hmem_T₂' ⟨hq1_I', hq2_I'⟩
        · have hH_vpos : 0 < H.degree v := by rw [hH_deg v]; exact hv_pos
          have hdel_H : SimpleGraph.residue H ≤ SimpleGraph.residue H' :=
            hDel.apply H v (hH_max hv_max') hH_vpos
          calc
            SimpleGraph.residue G = SimpleGraph.residue H := hH_res.symm
            _ ≤ SimpleGraph.residue H' := hdel_H
            _ ≤ I'.card := hI'_card
            _ = I_H.card := hIH_card.symm
            _ = I_G.card := hIG_card.symm
      ·
        push Not at hiso
        let liftPair : { q : V × V // q ∈ T₁ } → V' × V' := fun q =>
          (⟨q.1.1, (hT₁_sub q.1 q.2).2.1⟩, ⟨q.1.2, (hT₁_sub q.1 q.2).2.2⟩)
        let T₁' : Finset (V' × V') := T₁.attach.image liftPair
        have hT₁'_valid : TerminalPairs G' T₁' := by
          refine ⟨?_, ?_, ?_⟩
          · intro q' hq'
            rcases mem_image.mp hq' with ⟨⟨q, hq⟩, _, rfl⟩
            obtain ⟨h1, h2⟩ := hiso q hq
            exact ⟨Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩
          · intro q' hq'
            rcases mem_image.mp hq' with ⟨⟨q, hq⟩, _, rfl⟩
            exact (hT.within_pair q (hT₁_sub q hq).1).trans
              (edist_le_induce_edist G _ (liftPair ⟨q, hq⟩).1 (liftPair ⟨q, hq⟩).2)
          · intro q₁' hq₁' q₂' hq₂' hne'
            rcases mem_image.mp hq₁' with ⟨⟨q₁, hq₁⟩, _, rfl⟩
            rcases mem_image.mp hq₂' with ⟨⟨q₂, hq₂⟩, _, rfl⟩
            have hqne : q₁ ≠ q₂ := by
              intro heq
              apply hne'
              cases q₁; cases q₂
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rfl
            obtain ⟨h11, h12, h21, h22⟩ :=
              hT.between_pairs q₁ (hT₁_sub q₁ hq₁).1 q₂ (hT₁_sub q₂ hq₂).1 hqne
            exact ⟨h11.trans (edist_le_induce_edist G _ (liftPair ⟨q₁, hq₁⟩).1 (liftPair ⟨q₂, hq₂⟩).1),
                   h12.trans (edist_le_induce_edist G _ (liftPair ⟨q₁, hq₁⟩).1 (liftPair ⟨q₂, hq₂⟩).2),
                   h21.trans (edist_le_induce_edist G _ (liftPair ⟨q₁, hq₁⟩).2 (liftPair ⟨q₂, hq₂⟩).1),
                   h22.trans (edist_le_induce_edist G _ (liftPair ⟨q₁, hq₁⟩).2 (liftPair ⟨q₂, hq₂⟩).2)⟩
        obtain ⟨I', hI'_indep, hI'_pairs, hI'_card⟩ := ih V' hcard_V' G' T₁' hT₁'_valid
        let I : Finset V := I'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hI_indep : G.IsIndepSet (I : Set V) := by
          intro a ha b hb hab
          rw [mem_coe, mem_map] at ha hb
          rcases ha with ⟨a0, ha0, rfl⟩
          rcases hb with ⟨b0, hb0, rfl⟩
          exact hI'_indep (mem_coe.mpr ha0) (mem_coe.mpr hb0) (fun h => hab (congrArg Subtype.val h))
        have hv_not_I : v ∉ I := by
          simp only [I, mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          rintro ⟨u, hu⟩ _ huv
          exact hu huv
        refine ⟨I, hI_indep, ?_, ?_⟩
        · intro q hq ⟨hq1, hq2⟩
          by_cases hqv : q.1 = v ∨ q.2 = v
          · rcases hqv with h1 | h2
            · exact hv_not_I (h1 ▸ hq1)
            · exact hv_not_I (h2 ▸ hq2)
          · push Not at hqv
            have hq_T₁ : q ∈ T₁ := mem_filter.mpr ⟨hq, hqv⟩
            have hq1_I' : (⟨q.1, hqv.1⟩ : V') ∈ I' := by
              rcases mem_map.mp hq1 with ⟨u, hu, hu_eq⟩
              have : u = ⟨q.1, hqv.1⟩ := Subtype.ext hu_eq
              exact this ▸ hu
            have hq2_I' : (⟨q.2, hqv.2⟩ : V') ∈ I' := by
              rcases mem_map.mp hq2 with ⟨u, hu, hu_eq⟩
              have : u = ⟨q.2, hqv.2⟩ := Subtype.ext hu_eq
              exact this ▸ hu
            have hmem_T₁' : liftPair ⟨q, hq_T₁⟩ ∈ T₁' :=
              mem_image.mpr ⟨⟨q, hq_T₁⟩, mem_attach _ _, rfl⟩
            exact hI'_pairs (liftPair ⟨q, hq_T₁⟩) hmem_T₁' ⟨hq1_I', hq2_I'⟩
        · have hdel_G : SimpleGraph.residue G ≤ SimpleGraph.residue G' :=
            hDel.apply G v hv_max' hv_pos
          calc
            SimpleGraph.residue G ≤ SimpleGraph.residue G' := hdel_G
            _ ≤ I'.card := hI'_card
            _ = I.card := (card_map _).symm

theorem simultaneous_additional_edges_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDel : MaxDegDeletionResiduePremise) :
    SatisfiesTerminalPairProperty G := fun T hT =>
  simultaneous_additional_edges_aux hDel (Fintype.card V) V rfl G T hT

theorem residue_le_indepNum_addPairs_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset (V × V)) (hT : TerminalPairs G T)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G ≤ (addPairs G T).indepNum := by
  obtain ⟨I, hI_indep, hI_avoid, hI_card⟩ :=
    simultaneous_additional_edges_of_maxDegDeletion G hDel T hT
  have hI_add : (addPairs G T).IsIndepSet (I : Set V) :=
    (addPairs_isIndepSet_iff (fun p hp => hT.ne_of_mem hp) I).mpr ⟨hI_indep, hI_avoid⟩
  exact hI_card.trans hI_add.card_le_indepNum

theorem residue_le_indepNum_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G ≤ G.indepNum := by
  have hEmpty : TerminalPairs G ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨I, hI_indep, _, hI_card⟩ :=
    simultaneous_additional_edges_of_maxDegDeletion G hDel ∅ hEmpty
  exact hI_card.trans hI_indep.card_le_indepNum

theorem exists_indepSet_avoiding_single_pair_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V}
    (hx : 0 < G.degree x) (hy : 0 < G.degree y) (h4 : (4 : ℕ∞) ≤ G.edist x y)
    (hDel : MaxDegDeletionResiduePremise) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ ¬ (x ∈ I ∧ y ∈ I) ∧
      SimpleGraph.residue G ≤ I.card := by
  have hSingle : TerminalPairs G {(x, y)} := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rw [mem_singleton.mp hp]; exact ⟨hx, hy⟩
    · intro p hp; rw [mem_singleton.mp hp]; exact h4
    · intro p hp q hq hne
      rw [mem_singleton.mp hp, mem_singleton.mp hq] at hne
      exact absurd rfl hne
  obtain ⟨I, hI_indep, hI_avoid, hI_card⟩ :=
    simultaneous_additional_edges_of_maxDegDeletion G hDel {(x, y)} hSingle
  exact ⟨I, hI_indep, hI_avoid (x, y) (mem_singleton_self _), hI_card⟩

end SimultaneousAdditionalEdges

section UniformDiameterBound

theorem uniform_diam_bound_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G + (2 * G.diam + 6) / 7 ≤ G.largestInducedForestSize :=
  uniform_diam_bound_of_pair_property G hconn
    (simultaneous_additional_edges_of_maxDegDeletion G hDel)

theorem wowii61_of_twelve_diams_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hD : G.diam = 1 ∨ G.diam = 2 ∨ G.diam = 3 ∨ G.diam = 4 ∨ G.diam = 5 ∨ G.diam = 6 ∨
          G.diam = 8 ∨ G.diam = 9 ∨ G.diam = 11 ∨ G.diam = 12 ∨ G.diam = 15 ∨ G.diam = 18)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize :=
  wowii61_of_twelve_diams_of_pair_property G hconn hD
    (simultaneous_additional_edges_of_maxDegDeletion G hDel)

end UniformDiameterBound

end WOWII61.PackingBound

namespace WOWII61.MatchingResidue

open SimpleGraph Finset WOWII61.PackingForest WOWII61.PackingBound

section GraphHelpers

theorem residue_eq_of_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : ∀ v : V, G.degree v = H.degree v) :
    SimpleGraph.residue G = SimpleGraph.residue H := by
  unfold SimpleGraph.residue
  have hfun : (fun v : V => G.degree v) = (fun v : V => H.degree v) := funext hdeg
  rw [hfun]

theorem induce_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (u : S) :
    (G.induce S).degree u ≤ G.degree u.1 := by
  have hsub : ((G.induce S).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset u.1 := by
    intro w hw
    rcases mem_map.mp hw with ⟨w', hw', rfl⟩
    exact (G.mem_neighborFinset u.1 w'.1).mpr (((G.induce S).mem_neighborFinset u w').mp hw')
  have hle := card_le_card hsub
  rwa [card_map] at hle

theorem induce_degree_eq_of_no_adj_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (u : S)
    (hno : ∀ w : V, G.Adj u.1 w → w ∈ S) :
    (G.induce S).degree u = G.degree u.1 := by
  have heq : ((G.induce S).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset u.1 := by
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact hw'
    · intro hw
      exact ⟨⟨w, hno w hw⟩, hw, rfl⟩
  calc
    (G.induce S).degree u
        = (((G.induce S).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
          (card_map _).symm
    _ = (G.neighborFinset u.1).card := by rw [heq]
    _ = G.degree u.1 := rfl

theorem induce_indepNum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := (G.induce S).exists_isNIndepSet_indepNum
  let J : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ : G.IsIndepSet (J : Set V) := by
    intro a ha b hb hab
    rw [mem_coe, mem_map] at ha hb
    rcases ha with ⟨a0, ha0, rfl⟩
    rcases hb with ⟨b0, hb0, rfl⟩
    exact hI.isIndepSet (mem_coe.mpr ha0) (mem_coe.mpr hb0) (fun h => hab (congrArg Subtype.val h))
  have hcard : J.card = (G.induce S).indepNum := by
    rw [card_map, hI.card_eq]
  rw [← hcard]
  exact hJ.card_le_indepNum

private lemma card_univ_filter_subtype {V : Type*} [Fintype V] [DecidableEq V]
    (P : V → Prop) [DecidablePred P] (X : Finset V) :
    (Finset.univ.filter (fun u : { u : V // P u } => u.1 ∈ X)).card =
      (X.filter P).card := by
  have hmap : (Finset.univ.filter (fun u : { u : V // P u } => u.1 ∈ X)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = X.filter P := by
    ext u
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨v, hv⟩, hvX, rfl⟩
      exact ⟨hvX, hv⟩
    · rintro ⟨huX, huP⟩
      exact ⟨⟨u, huP⟩, huX, rfl⟩
  rw [← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]

private lemma card_subtype_not_mem {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card { u : V // u ∉ S } + S.card = Fintype.card V := by
  have h1 := Fintype.card_subtype_compl (fun u : V => u ∈ S)
  have h2 : Fintype.card { u : V // u ∈ S } = S.card := Fintype.card_coe S
  have hle : S.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ S
  change Fintype.card { u : V // ¬ u ∈ S } + S.card = Fintype.card V
  omega

private theorem residue_le_induce_compl_of_indep_maxDeg_aux
    (hDel : MaxDegDeletionResiduePremise) :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V]
      (Q : SimpleGraph V) [DecidableRel Q.Adj]
      (X : Finset V) (d : ℕ),
      X.card = k → 0 < d →
      Q.IsIndepSet (X : Set V) →
      (∀ x ∈ X, Q.degree x = d) →
      (∀ u : V, Q.degree u ≤ d) →
      SimpleGraph.residue Q ≤ SimpleGraph.residue (Q.induce { u : V | u ∉ X }) := by
  intro k
  induction k with
  | zero =>
    intro V _ _ Q _ X d hXcard _ _ _ _
    have hXempty : X = ∅ := Finset.card_eq_zero.mp hXcard
    let iso : Q ≃g Q.induce { u : V | u ∉ X } :=
      { toFun := fun u => ⟨u, by simp [hXempty]⟩
        invFun := fun u => u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    rw [residue_eq_of_iso iso]
  | succ k ih =>
    intro V _ _ Q _ X d hXcard hd hX_indep hX_deg hmax
    obtain ⟨x, hxX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hx_deg : Q.degree x = d := hX_deg x hxX
    have hx_max : ∀ u : V, Q.degree u ≤ Q.degree x := fun u => hx_deg ▸ hmax u
    have hx_pos : 0 < Q.degree x := hx_deg ▸ hd
    have hstep : SimpleGraph.residue Q ≤ SimpleGraph.residue (Q.induce { u : V | u ≠ x }) :=
      hDel.apply Q x hx_max hx_pos
    let V' := { u : V // u ≠ x }
    let Q' : SimpleGraph V' := Q.induce { u : V | u ≠ x }
    let X' : Finset V' := Finset.univ.filter (fun u : V' => u.1 ∈ X)
    have hX'_card : X'.card = k := by
      have h1 := card_univ_filter_subtype (fun u : V => u ≠ x) X
      have h2 : X.filter (fun u : V => u ≠ x) = X.erase x := by
        ext u
        simp [and_comm]
      have h3 : (X.erase x).card = k := by
        have := Finset.card_erase_add_one hxX
        omega
      dsimp only [X']
      rw [h1, h2, h3]
    have hX'_indep : Q'.IsIndepSet (X' : Set V') := by
      intro a ha b hb hab
      have haX : a.1 ∈ X := (mem_filter.mp (mem_coe.mp ha)).2
      have hbX : b.1 ∈ X := (mem_filter.mp (mem_coe.mp hb)).2
      exact hX_indep (mem_coe.mpr haX) (mem_coe.mpr hbX) (fun h => hab (Subtype.ext h))
    have hX'_deg : ∀ u ∈ X', Q'.degree u = d := by
      intro u hu
      have huX : u.1 ∈ X := (mem_filter.mp hu).2
      have hno : ∀ w : V, Q.Adj u.1 w → w ≠ x := by
        intro w huw hwx
        subst hwx
        exact hX_indep (mem_coe.mpr huX) (mem_coe.mpr hxX) u.2 huw
      calc
        Q'.degree u = Q.degree u.1 :=
          induce_degree_eq_of_no_adj_outside Q { w : V | w ≠ x } u hno
        _ = d := hX_deg u.1 huX
    have hmax' : ∀ u : V', Q'.degree u ≤ d := fun u =>
      (induce_degree_le Q { w : V | w ≠ x } u).trans (hmax u.1)
    have hrec : SimpleGraph.residue Q' ≤ SimpleGraph.residue (Q'.induce { u : V' | u ∉ X' }) :=
      ih Q' X' d hX'_card hd hX'_indep hX'_deg hmax'
    let iso : Q'.induce { u : V' | u ∉ X' } ≃g Q.induce { u : V | u ∉ X } :=
      { toFun := fun u => ⟨u.1.1, fun h => u.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
        invFun := fun u =>
          ⟨⟨u.1, fun h => u.2 (h ▸ hxX)⟩, fun h => u.2 (mem_filter.mp h).2⟩
        left_inv := fun u => Subtype.ext (Subtype.ext rfl)
        right_inv := fun u => Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    calc
      SimpleGraph.residue Q ≤ SimpleGraph.residue Q' := hstep
      _ ≤ SimpleGraph.residue (Q'.induce { u : V' | u ∉ X' }) := hrec
      _ = SimpleGraph.residue (Q.induce { u : V | u ∉ X }) := residue_eq_of_iso iso

theorem residue_le_induce_compl_of_indep_maxDeg
    {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (X : Finset V) (d : ℕ) (hd : 0 < d)
    (hX_indep : Q.IsIndepSet (X : Set V))
    (hX_deg : ∀ x ∈ X, Q.degree x = d)
    (hmax : ∀ u : V, Q.degree u ≤ d)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue Q ≤ SimpleGraph.residue (Q.induce { u : V | u ∉ X }) :=
  residue_le_induce_compl_of_indep_maxDeg_aux hDel X.card Q X d rfl hd hX_indep hX_deg hmax

end GraphHelpers

section BipartiteMatching

variable {V : Type*}

def completeBipartiteJoin (K : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := K.Adj u v ∨ (u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))
  symm := ⟨fun _ _ h => by
    rcases h with hK | ⟨hne, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact Or.inl hK.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨hv, hu⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with hK | ⟨hne, _⟩
    · exact K.loopless.irrefl u hK
    · exact hne rfl⟩

theorem completeBipartiteJoin_comm (K : SimpleGraph V) (A B : Finset V) :
    completeBipartiteJoin K A B = completeBipartiteJoin K B A := by
  ext u v
  simp only [completeBipartiteJoin]
  tauto

theorem completeBipartiteJoin_empty_left (K : SimpleGraph V) (B : Finset V) :
    completeBipartiteJoin K ∅ B = K := by
  ext u v
  simp [completeBipartiteJoin]

theorem completeBipartiteJoin_adj_of_disjoint (K : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (u v : V) :
    (completeBipartiteJoin K A B).Adj u v ↔ K.Adj u v ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  simp only [completeBipartiteJoin]
  constructor
  · rintro (hK | ⟨_, hAB⟩)
    · exact Or.inl hK
    · exact Or.inr hAB
  · rintro (hK | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact Or.inl hK
    · exact Or.inr ⟨fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hv), Or.inl ⟨hu, hv⟩⟩
    · exact Or.inr ⟨fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hu), Or.inr ⟨hu, hv⟩⟩

def removeBetween (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
    · exact h.2 (Or.inr ⟨hu, hv⟩)
    · exact h.2 (Or.inl ⟨hu, hv⟩)⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

structure IsABMatching (A B : Finset V) (M : SimpleGraph V) : Prop where
  edges_between : ∀ u v : V, M.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
  unique_neighbor : ∀ u v w : V, M.Adj u v → M.Adj u w → v = w

structure IsMaxABMatching (A B : Finset V) (M : SimpleGraph V) : Prop extends
    IsABMatching A B M where
  saturates : (∀ a ∈ A, ∃ b ∈ B, M.Adj a b) ∨ (∀ b ∈ B, ∃ a ∈ A, M.Adj a b)

theorem IsABMatching.symm {A B : Finset V} {M : SimpleGraph V} (hM : IsABMatching A B M) :
    IsABMatching B A M where
  edges_between u v huv := (hM.edges_between u v huv).symm
  unique_neighbor := hM.unique_neighbor

theorem IsMaxABMatching.symm {A B : Finset V} {M : SimpleGraph V} (hM : IsMaxABMatching A B M) :
    IsMaxABMatching B A M where
  toIsABMatching := hM.toIsABMatching.symm
  saturates := hM.saturates.symm.imp
    (fun hB b hb => let ⟨a, ha, hab⟩ := hB b hb; ⟨a, ha, hab.symm⟩)
    (fun hA a ha => let ⟨b, hb, hab⟩ := hA a ha; ⟨b, hb, hab.symm⟩)

section MatchingDegrees

variable [Fintype V]

theorem IsABMatching.degree_le_one {A B : Finset V} {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsABMatching A B M) (u : V) : M.degree u ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  exact hM.unique_neighbor u v w
    ((M.mem_neighborFinset u v).mp hv)
    ((M.mem_neighborFinset u w).mp hw)

theorem IsABMatching.degree_eq_one_iff {A B : Finset V} {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsABMatching A B M) (u : V) :
    M.degree u = 1 ↔ ∃ v : V, M.Adj u v := by
  constructor
  · intro h1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < M.degree u)
    exact ⟨v, (M.mem_neighborFinset u v).mp hv⟩
  · rintro ⟨v, huv⟩
    have hpos : 0 < M.degree u := Finset.card_pos.mpr ⟨v, (M.mem_neighborFinset u v).mpr huv⟩
    have hle : M.degree u ≤ 1 := hM.degree_le_one u
    omega

theorem IsABMatching.degree_eq_zero_iff {A B : Finset V} {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsABMatching A B M) (u : V) :
    M.degree u = 0 ↔ ∀ v : V, ¬ M.Adj u v := by
  have h1 := hM.degree_eq_one_iff u
  have hle := hM.degree_le_one u
  constructor
  · intro h0 v huv
    have : M.degree u = 1 := h1.mpr ⟨v, huv⟩
    omega
  · intro hno
    by_contra hne
    have : M.degree u = 1 := by omega
    obtain ⟨v, huv⟩ := h1.mp this
    exact hno v huv

theorem IsABMatching.degree_eq_zero_of_not_mem {A B : Finset V} {M : SimpleGraph V}
    [DecidableRel M.Adj] (hM : IsABMatching A B M) {u : V} (huA : u ∉ A) (huB : u ∉ B) :
    M.degree u = 0 := by
  rw [hM.degree_eq_zero_iff]
  intro v huv
  rcases hM.edges_between u v huv with ⟨h, _⟩ | ⟨h, _⟩
  · exact huA h
  · exact huB h

theorem IsABMatching.sum_degree_left_eq_sum_degree_right {A B : Finset V}
    (hdisj : Disjoint A B) {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsABMatching A B M) :
    ∑ a ∈ A, M.degree a = ∑ b ∈ B, M.degree b := by
  have hA : ∀ a ∈ A, M.degree a = ∑ b ∈ B, if M.Adj a b then 1 else 0 := by
    intro a ha
    have hnb : M.neighborFinset a = B.filter (fun b => M.Adj a b) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, mem_filter]
      constructor
      · intro hab
        rcases hM.edges_between a b hab with ⟨_, hb⟩ | ⟨haB, _⟩
        · exact ⟨hb, hab⟩
        · exact absurd haB (Finset.disjoint_left.mp hdisj ha)
      · exact fun h => h.2
    simp only [SimpleGraph.degree, hnb, Finset.card_filter]
  have hB : ∀ b ∈ B, M.degree b = ∑ a ∈ A, if M.Adj a b then 1 else 0 := by
    intro b hb
    have hnb : M.neighborFinset b = A.filter (fun a => M.Adj a b) := by
      ext a
      simp only [SimpleGraph.mem_neighborFinset, mem_filter]
      constructor
      · intro hba
        rcases hM.edges_between b a hba with ⟨hbA, _⟩ | ⟨_, haA⟩
        · exact absurd hbA (Finset.disjoint_right.mp hdisj hb)
        · exact ⟨haA, hba.symm⟩
      · exact fun h => h.2.symm
    simp only [SimpleGraph.degree, hnb, Finset.card_filter]
  calc
    ∑ a ∈ A, M.degree a
        = ∑ a ∈ A, ∑ b ∈ B, if M.Adj a b then 1 else 0 := Finset.sum_congr rfl hA
    _ = ∑ b ∈ B, ∑ a ∈ A, if M.Adj a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ B, M.degree b := (Finset.sum_congr rfl hB).symm

theorem IsABMatching.card_matched_left_eq_right {A B : Finset V}
    (hdisj : Disjoint A B) {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsABMatching A B M) :
    (A.filter (fun a => M.degree a = 1)).card = (B.filter (fun b => M.degree b = 1)).card := by
  have hsum : ∀ S : Finset V, (S.filter (fun u => M.degree u = 1)).card = ∑ u ∈ S, M.degree u := by
    intro S
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro u _
    have hle := hM.degree_le_one u
    split_ifs <;> omega
  rw [hsum A, hsum B]
  exact hM.sum_degree_left_eq_sum_degree_right hdisj

theorem IsMaxABMatching.forall_degree_eq_one_left_of_card_le {A B : Finset V}
    (hdisj : Disjoint A B) {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsMaxABMatching A B M) (hcard : A.card ≤ B.card) :
    ∀ a ∈ A, M.degree a = 1 := by
  rcases hM.saturates with hA | hB
  · intro a ha
    obtain ⟨b, _, hab⟩ := hA a ha
    exact (hM.degree_eq_one_iff a).mpr ⟨b, hab⟩
  · have hB_eq : B.filter (fun b => M.degree b = 1) = B := by
      rw [Finset.filter_eq_self]
      intro b hb
      obtain ⟨a, _, hab⟩ := hB b hb
      exact (hM.degree_eq_one_iff b).mpr ⟨a, hab.symm⟩
    have hA_card : (A.filter (fun a => M.degree a = 1)).card = B.card := by
      rw [hM.toIsABMatching.card_matched_left_eq_right hdisj, hB_eq]
    have hA_eq : A.filter (fun a => M.degree a = 1) = A :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro a ha
    rw [← hA_eq] at ha
    exact (mem_filter.mp ha).2

theorem IsMaxABMatching.forall_degree_eq_one_right_of_card_le {A B : Finset V}
    (hdisj : Disjoint A B) {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : IsMaxABMatching A B M) (hcard : B.card ≤ A.card) :
    ∀ b ∈ B, M.degree b = 1 :=
  hM.symm.forall_degree_eq_one_left_of_card_le hdisj.symm hcard

theorem IsABMatching.degree_sup_eq_add [DecidableEq V] {K M : SimpleGraph V}
    [DecidableRel K.Adj] [DecidableRel M.Adj] [DecidableRel (K ⊔ M).Adj]
    {A B : Finset V} (hindep : K.IsIndepSet ((A ∪ B : Finset V) : Set V))
    (hM : IsABMatching A B M) (u : V) :
    (K ⊔ M).degree u = K.degree u + M.degree u := by
  have hunion : (K ⊔ M).neighborFinset u = K.neighborFinset u ∪ M.neighborFinset u := by
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hdisj : Disjoint (K.neighborFinset u) (M.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro w hwK hwM
    have hKuw : K.Adj u w := (K.mem_neighborFinset u w).mp hwK
    have hMuw : M.Adj u w := (M.mem_neighborFinset u w).mp hwM
    rcases hM.edges_between u w hMuw with ⟨huA, hwB⟩ | ⟨huB, hwA⟩
    · exact hindep (mem_coe.mpr (mem_union_left B huA))
        (mem_coe.mpr (mem_union_right A hwB)) hKuw.ne hKuw
    · exact hindep (mem_coe.mpr (mem_union_right A huB))
        (mem_coe.mpr (mem_union_left B hwA)) hKuw.ne hKuw
  simp only [SimpleGraph.degree, hunion, card_union_of_disjoint hdisj]

end MatchingDegrees

end BipartiteMatching

section MatchingTheorem

private lemma completeBipartiteJoin_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) (A B : Finset V) (P : V → Prop) [DecidablePred P] :
    (completeBipartiteJoin K A B).induce { u : V | P u } =
      completeBipartiteJoin (K.induce { u : V | P u })
        (Finset.univ.filter (fun u : { u : V // P u } => u.1 ∈ A))
        (Finset.univ.filter (fun u : { u : V // P u } => u.1 ∈ B)) := by
  ext u v
  simp only [SimpleGraph.induce_adj, completeBipartiteJoin, mem_filter, mem_univ, true_and,
    ne_eq, Subtype.ext_iff]

private theorem matching_theorem_aux (hDel : MaxDegDeletionResiduePremise) :
    ∀ (n : ℕ), ∀ {V : Type u} [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (K : SimpleGraph V) [DecidableRel K.Adj] (A B : Finset V),
        Disjoint A B →
        K.IsIndepSet ((A ∪ B : Finset V) : Set V) →
        ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj) (_ : DecidableRel (K ⊔ M).Adj),
          IsMaxABMatching A B M ∧
          SimpleGraph.residue (K ⊔ M) ≤ (completeBipartiteJoin K A B).indepNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard K _ A B hdisj hindep

    have main : ∀ (A B : Finset V),
        Disjoint A B →
        K.IsIndepSet ((A ∪ B : Finset V) : Set V) →
        A.card ≤ B.card →
        ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj) (_ : DecidableRel (K ⊔ M).Adj),
          IsMaxABMatching A B M ∧
          SimpleGraph.residue (K ⊔ M) ≤ (completeBipartiteJoin K A B).indepNum := by
      intro A B hdisj hindep hAB_card

      by_cases hA_empty : A = ∅
      · subst hA_empty
        let _ : DecidableRel (⊥ : SimpleGraph V).Adj := inferInstance
        let _ : DecidableRel (K ⊔ (⊥ : SimpleGraph V)).Adj := fun u v =>
          decidable_of_iff (K.Adj u v) (by simp)
        refine ⟨⊥, inferInstance, inferInstance, ?_, ?_⟩
        · refine ⟨⟨fun _ _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩,
            Or.inl (by simp)⟩
        · have hT : completeBipartiteJoin K ∅ B = K := completeBipartiteJoin_empty_left K B
          rw [hT]
          have hres_eq : SimpleGraph.residue (K ⊔ (⊥ : SimpleGraph V)) = SimpleGraph.residue K := by
            apply residue_eq_of_iso
            exact { toEquiv := Equiv.refl V, map_rel_iff' := by simp }
          rw [hres_eq]
          exact residue_le_indepNum_of_maxDegDeletion K hDel
      ·
        have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA_empty
        have hB_ne : B.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hA_ne.card_pos hAB_card)
        let U : Finset V := Finset.univ \ B
        have hU_ne : U.Nonempty := by
          obtain ⟨a₀, ha₀⟩ := hA_ne
          exact ⟨a₀, mem_sdiff.mpr ⟨mem_univ a₀, Finset.disjoint_left.mp hdisj ha₀⟩⟩
        let fixedDeg (u : V) : ℕ := if u ∈ A then K.degree u + 1 else K.degree u
        obtain ⟨v, hvU, hv_max⟩ := Finset.exists_max_image U fixedDeg hU_ne
        have hv_notB : v ∉ B := (mem_sdiff.mp hvU).2
        set p : ℕ := fixedDeg v
        have hp_pos : 0 < p := by
          obtain ⟨a₀, ha₀⟩ := hA_ne
          have ha₀U : a₀ ∈ U := mem_sdiff.mpr ⟨mem_univ a₀, Finset.disjoint_left.mp hdisj ha₀⟩
          have hle := hv_max a₀ ha₀U
          have ha₀_deg : fixedDeg a₀ = K.degree a₀ + 1 := if_pos ha₀
          omega
        obtain ⟨b₀, hb₀B, hq_max⟩ := Finset.exists_max_image B (fun b => K.degree b) hB_ne
        set q : ℕ := K.degree b₀
        by_cases hpq : q + 1 ≤ p
        ·
          let V' := { u : V // u ≠ v }
          have hcard_V' : Fintype.card V' < n := by
            have h := card_subtype_not_mem ({v} : Finset V)
            have hcard_eq : Fintype.card V' = Fintype.card { u : V // u ∉ ({v} : Finset V) } := by
              apply Fintype.card_congr
              exact { toFun := fun u => ⟨u.1, by simpa using u.2⟩
                      invFun := fun u => ⟨u.1, by simpa using u.2⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
            simp only [card_singleton] at h
            omega
          let K' : SimpleGraph V' := K.induce { u : V | u ≠ v }
          let A' : Finset V' := Finset.univ.filter (fun u : V' => u.1 ∈ A)
          let B' : Finset V' := Finset.univ.filter (fun u : V' => u.1 ∈ B)
          have hdisj' : Disjoint A' B' := by
            rw [Finset.disjoint_left]
            intro u huA huB
            exact Finset.disjoint_left.mp hdisj (mem_filter.mp huA).2 (mem_filter.mp huB).2
          have hindep' : K'.IsIndepSet ((A' ∪ B' : Finset V') : Set V') := by
            intro x hx y hy hxy
            have hxAB : x.1 ∈ A ∪ B := by
              rcases mem_union.mp (mem_coe.mp hx) with h | h
              · exact mem_union_left B (mem_filter.mp h).2
              · exact mem_union_right A (mem_filter.mp h).2
            have hyAB : y.1 ∈ A ∪ B := by
              rcases mem_union.mp (mem_coe.mp hy) with h | h
              · exact mem_union_left B (mem_filter.mp h).2
              · exact mem_union_right A (mem_filter.mp h).2
            exact hindep (mem_coe.mpr hxAB) (mem_coe.mpr hyAB) (fun h => hxy (Subtype.ext h))
          have hA'_card_eq : A'.card = (A.erase v).card := by
            rw [card_univ_filter_subtype]
            congr 1
            ext u
            simp [and_comm]
          have hB'_card_eq : B'.card = B.card := by
            rw [card_univ_filter_subtype]
            have hfilt : B.filter (fun u : V => u ≠ v) = B := by
              rw [Finset.filter_eq_self]
              intro u hu hEq
              exact hv_notB (hEq ▸ hu)
            rw [hfilt]
          have hA'B'_card : A'.card ≤ B'.card := by
            rw [hA'_card_eq, hB'_card_eq]
            exact (Finset.card_erase_le).trans hAB_card
          obtain ⟨M', hdecM', hdecKM', hM', hres'⟩ :=
            ih (Fintype.card V') hcard_V' rfl K' A' B' hdisj' hindep'
          have hM'_satA : ∀ a ∈ A', M'.degree a = 1 :=
            hM'.forall_degree_eq_one_left_of_card_le hdisj' hA'B'_card

          have hExt : ∃ M : SimpleGraph V,
              IsMaxABMatching A B M ∧
              (∀ x y : V', M.Adj x.1 y.1 ↔ M'.Adj x y) := by
            by_cases hvA : v ∈ A
            ·
              have hlt_AB' : A'.card < B'.card := by
                have her := Finset.card_erase_add_one hvA
                omega
              have hex_unm : ∃ bstar ∈ B', M'.degree bstar = 0 := by
                by_contra hall
                push Not at hall
                have hB'_all : B'.filter (fun b => M'.degree b = 1) = B' := by
                  rw [Finset.filter_eq_self]
                  intro b hb
                  have hne0 := hall b hb
                  have hle1 := hM'.degree_le_one b
                  omega
                have hA'_all : A'.filter (fun a => M'.degree a = 1) = A' := by
                  rw [Finset.filter_eq_self]
                  exact hM'_satA
                have heq := hM'.toIsABMatching.card_matched_left_eq_right hdisj'
                rw [hA'_all, hB'_all] at heq
                omega
              obtain ⟨bstar, hbstar_B', hbstar_deg0⟩ := hex_unm
              have hbstar_B : bstar.1 ∈ B := (mem_filter.mp hbstar_B').2
              have hbstar_ne_v : bstar.1 ≠ v := bstar.2
              have hbstar_noM' : ∀ w : V', ¬ M'.Adj bstar w :=
                (hM'.toIsABMatching.degree_eq_zero_iff bstar).mp hbstar_deg0
              let M : SimpleGraph V :=
                { Adj := fun x y =>
                    (∃ (hx : x ≠ v) (hy : y ≠ v), M'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
                    (x = v ∧ y = bstar.1) ∨ (x = bstar.1 ∧ y = v)
                  symm := ⟨fun _ _ h => by
                    rcases h with ⟨hx, hy, hMxy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl ⟨hy, hx, hMxy.symm⟩
                    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                  loopless := ⟨fun x h => by
                    rcases h with ⟨hx, _, hMxx⟩ | ⟨rfl, hvb⟩ | ⟨hxb, hxv⟩
                    · exact M'.loopless.irrefl ⟨x, hx⟩ hMxx
                    · exact hbstar_ne_v hvb.symm
                    · exact hbstar_ne_v (hxb.symm.trans hxv)⟩ }
              refine ⟨M, ⟨⟨?_, ?_⟩, Or.inl ?_⟩, ?_⟩
              · intro x y hxy
                rcases hxy with ⟨hx, hy, hMxy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hM'.edges_between ⟨x, hx⟩ ⟨y, hy⟩ hMxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
                  · exact Or.inr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
                · exact Or.inl ⟨hvA, hbstar_B⟩
                · exact Or.inr ⟨hbstar_B, hvA⟩
              · intro x y z hxy hxz
                rcases hxy with ⟨hx1, hy1, hMxy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rcases hxz with ⟨hx2, hz2, hMxz⟩ | ⟨hxv, _⟩ | ⟨hxb, _⟩
                  · have hEq := hM'.unique_neighbor ⟨x, hx1⟩ ⟨y, hy1⟩ ⟨z, hz2⟩ hMxy hMxz
                    exact congrArg Subtype.val hEq
                  · exact absurd hxv hx1
                  · have hsub : (⟨x, hx1⟩ : V') = bstar := Subtype.ext hxb
                    exact absurd (hsub ▸ hMxy) (hbstar_noM' ⟨y, hy1⟩)
                · rcases hxz with ⟨hx2, _, _⟩ | ⟨_, rfl⟩ | ⟨hvb, _⟩
                  · exact absurd rfl hx2
                  · rfl
                  · exact absurd hvb.symm hbstar_ne_v
                · rcases hxz with ⟨hx2, hz2, hMxz⟩ | ⟨hbv, _⟩ | ⟨_, rfl⟩
                  · have hsub : (⟨bstar.1, hx2⟩ : V') = bstar := Subtype.ext rfl
                    exact absurd (hsub ▸ hMxz) (hbstar_noM' ⟨z, hz2⟩)
                  · exact absurd hbv hbstar_ne_v
                  · rfl
              · intro a ha
                by_cases hav : a = v
                · subst hav
                  exact ⟨bstar.1, hbstar_B, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
                · have ha' : (⟨a, hav⟩ : V') ∈ A' := mem_filter.mpr ⟨mem_univ _, ha⟩
                  obtain ⟨b', hab'⟩ := (hM'.toIsABMatching.degree_eq_one_iff ⟨a, hav⟩).mp (hM'_satA _ ha')
                  have hb'B : b'.1 ∈ B := by
                    rcases hM'.edges_between ⟨a, hav⟩ b' hab' with ⟨_, hb⟩ | ⟨haB, _⟩
                    · exact (mem_filter.mp hb).2
                    · exact absurd (mem_filter.mp haB).2 (Finset.disjoint_left.mp hdisj ha)
                  exact ⟨b'.1, hb'B, Or.inl ⟨hav, b'.2, hab'⟩⟩
              · intro x y
                simp only [M]
                constructor
                · rintro (⟨_, _, hMxy⟩ | ⟨hxv, _⟩ | ⟨_, hyv⟩)
                  · exact hMxy
                  · exact absurd hxv x.2
                  · exact absurd hyv y.2
                · intro hMxy
                  exact Or.inl ⟨x.2, y.2, hMxy⟩
            ·
              let M : SimpleGraph V :=
                { Adj := fun x y => ∃ (hx : x ≠ v) (hy : y ≠ v), M'.Adj ⟨x, hx⟩ ⟨y, hy⟩
                  symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
                  loopless := ⟨fun x ⟨hx, _, h⟩ => M'.loopless.irrefl ⟨x, hx⟩ h⟩ }
              refine ⟨M, ⟨⟨?_, ?_⟩, Or.inl ?_⟩, ?_⟩
              · intro x y ⟨hx, hy, hMxy⟩
                rcases hM'.edges_between ⟨x, hx⟩ ⟨y, hy⟩ hMxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
                · exact Or.inr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
              · intro x y z ⟨hx1, hy1, hMxy⟩ ⟨_, hz2, hMxz⟩
                exact congrArg Subtype.val (hM'.unique_neighbor ⟨x, hx1⟩ ⟨y, hy1⟩ ⟨z, hz2⟩ hMxy hMxz)
              · intro a ha
                have hav : a ≠ v := fun h => hvA (h ▸ ha)
                have ha' : (⟨a, hav⟩ : V') ∈ A' := mem_filter.mpr ⟨mem_univ _, ha⟩
                obtain ⟨b', hab'⟩ := (hM'.toIsABMatching.degree_eq_one_iff ⟨a, hav⟩).mp (hM'_satA _ ha')
                have hb'B : b'.1 ∈ B := by
                  rcases hM'.edges_between ⟨a, hav⟩ b' hab' with ⟨_, hb⟩ | ⟨haB, _⟩
                  · exact (mem_filter.mp hb).2
                  · exact absurd (mem_filter.mp haB).2 (Finset.disjoint_left.mp hdisj ha)
                exact ⟨b'.1, hb'B, ⟨hav, b'.2, hab'⟩⟩
              · intro x y
                simp only [M]
                exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩
          obtain ⟨M, hM, hM_ind⟩ := hExt
          let hdecM : DecidableRel M.Adj := Classical.decRel M.Adj
          let hdecH : DecidableRel (K ⊔ M).Adj := Classical.decRel (K ⊔ M).Adj
          let H : SimpleGraph V := K ⊔ M
          have hM_satA : ∀ a ∈ A, M.degree a = 1 :=
            hM.forall_degree_eq_one_left_of_card_le hdisj hAB_card
          have hH_deg_outB : ∀ u : V, u ∉ B → H.degree u = fixedDeg u := by
            intro u huB
            rw [hM.toIsABMatching.degree_sup_eq_add hindep u]
            dsimp only [fixedDeg]
            split_ifs with huA
            · rw [hM_satA u huA]
            · rw [hM.toIsABMatching.degree_eq_zero_of_not_mem huA huB, add_zero]
          have hH_deg_v : H.degree v = p := hH_deg_outB v hv_notB
          have hH_max : ∀ u : V, H.degree u ≤ H.degree v := by
            intro u
            rw [hH_deg_v]
            by_cases huB : u ∈ B
            · rw [hM.toIsABMatching.degree_sup_eq_add hindep u]
              have hK_le : K.degree u ≤ q := hq_max u huB
              have hM_le : M.degree u ≤ 1 := hM.toIsABMatching.degree_le_one u
              omega
            · rw [hH_deg_outB u huB]
              exact hv_max u (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
          have hH_pos : 0 < H.degree v := hH_deg_v ▸ hp_pos
          have hdel_v : SimpleGraph.residue H ≤ SimpleGraph.residue (H.induce { u : V | u ≠ v }) :=
            hDel.apply H v hH_max hH_pos
          let iso : H.induce { u : V | u ≠ v } ≃g K' ⊔ M' :=
            { toEquiv := Equiv.refl V'
              map_rel_iff' := by
                intro x y
                change K.Adj x.1 y.1 ∨ M'.Adj x y ↔ K.Adj x.1 y.1 ∨ M.Adj x.1 y.1
                rw [hM_ind x y] }
          have hT'_le : (completeBipartiteJoin K' A' B').indepNum ≤
              (completeBipartiteJoin K A B).indepNum := by
            rw [← completeBipartiteJoin_induce_eq K A B (fun u : V => u ≠ v)]
            exact induce_indepNum_le (completeBipartiteJoin K A B) { u : V | u ≠ v }
          refine ⟨M, hdecM, hdecH, hM, ?_⟩
          calc
            SimpleGraph.residue H
                ≤ SimpleGraph.residue (H.induce { u : V | u ≠ v }) := hdel_v
            _ = SimpleGraph.residue (K' ⊔ M') := residue_eq_of_iso iso
            _ ≤ (completeBipartiteJoin K' A' B').indepNum := hres'
            _ ≤ (completeBipartiteJoin K A B).indepNum := hT'_le
        ·
          have hp_le_q : p ≤ q := by omega
          have hq_pos : 0 < q := by omega
          let S : Finset V := B.filter (fun b => K.degree b = q)
          have hS_sub_B : S ⊆ B := Finset.filter_subset _ _
          have hb₀_S : b₀ ∈ S := mem_filter.mpr ⟨hb₀B, rfl⟩
          have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨b₀, hb₀_S⟩
          let V' := { u : V // u ∉ S }
          have hcard_V'_sum : Fintype.card V' + S.card = n := by
            simpa [V', hcard] using card_subtype_not_mem S
          have hcard_V' : Fintype.card V' < n := by omega
          let K' : SimpleGraph V' := K.induce { u : V | u ∉ S }
          let A' : Finset V' := Finset.univ.filter (fun u : V' => u.1 ∈ A)
          let B' : Finset V' := Finset.univ.filter (fun u : V' => u.1 ∈ B)
          have hdisj_AS : Disjoint A S := Disjoint.mono_right hS_sub_B hdisj
          have hdisj' : Disjoint A' B' := by
            rw [Finset.disjoint_left]
            intro u huA huB
            exact Finset.disjoint_left.mp hdisj (mem_filter.mp huA).2 (mem_filter.mp huB).2
          have hindep' : K'.IsIndepSet ((A' ∪ B' : Finset V') : Set V') := by
            intro x hx y hy hxy
            have hxAB : x.1 ∈ A ∪ B := by
              rcases mem_union.mp (mem_coe.mp hx) with h | h
              · exact mem_union_left B (mem_filter.mp h).2
              · exact mem_union_right A (mem_filter.mp h).2
            have hyAB : y.1 ∈ A ∪ B := by
              rcases mem_union.mp (mem_coe.mp hy) with h | h
              · exact mem_union_left B (mem_filter.mp h).2
              · exact mem_union_right A (mem_filter.mp h).2
            exact hindep (mem_coe.mpr hxAB) (mem_coe.mpr hyAB) (fun h => hxy (Subtype.ext h))
          have hA'_card : A'.card = A.card := by
            rw [card_univ_filter_subtype]
            have hfilt : A.filter (fun u : V => u ∉ S) = A := by
              rw [Finset.filter_eq_self]
              intro u hu
              exact Finset.disjoint_left.mp hdisj_AS hu
            rw [hfilt]
          have hB'_card_add : B'.card + S.card = B.card := by
            rw [card_univ_filter_subtype]
            have hfilt : B.filter (fun u : V => u ∉ S) = B \ S := by
              ext u
              simp [mem_sdiff]
            rw [hfilt, Finset.card_sdiff_add_card_eq_card hS_sub_B]
          obtain ⟨M', hdecM', hdecKM', hM', hres'⟩ :=
            ih (Fintype.card V') hcard_V' rfl K' A' B' hdisj' hindep'

          let A'_unm : Finset V' := A'.filter (fun a => M'.degree a = 0)
          let A'_mat : Finset V' := A'.filter (fun a => M'.degree a = 1)
          have hA'_split : A'_unm.card + A'_mat.card = A.card := by
            have hdisj_um : Disjoint A'_unm A'_mat := by
              rw [Finset.disjoint_left]
              intro a h0 h1
              have d0 := (mem_filter.mp h0).2
              have d1 := (mem_filter.mp h1).2
              omega
            have hunion : A'_unm ∪ A'_mat = A' := by
              ext a
              simp only [A'_unm, A'_mat, mem_union, mem_filter]
              constructor
              · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
              · intro ha
                have hle := hM'.toIsABMatching.degree_le_one a
                by_cases h0 : M'.degree a = 0
                · exact Or.inl ⟨ha, h0⟩
                · exact Or.inr ⟨ha, by omega⟩
            rw [← card_union_of_disjoint hdisj_um, hunion, hA'_card]
          have hA'_unm_le_S : A'_unm.card ≤ S.card := by
            rcases hM'.saturates with hsatA | hsatB
            · have hempty : A'_unm = ∅ := by
                ext a
                simp only [A'_unm, mem_filter, notMem_empty, iff_false, not_and]
                intro ha hdeg0
                obtain ⟨b, _, hab⟩ := hsatA a ha
                have h1 := (hM'.toIsABMatching.degree_eq_one_iff a).mpr ⟨b, hab⟩
                omega
              rw [hempty, card_empty]
              exact Nat.zero_le _
            · have hB'_all : B'.filter (fun b => M'.degree b = 1) = B' := by
                rw [Finset.filter_eq_self]
                intro b hb
                obtain ⟨a, _, hab⟩ := hsatB b hb
                exact (hM'.toIsABMatching.degree_eq_one_iff b).mpr ⟨a, hab.symm⟩
              have hmat_eq : A'_mat.card = B'.card := by
                dsimp only [A'_mat]
                rw [hM'.toIsABMatching.card_matched_left_eq_right hdisj', hB'_all]
              omega
          let A_unm : Finset V := A'_unm.map ⟨Subtype.val, Subtype.val_injective⟩
          have hA_unm_sub_A : A_unm ⊆ A := by
            intro a ha
            rcases mem_map.mp ha with ⟨a', ha', rfl⟩
            exact (mem_filter.mp (mem_filter.mp ha').1).2
          have hA_unm_card : A_unm.card = A'_unm.card := card_map _
          have hA_unm_le_S : A_unm.card ≤ S.card := hA_unm_card ▸ hA'_unm_le_S
          obtain ⟨S₁, hS₁_sub_S, hS₁_card⟩ := Finset.exists_subset_card_eq hA_unm_le_S
          have hcard_types : Fintype.card { a : V // a ∈ A_unm } =
              Fintype.card { s : V // s ∈ S₁ } := by
            rw [Fintype.card_coe, Fintype.card_coe, hS₁_card]
          let e : { a : V // a ∈ A_unm } ≃ { s : V // s ∈ S₁ } :=
            Fintype.equivOfCardEq hcard_types
          have hdisj_unm_S : Disjoint A_unm S := Disjoint.mono_left hA_unm_sub_A hdisj_AS
          have hdisj_unm_S₁ : Disjoint A_unm S₁ := Disjoint.mono_right hS₁_sub_S hdisj_unm_S
          have hA_unm_noM' : ∀ (a : V) (ha : a ∈ A_unm) (haS : a ∉ S) (w : V'),
              ¬ M'.Adj ⟨a, haS⟩ w := by
            intro a ha haS w
            rcases mem_map.mp ha with ⟨a', ha', ha_eq⟩
            have hsub : (⟨a, haS⟩ : V') = a' := Subtype.ext ha_eq.symm
            rw [hsub]
            exact (hM'.toIsABMatching.degree_eq_zero_iff a').mp (mem_filter.mp ha').2 w

          let M : SimpleGraph V :=
            { Adj := fun x y =>
                (∃ (hx : x ∉ S) (hy : y ∉ S), M'.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
                (∃ (hx : x ∈ A_unm) (hy : y ∈ S₁), (e ⟨x, hx⟩).1 = y) ∨
                (∃ (hy : y ∈ A_unm) (hx : x ∈ S₁), (e ⟨y, hy⟩).1 = x)
              symm := ⟨fun _ _ h => by
                rcases h with ⟨hx, hy, hMxy⟩ | ⟨hx, hy, heq⟩ | ⟨hy, hx, heq⟩
                · exact Or.inl ⟨hy, hx, hMxy.symm⟩
                · exact Or.inr (Or.inr ⟨hx, hy, heq⟩)
                · exact Or.inr (Or.inl ⟨hy, hx, heq⟩)⟩
              loopless := ⟨fun x h => by
                rcases h with ⟨hx, _, hMxx⟩ | ⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩
                · exact M'.loopless.irrefl ⟨x, hx⟩ hMxx
                · exact Finset.disjoint_left.mp hdisj_unm_S₁ hx1 hx2
                · exact Finset.disjoint_left.mp hdisj_unm_S₁ hx1 hx2⟩ }
          have hM : IsMaxABMatching A B M := by
            refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
            · intro x y hxy
              rcases hxy with ⟨hx, hy, hMxy⟩ | ⟨hx, hy, _⟩ | ⟨hy, hx, _⟩
              · rcases hM'.edges_between ⟨x, hx⟩ ⟨y, hy⟩ hMxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
                · exact Or.inr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
              · exact Or.inl ⟨hA_unm_sub_A hx, hS_sub_B (hS₁_sub_S hy)⟩
              · exact Or.inr ⟨hS_sub_B (hS₁_sub_S hx), hA_unm_sub_A hy⟩
            · intro x y z hxy hxz
              rcases hxy with ⟨hx1, hy1, hMxy⟩ | ⟨hx1, hy1, hyeq⟩ | ⟨hy1, hx1, hxeq⟩
              · rcases hxz with ⟨_, hz2, hMxz⟩ | ⟨hx2, _, _⟩ | ⟨_, hx2, _⟩
                · exact congrArg Subtype.val
                    (hM'.unique_neighbor ⟨x, hx1⟩ ⟨y, hy1⟩ ⟨z, hz2⟩ hMxy hMxz)
                · exact absurd hMxy (hA_unm_noM' x hx2 hx1 ⟨y, hy1⟩)
                · exact absurd (hS₁_sub_S hx2) hx1
              · rcases hxz with ⟨hx2, hz2, hMxz⟩ | ⟨hx2, _, hzeq⟩ | ⟨_, hx2, _⟩
                · exact absurd hMxz (hA_unm_noM' x hx1 hx2 ⟨z, hz2⟩)
                · exact hyeq.symm.trans hzeq
                · exact absurd hx2 (Finset.disjoint_left.mp hdisj_unm_S₁ hx1)
              · rcases hxz with ⟨hx2, _, _⟩ | ⟨hx2, _, _⟩ | ⟨hz2, hx2, hzeq⟩
                · exact absurd (hS₁_sub_S hx1) hx2
                · exact absurd hx1 (Finset.disjoint_left.mp hdisj_unm_S₁ hx2)
                · have hsub : e ⟨y, hy1⟩ = e ⟨z, hz2⟩ := Subtype.ext (hxeq.trans hzeq.symm)
                  exact congrArg Subtype.val (e.injective hsub)
            · intro a ha
              by_cases ha_unm : a ∈ A_unm
              · refine ⟨(e ⟨a, ha_unm⟩).1, hS_sub_B (hS₁_sub_S (e ⟨a, ha_unm⟩).2), ?_⟩
                exact Or.inr (Or.inl ⟨ha_unm, (e ⟨a, ha_unm⟩).2, rfl⟩)
              · have haS : a ∉ S := Finset.disjoint_left.mp hdisj_AS ha
                have ha' : (⟨a, haS⟩ : V') ∈ A' := mem_filter.mpr ⟨mem_univ _, ha⟩
                have hne0 : M'.degree ⟨a, haS⟩ ≠ 0 := by
                  intro h0
                  have hmem : (⟨a, haS⟩ : V') ∈ A'_unm := mem_filter.mpr ⟨ha', h0⟩
                  exact ha_unm (mem_map.mpr ⟨⟨a, haS⟩, hmem, rfl⟩)
                have hdeg1 : M'.degree ⟨a, haS⟩ = 1 := by
                  have := hM'.toIsABMatching.degree_le_one ⟨a, haS⟩
                  omega
                obtain ⟨b', hab'⟩ := (hM'.toIsABMatching.degree_eq_one_iff ⟨a, haS⟩).mp hdeg1
                have hb'B : b'.1 ∈ B := by
                  rcases hM'.edges_between ⟨a, haS⟩ b' hab' with ⟨_, hb⟩ | ⟨haB, _⟩
                  · exact (mem_filter.mp hb).2
                  · exact absurd (mem_filter.mp haB).2 (Finset.disjoint_left.mp hdisj ha)
                exact ⟨b'.1, hb'B, Or.inl ⟨haS, b'.2, hab'⟩⟩
          let hdecM : DecidableRel M.Adj := Classical.decRel M.Adj
          let hdecH : DecidableRel (K ⊔ M).Adj := Classical.decRel (K ⊔ M).Adj
          let H : SimpleGraph V := K ⊔ M
          have hM_satA : ∀ a ∈ A, M.degree a = 1 :=
            hM.forall_degree_eq_one_left_of_card_le hdisj hAB_card

          have hH_deg_S₁ : ∀ s ∈ S₁, H.degree s = q + 1 := by
            intro s hs₁
            have hsS : s ∈ S := hS₁_sub_S hs₁
            have hKs : K.degree s = q := (mem_filter.mp hsS).2
            have hMs : M.degree s = 1 := by
              rw [hM.toIsABMatching.degree_eq_one_iff]
              refine ⟨(e.symm ⟨s, hs₁⟩).1, Or.inr (Or.inr ⟨(e.symm ⟨s, hs₁⟩).2, hs₁, ?_⟩)⟩
              exact congrArg Subtype.val (e.apply_symm_apply ⟨s, hs₁⟩)
            rw [hM.toIsABMatching.degree_sup_eq_add hindep s, hKs, hMs]
          have hH_deg_S₀ : ∀ s ∈ S, s ∉ S₁ → H.degree s = q := by
            intro s hsS hs₁
            have hKs : K.degree s = q := (mem_filter.mp hsS).2
            have hMs : M.degree s = 0 := by
              rw [hM.toIsABMatching.degree_eq_zero_iff]
              intro w hsw
              rcases hsw with ⟨hs_notS, _, _⟩ | ⟨hs_unm, _, _⟩ | ⟨_, hs_S₁, _⟩
              · exact hs_notS hsS
              · exact Finset.disjoint_left.mp hdisj_unm_S hs_unm hsS
              · exact hs₁ hs_S₁
            rw [hM.toIsABMatching.degree_sup_eq_add hindep s, hKs, hMs, add_zero]
          have hH_deg_notS : ∀ u : V, u ∉ S → H.degree u ≤ q := by
            intro u huS
            rw [hM.toIsABMatching.degree_sup_eq_add hindep u]
            by_cases huB : u ∈ B
            · have hKle : K.degree u ≤ q := hq_max u huB
              have hKne : K.degree u ≠ q := fun hq_eq => huS (mem_filter.mpr ⟨huB, hq_eq⟩)
              have hMle : M.degree u ≤ 1 := hM.toIsABMatching.degree_le_one u
              omega
            · have huU : u ∈ U := mem_sdiff.mpr ⟨mem_univ u, huB⟩
              have hfle : fixedDeg u ≤ p := hv_max u huU
              by_cases huA : u ∈ A
              · have hM1 : M.degree u = 1 := hM_satA u huA
                have hf : fixedDeg u = K.degree u + 1 := if_pos huA
                omega
              · have hM0 : M.degree u = 0 := hM.toIsABMatching.degree_eq_zero_of_not_mem huA huB
                have hf : fixedDeg u = K.degree u := if_neg huA
                omega
          have hS_indep_H : H.IsIndepSet (S : Set V) := by
            intro x hx y hy hxy hHxy
            have hxB : x ∈ B := hS_sub_B (mem_coe.mp hx)
            have hyB : y ∈ B := hS_sub_B (mem_coe.mp hy)
            rcases (SimpleGraph.sup_adj K M x y).mp hHxy with hKxy | hMxy
            · exact hindep (mem_coe.mpr (mem_union_right A hxB))
                (mem_coe.mpr (mem_union_right A hyB)) hxy hKxy
            · rcases hM.edges_between x y hMxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
              · exact Finset.disjoint_left.mp hdisj hxA hxB
              · exact Finset.disjoint_left.mp hdisj hyA hyB

          have hH_max_q1 : ∀ u : V, H.degree u ≤ q + 1 := by
            intro u
            by_cases huS : u ∈ S
            · by_cases huS₁ : u ∈ S₁
              · rw [hH_deg_S₁ u huS₁]
              · rw [hH_deg_S₀ u huS huS₁]; omega
            · have := hH_deg_notS u huS; omega
          have hS₁_indep_H : H.IsIndepSet (S₁ : Set V) :=
            fun x hx y hy hxy => hS_indep_H (mem_coe.mpr (hS₁_sub_S (mem_coe.mp hx)))
              (mem_coe.mpr (hS₁_sub_S (mem_coe.mp hy))) hxy
          let H₁ : SimpleGraph { u : V // u ∉ S₁ } := H.induce { u : V | u ∉ S₁ }
          have hdel1 : SimpleGraph.residue H ≤ SimpleGraph.residue H₁ :=
            residue_le_induce_compl_of_indep_maxDeg H S₁ (q + 1) (Nat.succ_pos q)
              hS₁_indep_H hH_deg_S₁ hH_max_q1 hDel

          let S₀' : Finset { u : V // u ∉ S₁ } := Finset.univ.filter (fun u => u.1 ∈ S)
          have hS₀'_indep : H₁.IsIndepSet (S₀' : Set { u : V // u ∉ S₁ }) := by
            intro x hx y hy hxy
            exact hS_indep_H (mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).2)
              (mem_coe.mpr (mem_filter.mp (mem_coe.mp hy)).2) (fun h => hxy (Subtype.ext h))
          have hS₀'_deg : ∀ s ∈ S₀', H₁.degree s = q := by
            intro s hs
            have hsS : s.1 ∈ S := (mem_filter.mp hs).2
            have hno : ∀ w : V, H.Adj s.1 w → w ∉ S₁ := by
              intro w hsw hwS₁
              have hwS : w ∈ S := hS₁_sub_S hwS₁
              exact hS_indep_H (mem_coe.mpr hsS) (mem_coe.mpr hwS) hsw.ne hsw
            calc
              H₁.degree s = H.degree s.1 :=
                induce_degree_eq_of_no_adj_outside H { u : V | u ∉ S₁ } s hno
              _ = q := hH_deg_S₀ s.1 hsS s.2
          have hH₁_max : ∀ u : { u : V // u ∉ S₁ }, H₁.degree u ≤ q := by
            intro u
            by_cases huS : u.1 ∈ S
            · rw [hS₀'_deg u (mem_filter.mpr ⟨mem_univ u, huS⟩)]
            · exact (induce_degree_le H { w : V | w ∉ S₁ } u).trans (hH_deg_notS u.1 huS)
          have hdel2 : SimpleGraph.residue H₁ ≤
              SimpleGraph.residue (H₁.induce { u : { u : V // u ∉ S₁ } | u ∉ S₀' }) :=
            residue_le_induce_compl_of_indep_maxDeg H₁ S₀' q hq_pos
              hS₀'_indep hS₀'_deg hH₁_max hDel

          let iso : H₁.induce { u : { u : V // u ∉ S₁ } | u ∉ S₀' } ≃g K' ⊔ M' :=
            { toFun := fun u => ⟨u.1.1, fun h => u.2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
              invFun := fun u =>
                ⟨⟨u.1, fun h => u.2 (hS₁_sub_S h)⟩, fun h => u.2 (mem_filter.mp h).2⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl
              map_rel_iff' := by
                intro x y
                have hxS : x.1.1 ∉ S := fun h => x.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
                have hyS : y.1.1 ∉ S := fun h => y.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
                have hM_iff : M.Adj x.1.1 y.1.1 ↔ M'.Adj ⟨x.1.1, hxS⟩ ⟨y.1.1, hyS⟩ := by
                  simp only [M]
                  constructor
                  · rintro (⟨_, _, h⟩ | ⟨_, hy₁, _⟩ | ⟨_, hx₁, _⟩)
                    · exact h
                    · exact absurd (hS₁_sub_S hy₁) hyS
                    · exact absurd (hS₁_sub_S hx₁) hxS
                  · intro h
                    exact Or.inl ⟨hxS, hyS, h⟩
                change (K.Adj x.1.1 y.1.1 ∨ M'.Adj ⟨x.1.1, hxS⟩ ⟨y.1.1, hyS⟩) ↔
                  (K.Adj x.1.1 y.1.1 ∨ M.Adj x.1.1 y.1.1)
                rw [hM_iff] }
          have hT'_le : (completeBipartiteJoin K' A' B').indepNum ≤
              (completeBipartiteJoin K A B).indepNum := by
            rw [← completeBipartiteJoin_induce_eq K A B (fun u : V => u ∉ S)]
            exact induce_indepNum_le (completeBipartiteJoin K A B) { u : V | u ∉ S }
          refine ⟨M, hdecM, hdecH, hM, ?_⟩
          calc
            SimpleGraph.residue H
                ≤ SimpleGraph.residue H₁ := hdel1
            _ ≤ SimpleGraph.residue (H₁.induce { u : { u : V // u ∉ S₁ } | u ∉ S₀' }) := hdel2
            _ = SimpleGraph.residue (K' ⊔ M') := residue_eq_of_iso iso
            _ ≤ (completeBipartiteJoin K' A' B').indepNum := hres'
            _ ≤ (completeBipartiteJoin K A B).indepNum := hT'_le

    rcases le_total A.card B.card with hle | hle
    · exact main A B hdisj hindep hle
    · have hindep' : K.IsIndepSet ((B ∪ A : Finset V) : Set V) := by
        rwa [Finset.union_comm]
      obtain ⟨M, hdecM, hdecKM, hM, hres⟩ := main B A hdisj.symm hindep' hle
      refine ⟨M, hdecM, hdecKM, hM.symm, ?_⟩
      rwa [completeBipartiteJoin_comm] at hres

theorem matching_theorem_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (A B : Finset V) (hdisj : Disjoint A B)
    (hindep : K.IsIndepSet ((A ∪ B : Finset V) : Set V))
    (hDel : MaxDegDeletionResiduePremise) :
    ∃ (M : SimpleGraph V) (_ : DecidableRel M.Adj) (_ : DecidableRel (K ⊔ M).Adj),
      IsMaxABMatching A B M ∧
      SimpleGraph.residue (K ⊔ M) ≤ (completeBipartiteJoin K A B).indepNum :=
  matching_theorem_aux hDel (Fintype.card V) rfl K A B hdisj hindep

end MatchingTheorem

section IMRAndWOWII61

theorem completeBipartiteJoin_removeBetween_indepNum_eq_max
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    (completeBipartiteJoin (removeBetween G A B) A B).indepNum =
      max (G.induce { u : V | u ∉ A }).indepNum (G.induce { u : V | u ∉ B }).indepNum := by
  let K : SimpleGraph V := removeBetween G A B
  let T : SimpleGraph V := completeBipartiteJoin K A B
  apply le_antisymm
  · obtain ⟨I, hI⟩ := T.exists_isNIndepSet_indepNum
    have hdisj_or : Disjoint I A ∨ Disjoint I B := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hIA, hIB⟩ := hboth
      rw [Finset.not_disjoint_iff] at hIA hIB
      obtain ⟨a, haI, haA⟩ := hIA
      obtain ⟨b, hbI, hbB⟩ := hIB
      have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
      have hadj : T.Adj a b :=
        (completeBipartiteJoin_adj_of_disjoint K hdisj a b).mpr (Or.inr (Or.inl ⟨haA, hbB⟩))
      exact hI.isIndepSet (mem_coe.mpr haI) (mem_coe.mpr hbI) hab hadj
    rcases hdisj_or with hIA | hIB
    · apply le_max_of_le_left
      let I' : Finset { u : V // u ∉ A } := Finset.univ.filter (fun u => u.1 ∈ I)
      have hI'_card : I'.card = I.card := by
        rw [card_univ_filter_subtype]
        have hfilt : I.filter (fun u : V => u ∉ A) = I := by
          rw [Finset.filter_eq_self]
          exact fun u hu => Finset.disjoint_left.mp hIA hu
        rw [hfilt]
      have hI'_indep : (G.induce { u : V | u ∉ A }).IsIndepSet (I' : Set { u : V // u ∉ A }) := by
        intro x hx y hy hxy hGxy
        have hxI : x.1 ∈ I := (mem_filter.mp (mem_coe.mp hx)).2
        have hyI : y.1 ∈ I := (mem_filter.mp (mem_coe.mp hy)).2
        have hKxy : K.Adj x.1 y.1 := by
          refine ⟨hGxy, ?_⟩
          rintro (⟨hxA, _⟩ | ⟨_, hyA⟩)
          · exact x.2 hxA
          · exact y.2 hyA
        have hTxy : T.Adj x.1 y.1 :=
          (completeBipartiteJoin_adj_of_disjoint K hdisj x.1 y.1).mpr (Or.inl hKxy)
        exact hI.isIndepSet (mem_coe.mpr hxI) (mem_coe.mpr hyI) (fun h => hxy (Subtype.ext h)) hTxy
      rw [← hI.card_eq, ← hI'_card]
      exact hI'_indep.card_le_indepNum
    · apply le_max_of_le_right
      let I' : Finset { u : V // u ∉ B } := Finset.univ.filter (fun u => u.1 ∈ I)
      have hI'_card : I'.card = I.card := by
        rw [card_univ_filter_subtype]
        have hfilt : I.filter (fun u : V => u ∉ B) = I := by
          rw [Finset.filter_eq_self]
          exact fun u hu => Finset.disjoint_left.mp hIB hu
        rw [hfilt]
      have hI'_indep : (G.induce { u : V | u ∉ B }).IsIndepSet (I' : Set { u : V // u ∉ B }) := by
        intro x hx y hy hxy hGxy
        have hxI : x.1 ∈ I := (mem_filter.mp (mem_coe.mp hx)).2
        have hyI : y.1 ∈ I := (mem_filter.mp (mem_coe.mp hy)).2
        have hKxy : K.Adj x.1 y.1 := by
          refine ⟨hGxy, ?_⟩
          rintro (⟨_, hyB⟩ | ⟨hxB, _⟩)
          · exact y.2 hyB
          · exact x.2 hxB
        have hTxy : T.Adj x.1 y.1 :=
          (completeBipartiteJoin_adj_of_disjoint K hdisj x.1 y.1).mpr (Or.inl hKxy)
        exact hI.isIndepSet (mem_coe.mpr hxI) (mem_coe.mpr hyI) (fun h => hxy (Subtype.ext h)) hTxy
      rw [← hI.card_eq, ← hI'_card]
      exact hI'_indep.card_le_indepNum
  · apply max_le
    · obtain ⟨I, hI⟩ := (G.induce { u : V | u ∉ A }).exists_isNIndepSet_indepNum
      let J : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have hJ : T.IsIndepSet (J : Set V) := by
        intro x hx y hy hxy hTxy
        rw [mem_coe, mem_map] at hx hy
        rcases hx with ⟨x0, hx0, rfl⟩
        rcases hy with ⟨y0, hy0, rfl⟩
        rcases (completeBipartiteJoin_adj_of_disjoint K hdisj x0.1 y0.1).mp hTxy with
            hKxy | ⟨hxA, _⟩ | ⟨_, hyA⟩
        · exact hI.isIndepSet (mem_coe.mpr hx0) (mem_coe.mpr hy0)
            (fun h => hxy (congrArg Subtype.val h)) hKxy.1
        · exact x0.2 hxA
        · exact y0.2 hyA
      have hcard : J.card = (G.induce { u : V | u ∉ A }).indepNum := by
        rw [card_map, hI.card_eq]
      rw [← hcard]
      exact hJ.card_le_indepNum
    · obtain ⟨I, hI⟩ := (G.induce { u : V | u ∉ B }).exists_isNIndepSet_indepNum
      let J : Finset V := I.map ⟨Subtype.val, Subtype.val_injective⟩
      have hJ : T.IsIndepSet (J : Set V) := by
        intro x hx y hy hxy hTxy
        rw [mem_coe, mem_map] at hx hy
        rcases hx with ⟨x0, hx0, rfl⟩
        rcases hy with ⟨y0, hy0, rfl⟩
        rcases (completeBipartiteJoin_adj_of_disjoint K hdisj x0.1 y0.1).mp hTxy with
            hKxy | ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact hI.isIndepSet (mem_coe.mpr hx0) (mem_coe.mpr hy0)
            (fun h => hxy (congrArg Subtype.val h)) hKxy.1
        · exact y0.2 hyB
        · exact x0.2 hxB
      have hcard : J.card = (G.induce { u : V | u ∉ B }).indepNum := by
        rw [card_map, hI.card_eq]
      rw [← hcard]
      exact hJ.card_le_indepNum

theorem imr_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (IM : InducedMatching G k)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G ≤
      max (G.induce { u : V | u ∉ IM.A }).indepNum
          (G.induce { u : V | u ∉ IM.B }).indepNum := by
  let K : SimpleGraph V := removeBetween G IM.A IM.B
  let _ : DecidableRel K.Adj := fun u v =>
    decidable_of_iff (G.Adj u v ∧ ¬ ((u ∈ IM.A ∧ v ∈ IM.B) ∨ (u ∈ IM.B ∧ v ∈ IM.A))) Iff.rfl
  have hK_indep : K.IsIndepSet ((IM.A ∪ IM.B : Finset V) : Set V) := by
    intro x hx y hy hxy hKxy
    rcases mem_union.mp (mem_coe.mp hx) with hxA | hxB <;>
      rcases mem_union.mp (mem_coe.mp hy) with hyA | hyB
    · exact IM.A_indep (mem_coe.mpr hxA) (mem_coe.mpr hyA) hxy hKxy.1
    · exact hKxy.2 (Or.inl ⟨hxA, hyB⟩)
    · exact hKxy.2 (Or.inr ⟨hxB, hyA⟩)
    · exact IM.B_indep (mem_coe.mpr hxB) (mem_coe.mpr hyB) hxy hKxy.1
  obtain ⟨M, hdecM, hdecKM, hM, hres⟩ :=
    matching_theorem_of_maxDegDeletion K IM.A IM.B IM.disjoint_AB hK_indep hDel
  have hM_satA : ∀ a ∈ IM.A, M.degree a = 1 :=
    hM.forall_degree_eq_one_left_of_card_le IM.disjoint_AB (by rw [IM.A_card, IM.B_card])
  have hM_satB : ∀ b ∈ IM.B, M.degree b = 1 :=
    hM.forall_degree_eq_one_right_of_card_le IM.disjoint_AB (by rw [IM.A_card, IM.B_card])

  have hdeg_eq : ∀ u : V, (K ⊔ M).degree u = G.degree u := by
    intro u
    rw [hM.toIsABMatching.degree_sup_eq_add hK_indep u]
    by_cases huA : u ∈ IM.A
    · rw [hM_satA u huA]
      rw [IM.A_eq] at huA
      rcases mem_image.mp huA with ⟨i, _, rfl⟩
      have hai_A : IM.a i ∈ IM.A := by rw [IM.A_eq]; exact mem_image_of_mem _ (mem_univ i)
      have hbi_B : IM.b i ∈ IM.B := by rw [IM.B_eq]; exact mem_image_of_mem _ (mem_univ i)
      have hbi_notK : IM.b i ∉ K.neighborFinset (IM.a i) := by
        rw [SimpleGraph.mem_neighborFinset]
        exact fun h => h.2 (Or.inl ⟨hai_A, hbi_B⟩)
      have hnb : G.neighborFinset (IM.a i) = insert (IM.b i) (K.neighborFinset (IM.a i)) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, mem_insert]
        constructor
        · intro haw
          by_cases hwB : w ∈ IM.B
          · rw [IM.B_eq] at hwB
            rcases mem_image.mp hwB with ⟨j, _, rfl⟩
            have hij : i = j := (IM.adj_iff i j).mp haw
            exact Or.inl (congrArg IM.b hij.symm)
          · refine Or.inr ⟨haw, ?_⟩
            rintro (⟨_, hwB'⟩ | ⟨hai_B, _⟩)
            · exact hwB hwB'
            · exact Finset.disjoint_left.mp IM.disjoint_AB hai_A hai_B
        · rintro (rfl | hKaw)
          · exact (IM.adj_iff i i).mpr rfl
          · exact hKaw.1
      simp only [SimpleGraph.degree, hnb, card_insert_of_notMem hbi_notK]
    · by_cases huB : u ∈ IM.B
      · rw [hM_satB u huB]
        rw [IM.B_eq] at huB
        rcases mem_image.mp huB with ⟨i, _, rfl⟩
        have hai_A : IM.a i ∈ IM.A := by rw [IM.A_eq]; exact mem_image_of_mem _ (mem_univ i)
        have hbi_B : IM.b i ∈ IM.B := by rw [IM.B_eq]; exact mem_image_of_mem _ (mem_univ i)
        have hai_notK : IM.a i ∉ K.neighborFinset (IM.b i) := by
          rw [SimpleGraph.mem_neighborFinset]
          exact fun h => h.2 (Or.inr ⟨hbi_B, hai_A⟩)
        have hnb : G.neighborFinset (IM.b i) = insert (IM.a i) (K.neighborFinset (IM.b i)) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, mem_insert]
          constructor
          · intro hbw
            by_cases hwA : w ∈ IM.A
            · rw [IM.A_eq] at hwA
              rcases mem_image.mp hwA with ⟨j, _, rfl⟩
              have hji : j = i := (IM.adj_iff j i).mp hbw.symm
              exact Or.inl (congrArg IM.a hji)
            · refine Or.inr ⟨hbw, ?_⟩
              rintro (⟨hbi_A, _⟩ | ⟨_, hwA'⟩)
              · exact Finset.disjoint_right.mp IM.disjoint_AB hbi_B hbi_A
              · exact hwA hwA'
          · rintro (rfl | hKbw)
            · exact ((IM.adj_iff i i).mpr rfl).symm
            · exact hKbw.1
        simp only [SimpleGraph.degree, hnb, card_insert_of_notMem hai_notK]
      · rw [hM.toIsABMatching.degree_eq_zero_of_not_mem huA huB, add_zero]
        have hnb : K.neighborFinset u = G.neighborFinset u := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset]
          constructor
          · exact fun h => h.1
          · intro huw
            refine ⟨huw, ?_⟩
            rintro (⟨h, _⟩ | ⟨h, _⟩)
            · exact huA h
            · exact huB h
        simp only [SimpleGraph.degree, hnb]
  have hres_eq : SimpleGraph.residue (K ⊔ M) = SimpleGraph.residue G :=
    residue_eq_of_degree_eq hdeg_eq
  rw [← hres_eq]
  exact hres.trans_eq (completeBipartiteJoin_removeBetween_indepNum_eq_max G IM.disjoint_AB)

theorem imr_premise_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hDel : MaxDegDeletionResiduePremise) :
    ∀ M : InducedMatching G ((G.diam + 2) / 3),
      SimpleGraph.residue G ≤
        max (G.induce { u : V | u ∉ M.A }).indepNum
            (G.induce { u : V | u ∉ M.B }).indepNum :=
  fun M => imr_of_maxDegDeletion G M hDel

theorem wowii61_of_maxDegDeletion_nontrivial
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize :=
  wowii61_of_imr_premise G hconn (imr_premise_of_maxDegDeletion G hDel)

theorem wowii61_of_maxDegDeletion
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hDel : MaxDegDeletionResiduePremise) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize := by
  have : Nonempty V := hconn.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hD0 : G.diam = 0 := SimpleGraph.diam_eq_zero.mpr (Or.inr hsub)
    exact wowii61_of_small_diam_conditional G hconn (Or.inl hD0)
      (residue_le_indepNum_of_maxDegDeletion G hDel)
  · exact wowii61_of_maxDegDeletion_nontrivial G hconn hDel

end IMRAndWOWII61

end WOWII61.MatchingResidue

namespace WOWII61

open SimpleGraph

theorem realBoundOfMaxDegreeDeletion (hDel : PackingBound.MaxDegDeletionResiduePremise)
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (G.largestInducedForestSize : ℝ) :=
  realCeilingBound _ _ _ (MatchingResidue.wowii61_of_maxDegDeletion_nontrivial G h hDel)

end WOWII61

namespace WOWII61.ResidueGraph

open SimpleGraph Finset

section SequencePredicates

def IsHHValid : List ℕ → Prop
  | [] => True
  | d :: rest =>
    d ≤ rest.length ∧
    (∀ x ∈ rest.take d, 1 ≤ x) ∧
    IsHHValid (SimpleGraph.havelHakimiStep (d :: rest))
termination_by s => s.length
decreasing_by
  simp [SimpleGraph.havelHakimiStep_length_cons]

@[simp]
theorem isHHValid_nil : IsHHValid [] ↔ True := by
  rw [IsHHValid]

theorem isHHValid_cons (d : ℕ) (rest : List ℕ) :
    IsHHValid (d :: rest) ↔
      d ≤ rest.length ∧
      (∀ x ∈ rest.take d, 1 ≤ x) ∧
      IsHHValid (SimpleGraph.havelHakimiStep (d :: rest)) := by
  rw [IsHHValid]

def ExchangeStep (s₁ s₂ : List ℕ) : Prop :=
  s₁.Pairwise (· ≥ ·) ∧ s₂.Pairwise (· ≥ ·) ∧
  ∃ (m : Multiset ℕ) (a b : ℕ),
    b ≤ a ∧ 1 ≤ b ∧
    (s₁ : Multiset ℕ) = a ::ₘ b ::ₘ m ∧
    (s₂ : Multiset ℕ) = (a + 1) ::ₘ (b - 1) ::ₘ m

def DominatedBy (s₁ s₂ : List ℕ) : Prop :=
  s₁.Pairwise (· ≥ ·) ∧ s₂.Pairwise (· ≥ ·) ∧
  s₁.length = s₂.length ∧ s₁.sum = s₂.sum ∧
  ∀ k : ℕ, (s₁.take k).sum ≤ (s₂.take k).sum

theorem dominatedBy_refl {s : List ℕ} (hs : s.Pairwise (· ≥ ·)) : DominatedBy s s :=
  ⟨hs, hs, rfl, rfl, fun _ => le_rfl⟩

theorem dominatedBy_trans {s₁ s₂ s₃ : List ℕ}
    (h12 : DominatedBy s₁ s₂) (h23 : DominatedBy s₂ s₃) : DominatedBy s₁ s₃ :=
  ⟨h12.1, h23.2.1, h12.2.2.1.trans h23.2.2.1, h12.2.2.2.1.trans h23.2.2.2.1,
    fun k => (h12.2.2.2.2 k).trans (h23.2.2.2.2 k)⟩

end SequencePredicates

section ListMultisetHelpers

theorem eq_of_pairwise_ge_of_coe_eq {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (heq : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ)) : l₁ = l₂ :=
  (Multiset.coe_eq_coe.mp heq).eq_of_pairwise' h₁ h₂

theorem sort_coe_eq_self {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  eq_of_pairwise_ge_of_coe_eq (Multiset.pairwise_sort _ _) hl (Multiset.sort_eq _ _)

theorem mergeSort_ge_pairwise (l : List ℕ) : (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) :=
  List.pairwise_mergeSort' (r := fun a b : ℕ => a ≥ b) l

theorem mergeSort_ge_coe (l : List ℕ) :
    ((l.mergeSort (· ≥ ·) : List ℕ) : Multiset ℕ) = (l : Multiset ℕ) :=
  Multiset.coe_eq_coe.mpr (List.mergeSort_perm l _)

theorem mergeSort_ge_eq_sort (l : List ℕ) :
    l.mergeSort (· ≥ ·) = (l : Multiset ℕ).sort (· ≥ ·) :=
  eq_of_pairwise_ge_of_coe_eq (mergeSort_ge_pairwise l) (Multiset.pairwise_sort _ _)
    (by rw [mergeSort_ge_coe, Multiset.sort_eq])

theorem havelHakimiStep_pairwise (s : List ℕ) :
    (SimpleGraph.havelHakimiStep s).Pairwise (· ≥ ·) := by
  cases s with
  | nil => simp [SimpleGraph.havelHakimiStep]
  | cons d rest =>
    simp only [SimpleGraph.havelHakimiStep]
    exact mergeSort_ge_pairwise _

theorem havelHakimiStep_coe (d : ℕ) (rest : List ℕ) :
    ((SimpleGraph.havelHakimiStep (d :: rest) : List ℕ) : Multiset ℕ) =
      (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) + (rest.drop d : Multiset ℕ) := by
  simp only [SimpleGraph.havelHakimiStep, List.splitAt_eq]
  rw [mergeSort_ge_coe, Multiset.coe_add]

theorem havelHakimiStep_eq_sort (d : ℕ) (rest : List ℕ) :
    SimpleGraph.havelHakimiStep (d :: rest) =
      ((((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) + (rest.drop d : Multiset ℕ)).sort
        (· ≥ ·) :=
  eq_of_pairwise_ge_of_coe_eq (havelHakimiStep_pairwise _) (Multiset.pairwise_sort _ _)
    (by rw [havelHakimiStep_coe, Multiset.sort_eq])

theorem residueAux_cons_of_pos {d : ℕ} (hd : 0 < d) (rest : List ℕ) :
    SimpleGraph.residueAux (d :: rest) =
      SimpleGraph.residueAux (SimpleGraph.havelHakimiStep (d :: rest)) := by
  cases d with
  | zero => omega
  | succ k => simp [SimpleGraph.residueAux]

theorem pairwise_ge_getElem_le {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl i j hi hj hlt

private lemma multiset_le_cons_iff_cases {α : Type*} [DecidableEq α] {t u : Multiset α} {x : α}
    (h : t ≤ x ::ₘ u) : t ≤ u ∨ ∃ t', t = x ::ₘ t' ∧ t' ≤ u := by
  by_cases hx : x ∈ t
  · right
    refine ⟨t.erase x, (Multiset.cons_erase hx).symm, ?_⟩
    rw [← Multiset.cons_le_cons_iff x, Multiset.cons_erase hx]
    exact h
  · left
    rw [Multiset.le_iff_count] at h ⊢
    intro z
    specialize h z
    by_cases hzx : z = x
    · subst hzx
      have hc : Multiset.count z t = 0 := Multiset.count_eq_zero.mpr hx
      omega
    · rwa [Multiset.count_cons_of_ne hzx] at h

theorem multiset_sum_le_take_sum {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {t : Multiset ℕ} (ht : t ≤ (l : Multiset ℕ)) (k : ℕ) (hk : t.card ≤ k) :
    t.sum ≤ (l.take k).sum := by
  induction l generalizing t k with
  | nil =>
    have ht0 : t = 0 := Multiset.le_zero.mp ht
    simp [ht0]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    cases k with
    | zero =>
      have ht0 : t = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      simp [ht0]
    | succ k' =>
      simp only [List.take_succ_cons, List.sum_cons]
      have ht' : t ≤ x ::ₘ (xs : Multiset ℕ) := by simpa using ht
      rcases multiset_le_cons_iff_cases ht' with hle_xs | ⟨t', rfl, hle_xs⟩
      · by_cases ht0 : t = 0
        · simp [ht0]
        · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero ht0
          have hy_xs : y ∈ xs := Multiset.mem_coe.mp (Multiset.mem_of_le hle_xs hy)
          have hyx : y ≤ x := hl.1 y hy_xs
          have ht_eq : y ::ₘ t.erase y = t := Multiset.cons_erase hy
          have herase_le : t.erase y ≤ (xs : Multiset ℕ) :=
            (Multiset.erase_le y t).trans hle_xs
          have herase_card : (t.erase y).card ≤ k' := by
            have hcard : (y ::ₘ t.erase y).card = t.card := congrArg Multiset.card ht_eq
            rw [Multiset.card_cons] at hcard
            omega
          have hih := ih hl.2 herase_le k' herase_card
          rw [← ht_eq, Multiset.sum_cons]
          omega
      · have hcard : t'.card ≤ k' := by
          rw [Multiset.card_cons] at hk
          omega
        have hih := ih hl.2 hle_xs k' hcard
        rw [Multiset.sum_cons]
        omega

theorem exchangeStep_imp_dominatedBy {s₁ s₂ : List ℕ} (h : ExchangeStep s₁ s₂) :
    DominatedBy s₁ s₂ := by
  rcases h with ⟨hsort₁, hsort₂, m, a, b, hba, hb1, hm₁, hm₂⟩
  refine ⟨hsort₁, hsort₂, ?_, ?_, ?_⟩
  · have hc1 : s₁.length = (a ::ₘ b ::ₘ m).card := by
      rw [← Multiset.coe_card, hm₁]
    have hc2 : s₂.length = ((a + 1) ::ₘ (b - 1) ::ₘ m).card := by
      rw [← Multiset.coe_card, hm₂]
    simp only [Multiset.card_cons] at hc1 hc2
    omega
  · have hs1 : s₁.sum = (a ::ₘ b ::ₘ m).sum := by
      rw [← Multiset.sum_coe, hm₁]
    have hs2 : s₂.sum = ((a + 1) ::ₘ (b - 1) ::ₘ m).sum := by
      rw [← Multiset.sum_coe, hm₂]
    simp only [Multiset.sum_cons] at hs1 hs2
    omega
  · intro k
    set t₁ : Multiset ℕ := (s₁.take k : Multiset ℕ)
    have ht₁_le : t₁ ≤ a ::ₘ b ::ₘ m := by
      rw [← hm₁]
      exact Multiset.coe_le.mpr (List.take_sublist k s₁).subperm
    have ht₁_card : t₁.card ≤ k := by
      simp [t₁, List.length_take]
    have hsum_t₁ : (s₁.take k).sum = t₁.sum := by simp [t₁]
    rw [hsum_t₁]
    rcases multiset_le_cons_iff_cases ht₁_le with hbm | ⟨t', ht'eq, hbm⟩
    · rcases multiset_le_cons_iff_cases hbm with hm | ⟨t'', ht''eq, hm⟩
      · have hle2 : t₁ ≤ (s₂ : Multiset ℕ) := by
          rw [hm₂]
          exact hm.trans (le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _))
        exact multiset_sum_le_take_sum hsort₂ hle2 k ht₁_card
      · set t₂ : Multiset ℕ := (a + 1) ::ₘ t''
        have hle2 : t₂ ≤ (s₂ : Multiset ℕ) := by
          rw [hm₂]
          exact Multiset.cons_le_cons (a + 1) (hm.trans (Multiset.le_cons_self _ _))
        have hcard2 : t₂.card ≤ k := by
          rw [ht''eq, Multiset.card_cons] at ht₁_card
          simpa [t₂, Multiset.card_cons] using ht₁_card
        have hle_sum : t₁.sum ≤ t₂.sum := by
          rw [ht''eq]
          simp only [t₂, Multiset.sum_cons]
          omega
        exact hle_sum.trans (multiset_sum_le_take_sum hsort₂ hle2 k hcard2)
    · rcases multiset_le_cons_iff_cases hbm with hm | ⟨t'', ht''eq, hm⟩
      · set t₂ : Multiset ℕ := (a + 1) ::ₘ t'
        have hle2 : t₂ ≤ (s₂ : Multiset ℕ) := by
          rw [hm₂]
          exact Multiset.cons_le_cons (a + 1) (hm.trans (Multiset.le_cons_self _ _))
        have hcard2 : t₂.card ≤ k := by
          rw [ht'eq, Multiset.card_cons] at ht₁_card
          simpa [t₂, Multiset.card_cons] using ht₁_card
        have hle_sum : t₁.sum ≤ t₂.sum := by
          rw [ht'eq]
          simp only [t₂, Multiset.sum_cons]
          omega
        exact hle_sum.trans (multiset_sum_le_take_sum hsort₂ hle2 k hcard2)
      · set t₂ : Multiset ℕ := (a + 1) ::ₘ (b - 1) ::ₘ t''
        have hle2 : t₂ ≤ (s₂ : Multiset ℕ) := by
          rw [hm₂]
          exact Multiset.cons_le_cons (a + 1) (Multiset.cons_le_cons (b - 1) hm)
        have hcard2 : t₂.card ≤ k := by
          rw [ht'eq, ht''eq, Multiset.card_cons, Multiset.card_cons] at ht₁_card
          simpa [t₂, Multiset.card_cons] using ht₁_card
        have hle_sum : t₁.sum ≤ t₂.sum := by
          rw [ht'eq, ht''eq]
          simp only [t₂, Multiset.sum_cons]
          omega
        exact hle_sum.trans (multiset_sum_le_take_sum hsort₂ hle2 k hcard2)

theorem dominatedBy_of_exchangeStep_chain {s₁ s₂ : List ℕ}
    (hs₁ : s₁.Pairwise (· ≥ ·))
    (hchain : Relation.ReflTransGen ExchangeStep s₁ s₂) :
    DominatedBy s₁ s₂ := by
  induction hchain with
  | refl => exact dominatedBy_refl hs₁
  | tail _ hstep ih => exact dominatedBy_trans ih (exchangeStep_imp_dominatedBy hstep)

private lemma finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]
  rfl

theorem exists_finset_of_multiset_add {α : Type*} [DecidableEq α] (r : List α)
    (M_A M_B : Multiset α) (h : (r : Multiset α) = M_A + M_B) :
    ∃ S : Finset (Fin r.length),
      S.val.map (fun i => r[i]) = M_A ∧
      (Finset.univ \ S).val.map (fun i => r[i]) = M_B := by
  induction r generalizing M_A M_B with
  | nil =>
    have hc : M_A.card + M_B.card = 0 := by
      have h1 := congrArg Multiset.card h
      simpa using h1.symm
    have hA0 : M_A = 0 := Multiset.card_eq_zero.mp (by omega)
    have hB0 : M_B = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨∅, ?_, ?_⟩
    · simp [hA0]
    · simp [hB0]
  | cons x xs ih =>
    have hx_mem : x ∈ M_A + M_B := by
      rw [← h]
      simp
    rcases Multiset.mem_add.mp hx_mem with hxA | hxB
    · have hA_eq : M_A = x ::ₘ M_A.erase x := (Multiset.cons_erase hxA).symm
      have hxs : (xs : Multiset α) = M_A.erase x + M_B := by
        have h' : x ::ₘ (xs : Multiset α) = x ::ₘ (M_A.erase x + M_B) := by
          rw [← Multiset.cons_add, ← hA_eq]
          simpa using h
        exact (Multiset.cons_inj_right x).mp h'
      obtain ⟨S', hS'A, hS'B⟩ := ih (M_A.erase x) M_B hxs
      let S : Finset (Fin (xs.length + 1)) := insert 0 (S'.map (Fin.succEmb xs.length))
      have h0_not : (0 : Fin (xs.length + 1)) ∉ S'.map (Fin.succEmb xs.length) := by
        simp [Fin.succEmb]
      have hcompl : Finset.univ \ S = (Finset.univ \ S').map (Fin.succEmb xs.length) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [S]
        · intro j
          simp [S, Fin.succEmb]
      refine ⟨S, ?_, ?_⟩
      · have hval : S.val = (0 : Fin (xs.length + 1)) ::ₘ (S'.map (Fin.succEmb xs.length)).val :=
          Finset.insert_val_of_notMem h0_not
        rw [hval, Multiset.map_cons, Finset.map_val, Multiset.map_map, hA_eq, ← hS'A]
        congr 1
      · rw [hcompl, Finset.map_val, Multiset.map_map, ← hS'B]
        exact Multiset.map_congr rfl (fun _ _ => rfl)
    · have hB_eq : M_B = x ::ₘ M_B.erase x := (Multiset.cons_erase hxB).symm
      have hxs : (xs : Multiset α) = M_A + M_B.erase x := by
        have h' : x ::ₘ (xs : Multiset α) = x ::ₘ (M_A + M_B.erase x) := by
          rw [← Multiset.add_cons, ← hB_eq]
          simpa using h
        exact (Multiset.cons_inj_right x).mp h'
      obtain ⟨S', hS'A, hS'B⟩ := ih M_A (M_B.erase x) hxs
      let S : Finset (Fin (xs.length + 1)) := S'.map (Fin.succEmb xs.length)
      have h0_not : (0 : Fin (xs.length + 1)) ∉ (Finset.univ \ S').map (Fin.succEmb xs.length) := by
        simp [Fin.succEmb]
      have hcompl : Finset.univ \ S = insert 0 ((Finset.univ \ S').map (Fin.succEmb xs.length)) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [S, Fin.succEmb]
        · intro j
          simp [S, Fin.succEmb]
      refine ⟨S, ?_, ?_⟩
      · rw [Finset.map_val, Multiset.map_map, ← hS'A]
        exact Multiset.map_congr rfl (fun _ _ => rfl)
      · have hval : (Finset.univ \ S).val =
            (0 : Fin (xs.length + 1)) ::ₘ ((Finset.univ \ S').map (Fin.succEmb xs.length)).val := by
          rw [hcompl]
          exact Finset.insert_val_of_notMem h0_not
        rw [hval, Multiset.map_cons, Finset.map_val, Multiset.map_map, hB_eq, ← hS'B]
        congr 1

theorem finRange_coe_eq_univ_val (m : ℕ) :
    ((List.finRange m : List (Fin m)) : Multiset (Fin m)) = (Finset.univ : Finset (Fin m)).val := by
  have hnodup : ((List.finRange m : List (Fin m)) : Multiset (Fin m)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_finRange m)
  exact (Multiset.Nodup.ext hnodup Finset.univ.nodup).mpr (fun i => by simp)

def decrementedMultiset (r : List ℕ) (S : Finset (Fin r.length)) : Multiset ℕ :=
  (Finset.univ : Finset (Fin r.length)).val.map (fun i => if i ∈ S then r[i] - 1 else r[i])

def decrementedSort (r : List ℕ) (S : Finset (Fin r.length)) : List ℕ :=
  (decrementedMultiset r S).sort (· ≥ ·)

theorem decrementedSort_eq_mergeSort_finRange (r : List ℕ) (S : Finset (Fin r.length)) :
    decrementedSort r S =
      ((List.finRange r.length).map (fun i => if i ∈ S then r[i] - 1 else r[i])).mergeSort
        (· ≥ ·) := by
  rw [mergeSort_ge_eq_sort]
  unfold decrementedSort decrementedMultiset
  rw [← finRange_coe_eq_univ_val, Multiset.map_coe]

theorem decrementedMultiset_eq_add (r : List ℕ) (S : Finset (Fin r.length)) :
    decrementedMultiset r S =
      (S.val.map (fun i => r[i])).map (· - 1) + (Finset.univ \ S).val.map (fun i => r[i]) := by
  unfold decrementedMultiset
  have huniv : (Finset.univ : Finset (Fin r.length)).val = S.val + (Finset.univ \ S).val := by
    have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    calc
      (Finset.univ : Finset (Fin r.length)).val = (S ∪ (Finset.univ \ S)).val :=
        congrArg Finset.val hunion.symm
      _ = S.val + (Finset.univ \ S).val := finset_union_val_of_disjoint hdisj
  rw [huniv, Multiset.map_add, Multiset.map_map]
  congr 1
  · apply Multiset.map_congr rfl
    intro i hi
    simp [Finset.mem_def.mpr hi]
  · apply Multiset.map_congr rfl
    intro i hi
    have hnot : i ∉ S := (Finset.mem_sdiff.mp (Finset.mem_def.mpr hi)).2
    simp [hnot]

def topFinset (m d : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => i.1 < d)

theorem card_topFinset {m d : ℕ} (hd : d ≤ m) : (topFinset m d).card = d := by
  have heq : topFinset m d =
      (Finset.univ : Finset (Fin d)).map ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hd⟩, by
        intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [topFinset, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [heq, card_map, card_fin]

private lemma list_take_coe_eq_topFinset_map (r : List ℕ) (d : ℕ) :
    (r.take d : Multiset ℕ) = (topFinset r.length d).val.map (fun i => r[i]) := by
  induction r generalizing d with
  | nil => simp [topFinset]
  | cons x xs ih =>
    cases d with
    | zero =>
      simp [topFinset]
    | succ d' =>
      have htop : topFinset (xs.length + 1) (d' + 1) =
          insert 0 ((topFinset xs.length d').map (Fin.succEmb xs.length)) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [topFinset]
        · intro j
          simp [topFinset, Fin.succEmb]
      have h0_not : (0 : Fin (xs.length + 1)) ∉ (topFinset xs.length d').map (Fin.succEmb xs.length) := by
        simp [Fin.succEmb]
      have hval : (topFinset (xs.length + 1) (d' + 1)).val =
          (0 : Fin (xs.length + 1)) ::ₘ ((topFinset xs.length d').map (Fin.succEmb xs.length)).val := by
        rw [htop]
        exact Finset.insert_val_of_notMem h0_not
      simp only [List.take_succ_cons, List.length_cons]
      rw [hval, Multiset.map_cons, Finset.map_val, Multiset.map_map]
      have hcomp : ((fun i : Fin (xs.length + 1) => (x :: xs)[i]) ∘ ⇑(Fin.succEmb xs.length)) =
          (fun j : Fin xs.length => xs[j]) := by
        funext j
        rfl
      rw [hcomp, ← ih d']
      rfl

private lemma list_drop_coe_eq_compl_topFinset_map (r : List ℕ) (d : ℕ) :
    (r.drop d : Multiset ℕ) = (Finset.univ \ topFinset r.length d).val.map (fun i => r[i]) := by
  have h1 : (r : Multiset ℕ) = (r.take d : Multiset ℕ) + (r.drop d : Multiset ℕ) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have h2 : (r : Multiset ℕ) = (Finset.univ : Finset (Fin r.length)).val.map (fun i => r[i]) := by
    rw [← finRange_coe_eq_univ_val, Multiset.map_coe]
    congr 1
    exact (List.map_getElem_finRange r).symm
  have h3 : (Finset.univ : Finset (Fin r.length)).val =
      (topFinset r.length d).val + (Finset.univ \ topFinset r.length d).val := by
    have hdisj : Disjoint (topFinset r.length d) (Finset.univ \ topFinset r.length d) :=
      disjoint_sdiff_self_right
    have hunion : topFinset r.length d ∪ (Finset.univ \ topFinset r.length d) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    calc
      (Finset.univ : Finset (Fin r.length)).val
          = (topFinset r.length d ∪ (Finset.univ \ topFinset r.length d)).val :=
            congrArg Finset.val hunion.symm
      _ = (topFinset r.length d).val + (Finset.univ \ topFinset r.length d).val :=
            finset_union_val_of_disjoint hdisj
  rw [h3, Multiset.map_add, ← list_take_coe_eq_topFinset_map] at h2
  have hsum : (r.take d : Multiset ℕ) + (r.drop d : Multiset ℕ) =
      (r.take d : Multiset ℕ) + (Finset.univ \ topFinset r.length d).val.map (fun i => r[i]) :=
    h1.symm.trans h2
  exact add_left_cancel hsum

theorem havelHakimiStep_eq_decrementedSort_topFinset (d : ℕ) (r : List ℕ) :
    SimpleGraph.havelHakimiStep (d :: r) = decrementedSort r (topFinset r.length d) := by
  rw [havelHakimiStep_eq_sort]
  unfold decrementedSort
  rw [decrementedMultiset_eq_add, ← list_take_coe_eq_topFinset_map,
    ← list_drop_coe_eq_compl_topFinset_map]
  rfl

private lemma decrementedSort_swap_step (r : List ℕ) (U : Finset (Fin r.length))
    {i j : Fin r.length} (hi : i ∈ U) (hj : j ∉ U)
    (hle : r[j] ≤ r[i]) (hj1 : 1 ≤ r[j]) :
    let U' := insert j (U.erase i)
    decrementedSort r U = decrementedSort r U' ∨
      ExchangeStep (decrementedSort r U) (decrementedSort r U') := by
  intro U'
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  let R : Finset (Fin r.length) := (Finset.univ.erase i).erase j
  have hi_not_R : i ∉ R := by simp [R]
  have hj_not_R : j ∉ R := by simp [R]
  have hj_mem_erase_i : j ∈ (Finset.univ : Finset (Fin r.length)).erase i :=
    mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have huniv_val : (Finset.univ : Finset (Fin r.length)).val = i ::ₘ j ::ₘ R.val := by
    have h1 : (Finset.univ : Finset (Fin r.length)) = insert i (insert j R) := by
      ext k
      simp only [R, mem_univ, mem_insert, mem_erase, and_true, true_iff]
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr (Or.inl hkj)
        · exact Or.inr (Or.inr ⟨hkj, hki⟩)
    have h2 : i ∉ insert j R := by simp [R, hij]
    rw [h1, Finset.insert_val_of_notMem h2, Finset.insert_val_of_notMem hj_not_R]
  have hagree : ∀ k ∈ R.val,
      (if k ∈ U then r[k] - 1 else r[k]) = (if k ∈ U' then r[k] - 1 else r[k]) := by
    intro k hk
    have hk' := Finset.mem_def.mpr hk
    have hkj : k ≠ j := (mem_erase.mp hk').1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk').2).1
    have hiff : k ∈ U' ↔ k ∈ U := by
      simp [U', hkj, hki]
    simp [hiff]
  let m : Multiset ℕ := R.val.map (fun k => if k ∈ U then r[k] - 1 else r[k])
  have hU_mul : decrementedMultiset r U = (r[i] - 1) ::ₘ r[j] ::ₘ m := by
    unfold decrementedMultiset
    rw [huniv_val, Multiset.map_cons, Multiset.map_cons]
    simp [hi, hj, m]
  have hi_not_U' : i ∉ U' := by simp [U', hij]
  have hj_mem_U' : j ∈ U' := by simp [U']
  have hU'_mul : decrementedMultiset r U' = r[i] ::ₘ (r[j] - 1) ::ₘ m := by
    unfold decrementedMultiset
    rw [huniv_val, Multiset.map_cons, Multiset.map_cons]
    simp only [hi_not_U', hj_mem_U', ↓reduceIte]
    congr 2
    exact (Multiset.map_congr rfl hagree).symm
  rcases eq_or_lt_of_le hle with heq | hlt
  · left
    unfold decrementedSort
    rw [hU_mul, hU'_mul, heq, Multiset.cons_swap]
  · right
    refine ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _,
      m, r[i] - 1, r[j], by omega, hj1, ?_, ?_⟩
    · unfold decrementedSort
      rw [Multiset.sort_eq, hU_mul]
    · unfold decrementedSort
      rw [Multiset.sort_eq, hU'_mul]
      have hri : r[i] - 1 + 1 = r[i] := by omega
      rw [hri]

theorem exchangeStep_chain_of_subset_decrement {d : ℕ} {r : List ℕ}
    (hr : r.Pairwise (· ≥ ·)) (S : Finset (Fin r.length))
    (hcard : S.card = d) (hpos : ∀ j ∈ S, 1 ≤ r[j]) :
    Relation.ReflTransGen ExchangeStep
      (SimpleGraph.havelHakimiStep (d :: r)) (decrementedSort r S) := by
  have hd_le : d ≤ r.length := by
    rw [← hcard]
    exact (Finset.card_le_univ S).trans (by simp)
  rw [havelHakimiStep_eq_decrementedSort_topFinset]
  have aux : ∀ (k : ℕ) (U : Finset (Fin r.length)),
      U.card = d →
      (U \ S).card = k →
      (∀ i ∈ U \ S, i.1 < d) →
      (∀ j ∈ S \ U, d ≤ j.1) →
      Relation.ReflTransGen ExchangeStep (decrementedSort r U) (decrementedSort r S) := by
    intro k
    induction k with
    | zero =>
      intro U hUcard hdiff0 _ _
      have hU_sub : U ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hdiff0)
      have hUS : U = S := Finset.eq_of_subset_of_card_le hU_sub (by omega)
      subst hUS
      exact Relation.ReflTransGen.refl
    | succ k' ih =>
      intro U hUcard hdiff hlt hge
      have hUS_ne : (U \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hUS_ne
      have hSU_card : (S \ U).card = k' + 1 := by
        have h1 := Finset.card_sdiff_add_card_inter U S
        have h2 := Finset.card_sdiff_add_card_inter S U
        rw [Finset.inter_comm] at h2
        omega
      have hSU_ne : (S \ U).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hSU_ne
      have hiU : i ∈ U := (mem_sdiff.mp hi).1
      have hi_not_S : i ∉ S := (mem_sdiff.mp hi).2
      have hjS : j ∈ S := (mem_sdiff.mp hj).1
      have hj_not_U : j ∉ U := (mem_sdiff.mp hj).2
      have hij_lt : i.1 < d := hlt i hi
      have hdj_le : d ≤ j.1 := hge j hj
      have hle : r[j] ≤ r[i] := pairwise_ge_getElem_le hr i.2 j.2 (by omega)
      have hj1 : 1 ≤ r[j] := hpos j hjS
      let U' : Finset (Fin r.length) := insert j (U.erase i)
      have hj_not_erase : j ∉ U.erase i := fun h => hj_not_U (mem_of_mem_erase h)
      have hU'card : U'.card = d := by
        rw [card_insert_of_notMem hj_not_erase, card_erase_add_one hiU, hUcard]
      have hU'diff : U' \ S = (U \ S).erase i := by
        ext x
        simp only [U', mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxi, hxU⟩, hxS⟩
          · exact absurd hjS hxS
          · exact ⟨hxi, hxU, hxS⟩
        · rintro ⟨hxi, hxU, hxS⟩
          exact ⟨Or.inr ⟨hxi, hxU⟩, hxS⟩
      have hSU'diff : S \ U' = (S \ U).erase j := by
        ext x
        simp only [U', mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨hxS, hxj, hnot⟩
          refine ⟨hxj, hxS, ?_⟩
          intro hxU
          have hxi : x ≠ i := fun h => hi_not_S (h ▸ hxS)
          exact hnot hxi hxU
        · rintro ⟨hxj, hxS, hxU⟩
          exact ⟨hxS, hxj, fun _ h => hxU h⟩
      have hU'diff_card : (U' \ S).card = k' := by
        rw [hU'diff, card_erase_of_mem hi, hdiff]
        omega
      have hlt' : ∀ x ∈ U' \ S, x.1 < d := by
        intro x hx
        rw [hU'diff] at hx
        exact hlt x (mem_of_mem_erase hx)
      have hge' : ∀ x ∈ S \ U', d ≤ x.1 := by
        intro x hx
        rw [hSU'diff] at hx
        exact hge x (mem_of_mem_erase hx)
      have htail := ih U' hU'card hU'diff_card hlt' hge'
      rcases decrementedSort_swap_step r U hiU hj_not_U hle hj1 with heq | hstep
      · rwa [heq]
      · exact Relation.ReflTransGen.head hstep htail
  refine aux (topFinset r.length d \ S).card (topFinset r.length d)
    (card_topFinset hd_le) rfl ?_ ?_
  · intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2
  · intro j hj
    have hnot : j ∉ topFinset r.length d := (mem_sdiff.mp hj).2
    simp only [topFinset, mem_filter, mem_univ, true_and, not_lt] at hnot
    exact hnot

theorem dominatedBy_of_subset_decrement {d : ℕ} {r : List ℕ}
    (hr : r.Pairwise (· ≥ ·)) (S : Finset (Fin r.length))
    (hcard : S.card = d) (hpos : ∀ j ∈ S, 1 ≤ r[j]) :
    DominatedBy (SimpleGraph.havelHakimiStep (d :: r)) (decrementedSort r S) :=
  dominatedBy_of_exchangeStep_chain (havelHakimiStep_pairwise _)
    (exchangeStep_chain_of_subset_decrement hr S hcard hpos)

end ListMultisetHelpers

section GraphDegreeLists

def degMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map (fun v => G.degree v)

def degList {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (degMultiset G).sort (· ≥ ·)

def restMultiset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Multiset ℕ :=
  (Finset.univ.erase v).val.map (fun u => G.degree u)

def restList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : List ℕ :=
  (restMultiset G v).sort (· ≥ ·)

def IsGraphic (s : List ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), degList G = s

theorem degList_pairwise {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degList G).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem restList_pairwise {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (restList G v).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem degList_coe {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((degList G : List ℕ) : Multiset ℕ) = degMultiset G :=
  Multiset.sort_eq _ _

theorem restList_coe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((restList G v : List ℕ) : Multiset ℕ) = restMultiset G v :=
  Multiset.sort_eq _ _

theorem degList_length {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degList G).length = Fintype.card V := by
  simp [degList, degMultiset, Multiset.length_sort]

theorem isGraphic_pairwise {s : List ℕ} (hs : IsGraphic s) : s.Pairwise (· ≥ ·) := by
  rcases hs with ⟨n, G, _, rfl⟩
  exact degList_pairwise G

theorem residue_eq_residueAux_degList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.residue G = SimpleGraph.residueAux (degList G) :=
  rfl

theorem degMultiset_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : degMultiset G = degMultiset H := by
  unfold degMultiset
  have hdeg : ∀ v : V, H.degree (e v) = G.degree v := by
    intro v
    have hnb : H.neighborFinset (e v) = (G.neighborFinset v).map e.toEquiv.toEmbedding := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have : H.Adj (e v) (e (e.symm w)) := by simpa using hw
        exact e.map_rel_iff.mp this
      · rintro ⟨u, hu, rfl⟩
        exact e.map_rel_iff.mpr hu
    simp only [SimpleGraph.degree, hnb, card_map]
  have huniv : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext w
    simp only [mem_map, mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  have hval : (Finset.univ : Finset W).val = (Finset.univ : Finset V).val.map e.toEquiv := by
    rw [← huniv, Finset.map_val]
    rfl
  rw [hval, Multiset.map_map]
  congr 1
  funext v
  exact (hdeg v).symm

theorem degList_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : degList G = degList H := by
  unfold degList
  rw [degMultiset_eq_of_iso e]

theorem isGraphic_of_degList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGraphic (degList G) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G_fin : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let inst : DecidableRel G_fin.Adj := fun a b =>
    decidable_of_iff (G.Adj (e.symm a) (e.symm b)) Iff.rfl
  let iso : G ≃g G_fin :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  exact ⟨Fintype.card V, G_fin, inst, (degList_eq_of_iso iso).symm⟩

theorem degList_eq_cons_of_max {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V)
    (hmax : ∀ u, Q.degree u ≤ Q.degree v) :
    degList Q = Q.degree v :: restList Q v := by
  unfold degList restList degMultiset restMultiset
  have hv_mem : v ∈ (Finset.univ : Finset V) := mem_univ v
  have huniv : (Finset.univ : Finset V).val = v ::ₘ (Finset.univ.erase v).val := by
    calc
      (Finset.univ : Finset V).val = (insert v (Finset.univ.erase v)).val :=
        congrArg Finset.val (insert_erase hv_mem).symm
      _ = v ::ₘ (Finset.univ.erase v).val := Finset.insert_val_of_notMem (notMem_erase v _)
  rw [huniv, Multiset.map_cons]
  apply Multiset.sort_cons (r := (· ≥ ·))
  intro d hd
  rcases Multiset.mem_map.mp hd with ⟨u, _, rfl⟩
  exact hmax u

theorem residue_eq_residueAux_hhStep_of_max {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V)
    (hmax : ∀ u, Q.degree u ≤ Q.degree v) (hpos : 0 < Q.degree v) :
    SimpleGraph.residue Q =
      SimpleGraph.residueAux (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v)) := by
  rw [residue_eq_residueAux_degList, degList_eq_cons_of_max Q v hmax,
    residueAux_cons_of_pos hpos]

theorem induce_ne_degree {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) (u : { z : V // z ≠ v }) :
    (Q.induce { z : V | z ≠ v }).degree u =
      if Q.Adj v u.1 then Q.degree u.1 - 1 else Q.degree u.1 := by
  have hmap : ((Q.induce { z : V | z ≠ v }).neighborFinset u).map
      ⟨Subtype.val, Subtype.val_injective⟩ = (Q.neighborFinset u.1).erase v := by
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
      mem_erase, SimpleGraph.induce_adj]
    constructor
    · rintro ⟨⟨z, hz⟩, hadj, rfl⟩
      exact ⟨hz, hadj⟩
    · rintro ⟨hwv, hadj⟩
      exact ⟨⟨w, hwv⟩, hadj, rfl⟩
  have hcard : (Q.induce { z : V | z ≠ v }).degree u = ((Q.neighborFinset u.1).erase v).card := by
    rw [SimpleGraph.degree, ← card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
  rw [hcard]
  by_cases hadj : Q.Adj v u.1
  · have hv_mem : v ∈ Q.neighborFinset u.1 := (Q.mem_neighborFinset u.1 v).mpr hadj.symm
    rw [if_pos hadj, card_erase_of_mem hv_mem, SimpleGraph.degree]
  · have hv_not : v ∉ Q.neighborFinset u.1 := by
      rw [Q.mem_neighborFinset]
      exact fun h => hadj h.symm
    rw [if_neg hadj, erase_eq_of_notMem hv_not, SimpleGraph.degree]

theorem induce_ne_degMultiset_partition {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    ∃ M_A M_B : Multiset ℕ,
      restMultiset Q v = M_A + M_B ∧
      degMultiset (Q.induce { u : V | u ≠ v }) = M_A.map (· - 1) + M_B ∧
      M_A.card = Q.degree v ∧
      ∀ x ∈ M_A, 1 ≤ x := by
  let Nv : Finset V := Q.neighborFinset v
  let Bv : Finset V := (Finset.univ.erase v) \ Nv
  have hNv_sub : Nv ⊆ Finset.univ.erase v := by
    intro u hu
    exact mem_erase.mpr ⟨((Q.mem_neighborFinset v u).mp hu).ne.symm, mem_univ u⟩
  have hdisj : Disjoint Nv Bv := disjoint_sdiff_self_right
  have hunion : Nv ∪ Bv = Finset.univ.erase v := union_sdiff_of_subset hNv_sub
  have herase_val : (Finset.univ.erase v).val = Nv.val + Bv.val := by
    rw [← hunion, finset_union_val_of_disjoint hdisj]
  let M_A : Multiset ℕ := Nv.val.map (fun u => Q.degree u)
  let M_B : Multiset ℕ := Bv.val.map (fun u => Q.degree u)
  refine ⟨M_A, M_B, ?_, ?_, ?_, ?_⟩
  · unfold restMultiset
    rw [herase_val, Multiset.map_add]
  ·
    let emb : { u : V // u ≠ v } ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have huniv_map : (Finset.univ : Finset { u : V // u ≠ v }).map emb = Finset.univ.erase v := by
      ext u
      simp only [mem_map, mem_univ, true_and, mem_erase, and_true, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩; exact hz
      · intro huv; exact ⟨⟨u, huv⟩, rfl⟩
    have hval_sub : (Finset.univ.erase v).val =
        (Finset.univ : Finset { u : V // u ≠ v }).val.map Subtype.val := by
      rw [← huniv_map, Finset.map_val]
      rfl
    have hdeg_ind : degMultiset (Q.induce { u : V | u ≠ v }) =
        (Finset.univ.erase v).val.map (fun u => if Q.Adj v u then Q.degree u - 1 else Q.degree u) := by
      unfold degMultiset
      rw [hval_sub, Multiset.map_map]
      congr 1
      funext u
      exact induce_ne_degree Q v u
    rw [hdeg_ind, herase_val, Multiset.map_add]
    congr 1
    · rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro u hu
      have hadj : Q.Adj v u := (Q.mem_neighborFinset v u).mp (Finset.mem_def.mpr hu)
      simp [hadj]
    · apply Multiset.map_congr rfl
      intro u hu
      have hnot : u ∉ Nv := (mem_sdiff.mp (Finset.mem_def.mpr hu)).2
      have hnot_adj : ¬ Q.Adj v u := fun h => hnot ((Q.mem_neighborFinset v u).mpr h)
      simp [hnot_adj]
  · change (Nv.val.map (fun u => Q.degree u)).card = Q.degree v
    rw [Multiset.card_map]
    exact Q.card_neighborFinset_eq_degree v
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hadj : Q.Adj u v := ((Q.mem_neighborFinset v u).mp (Finset.mem_def.mpr hu)).symm
    exact Finset.card_pos.mpr ⟨v, (Q.mem_neighborFinset u v).mpr hadj⟩

theorem induce_ne_degList_as_indexed_decrement {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    ∃ S : Finset (Fin (restList Q v).length),
      S.card = Q.degree v ∧
      (∀ i ∈ S, 1 ≤ (restList Q v)[i]) ∧
      degList (Q.induce { u : V | u ≠ v }) = decrementedSort (restList Q v) S := by
  obtain ⟨M_A, M_B, hrest, hdel, hcard, hpos⟩ := induce_ne_degMultiset_partition Q v
  have hcoe : ((restList Q v : List ℕ) : Multiset ℕ) = M_A + M_B := by
    rw [restList_coe, hrest]
  obtain ⟨S, hSA, hSB⟩ := exists_finset_of_multiset_add (restList Q v) M_A M_B hcoe
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc : S.card = M_A.card := by
      rw [← hSA, Multiset.card_map]
      rfl
    omega
  · intro i hi
    apply hpos
    rw [← hSA]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_def.mp hi, rfl⟩
  · unfold degList decrementedSort
    rw [hdel, decrementedMultiset_eq_add, hSA, hSB]

theorem exchangeStep_chain_of_maxDegDeletion {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    Relation.ReflTransGen ExchangeStep
      (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v))
      (degList (Q.induce { u : V | u ≠ v })) := by
  obtain ⟨S, hcard, hpos, hdeg⟩ := induce_ne_degList_as_indexed_decrement Q v
  rw [hdeg]
  exact exchangeStep_chain_of_subset_decrement (restList_pairwise Q v) S hcard hpos

theorem dominatedBy_of_maxDegDeletion {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    DominatedBy
      (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v))
      (degList (Q.induce { u : V | u ≠ v })) :=
  dominatedBy_of_exchangeStep_chain (havelHakimiStep_pairwise _)
    (exchangeStep_chain_of_maxDegDeletion Q v)

end GraphDegreeLists

section HavelHakimiClosure

def edgeShift {V : Type*} (G : SimpleGraph V) (u v w : V) : SimpleGraph V :=
  (G.deleteEdges {s(u, w)}) ⊔ SimpleGraph.fromEdgeSet {s(v, w)}

instance instDecidableRelEdgeShift {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) :
    DecidableRel (edgeShift G u v w).Adj := fun a b =>
  decidable_of_iff
    ((G.Adj a b ∧ s(a, b) ≠ s(u, w)) ∨ (s(a, b) = s(v, w) ∧ a ≠ b))
    (by simp [edgeShift, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
      SimpleGraph.fromEdgeSet_adj])

theorem edgeShift_adj_iff {V : Type*} (G : SimpleGraph V) {u v w : V} (hne_vw : v ≠ w) (a b : V) :
    (edgeShift G u v w).Adj a b ↔ (G.Adj a b ∧ s(a, b) ≠ s(u, w)) ∨ s(a, b) = s(v, w) := by
  simp only [edgeShift, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      intro hab
      subst hab
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne_vw rfl

theorem edgeShift_neighborFinset_u {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huw : G.Adj u w) (huv : u ≠ v) (hvw : v ≠ w) :
    (edgeShift G u v w).neighborFinset u = (G.neighborFinset u).erase w := by
  have huw_ne : u ≠ w := huw.ne
  ext z
  simp only [SimpleGraph.mem_neighborFinset, edgeShift_adj_iff G hvw, mem_erase, Sym2.eq_iff,
    ne_eq, true_and]
  constructor
  · rintro (⟨hz, hne⟩ | (⟨h, _⟩ | ⟨h, _⟩))
    · exact ⟨fun hzw => hne (Or.inl hzw), hz⟩
    · exact absurd h huv
    · exact absurd h huw_ne
  · rintro ⟨hzw, hz⟩
    refine Or.inl ⟨hz, ?_⟩
    rintro (h | ⟨h, _⟩)
    · exact hzw h
    · exact huw_ne h

theorem edgeShift_neighborFinset_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huw : G.Adj u w) (huv : u ≠ v) (hvw : v ≠ w) :
    (edgeShift G u v w).neighborFinset v = insert w (G.neighborFinset v) := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset, edgeShift_adj_iff G hvw, mem_insert, Sym2.eq_iff,
    ne_eq, true_and]
  constructor
  · rintro (⟨hz, _⟩ | (rfl | ⟨h, _⟩))
    · exact Or.inr hz
    · exact Or.inl rfl
    · exact absurd h hvw
  · rintro (rfl | hz)
    · exact Or.inr (Or.inl rfl)
    · refine Or.inl ⟨hz, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact huv.symm h
      · exact hvw h

theorem edgeShift_neighborFinset_w {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huw : G.Adj u w) (hvw : v ≠ w) :
    (edgeShift G u v w).neighborFinset w = insert v ((G.neighborFinset w).erase u) := by
  have huw_ne : u ≠ w := huw.ne
  ext z
  simp only [SimpleGraph.mem_neighborFinset, edgeShift_adj_iff G hvw, mem_insert, mem_erase,
    Sym2.eq_iff, ne_eq, true_and]
  constructor
  · rintro (⟨hz, hne⟩ | (⟨h, _⟩ | rfl))
    · exact Or.inr ⟨fun hzu => hne (Or.inr hzu), hz⟩
    · exact absurd h hvw.symm
    · exact Or.inl rfl
  · rintro (rfl | ⟨hzu, hz⟩)
    · exact Or.inr (Or.inr rfl)
    · refine Or.inl ⟨hz, ?_⟩
      rintro (⟨h, _⟩ | h)
      · exact huw_ne.symm h
      · exact hzu h

theorem edgeShift_neighborFinset_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w z : V}
    (hvw : v ≠ w) (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) :
    (edgeShift G u v w).neighborFinset z = G.neighborFinset z := by
  ext x
  simp only [SimpleGraph.mem_neighborFinset, edgeShift_adj_iff G hvw, Sym2.eq_iff, ne_eq]
  constructor
  · rintro (⟨hx, _⟩ | (⟨h, _⟩ | ⟨h, _⟩))
    · exact hx
    · exact absurd h hzv
    · exact absurd h hzw
  · intro hx
    refine Or.inl ⟨hx, ?_⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hzu h
    · exact hzw h

theorem edgeShift_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huw : G.Adj u w) (hnot_vw : ¬ G.Adj v w) (huv : u ≠ v) (hvw : v ≠ w) :
    (edgeShift G u v w).degree u = G.degree u - 1 ∧
    (edgeShift G u v w).degree v = G.degree v + 1 ∧
    (∀ z : V, z ≠ u → z ≠ v → (edgeShift G u v w).degree z = G.degree z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.degree, edgeShift_neighborFinset_u G huw huv hvw,
      card_erase_of_mem ((G.mem_neighborFinset u w).mpr huw), SimpleGraph.degree]
  · have hw_not : w ∉ G.neighborFinset v := fun h => hnot_vw ((G.mem_neighborFinset v w).mp h)
    rw [SimpleGraph.degree, edgeShift_neighborFinset_v G huw huv hvw,
      card_insert_of_notMem hw_not, SimpleGraph.degree]
  · intro z hzu hzv
    by_cases hzw : z = w
    · subst hzw
      have hu_mem : u ∈ G.neighborFinset z := (G.mem_neighborFinset z u).mpr huw.symm
      have hv_not : v ∉ G.neighborFinset z := fun h => hnot_vw ((G.mem_neighborFinset z v).mp h).symm
      have hv_not' : v ∉ (G.neighborFinset z).erase u := fun h => hv_not (mem_of_mem_erase h)
      rw [SimpleGraph.degree, edgeShift_neighborFinset_w G huw hvw,
        card_insert_of_notMem hv_not', card_erase_add_one hu_mem, SimpleGraph.degree]
    · rw [SimpleGraph.degree, edgeShift_neighborFinset_other G hvw hzu hzv hzw, SimpleGraph.degree]

theorem isGraphic_of_exchangeStep {s₁ s₂ : List ℕ}
    (hstep : ExchangeStep s₁ s₂) (hg₂ : IsGraphic s₂) : IsGraphic s₁ := by
  rcases hstep with ⟨hsort₁, _, m, a, b, hba, hb1, hm₁, hm₂⟩
  rcases hg₂ with ⟨n, G, instG, hdegG⟩
  have hmulG : degMultiset G = (a + 1) ::ₘ (b - 1) ::ₘ m := by
    rw [← degList_coe, hdegG, hm₂]
  have ha1_mem : a + 1 ∈ (Finset.univ : Finset (Fin n)).val.map (fun x => G.degree x) := by
    change a + 1 ∈ degMultiset G
    rw [hmulG]
    exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_map.mp ha1_mem with ⟨u, _, hu_deg⟩
  have huniv_u : (Finset.univ : Finset (Fin n)).val = u ::ₘ (Finset.univ.erase u).val := by
    calc
      (Finset.univ : Finset (Fin n)).val = (insert u (Finset.univ.erase u)).val :=
        congrArg Finset.val (insert_erase (mem_univ u)).symm
      _ = u ::ₘ (Finset.univ.erase u).val := Finset.insert_val_of_notMem (notMem_erase u _)
  have hrem_u : (Finset.univ.erase u).val.map (fun x => G.degree x) = (b - 1) ::ₘ m := by
    have h1 : (a + 1) ::ₘ (Finset.univ.erase u).val.map (fun x => G.degree x) =
        (a + 1) ::ₘ (b - 1) ::ₘ m := by
      calc
        (a + 1) ::ₘ (Finset.univ.erase u).val.map (fun x => G.degree x)
            = G.degree u ::ₘ (Finset.univ.erase u).val.map (fun x => G.degree x) := by rw [hu_deg]
        _ = (Finset.univ : Finset (Fin n)).val.map (fun x => G.degree x) := by
            rw [huniv_u, Multiset.map_cons]
        _ = (a + 1) ::ₘ (b - 1) ::ₘ m := hmulG
    exact (Multiset.cons_inj_right (a + 1)).mp h1
  have hb1_mem : b - 1 ∈ (Finset.univ.erase u).val.map (fun x => G.degree x) := by
    rw [hrem_u]
    exact Multiset.mem_cons_self _ _
  rcases Multiset.mem_map.mp hb1_mem with ⟨v, hv_mem_val, hv_deg⟩
  have hv_mem : v ∈ (Finset.univ : Finset (Fin n)).erase u := Finset.mem_def.mpr hv_mem_val
  have huv : u ≠ v := (mem_erase.mp hv_mem).1.symm
  have herase_uv : (Finset.univ.erase u).val = v ::ₘ ((Finset.univ.erase u).erase v).val := by
    calc
      (Finset.univ.erase u).val = (insert v ((Finset.univ.erase u).erase v)).val :=
        congrArg Finset.val (insert_erase hv_mem).symm
      _ = v ::ₘ ((Finset.univ.erase u).erase v).val := Finset.insert_val_of_notMem (notMem_erase v _)
  have hrem_uv : ((Finset.univ.erase u).erase v).val.map (fun x => G.degree x) = m := by
    have h1 : (b - 1) ::ₘ ((Finset.univ.erase u).erase v).val.map (fun x => G.degree x) =
        (b - 1) ::ₘ m := by
      calc
        (b - 1) ::ₘ ((Finset.univ.erase u).erase v).val.map (fun x => G.degree x)
            = G.degree v ::ₘ ((Finset.univ.erase u).erase v).val.map (fun x => G.degree x) := by
                rw [hv_deg]
        _ = (Finset.univ.erase u).val.map (fun x => G.degree x) := by
            rw [herase_uv, Multiset.map_cons]
        _ = (b - 1) ::ₘ m := hrem_u
    exact (Multiset.cons_inj_right (b - 1)).mp h1

  let A : Finset (Fin n) := (G.neighborFinset u).erase v
  let B : Finset (Fin n) := (G.neighborFinset v).erase u
  have hA_card : a ≤ A.card := by
    have h1 : G.degree u - 1 ≤ A.card := by
      rw [SimpleGraph.degree]
      exact Finset.pred_card_le_card_erase
    omega
  have hB_card : B.card ≤ b - 1 := by
    have h1 : B.card ≤ G.degree v := by
      rw [SimpleGraph.degree]
      exact Finset.card_le_card (Finset.erase_subset u _)
    omega
  have hsdiff_pos : 0 < (A \ B).card := by
    have h := Finset.le_card_sdiff B A
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hsdiff_pos
  have hwA : w ∈ A := (mem_sdiff.mp hw).1
  have hw_not_B : w ∉ B := (mem_sdiff.mp hw).2
  have hwv : w ≠ v := (mem_erase.mp hwA).1
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_erase.mp hwA).2
  have hwu : w ≠ u := huw.ne.symm
  have hnot_vw : ¬ G.Adj v w := by
    intro h
    exact hw_not_B (mem_erase.mpr ⟨hwu, (G.mem_neighborFinset v w).mpr h⟩)
  let G' : SimpleGraph (Fin n) := edgeShift G u v w
  obtain ⟨hdeg_u', hdeg_v', hdeg_other'⟩ := edgeShift_degree G huw hnot_vw huv hwv.symm
  have hmulG' : degMultiset G' = (s₁ : Multiset ℕ) := by
    unfold degMultiset
    rw [huniv_u, herase_uv, Multiset.map_cons, Multiset.map_cons, hdeg_u', hdeg_v',
      hu_deg, hv_deg, hm₁]
    have ha_eq : a + 1 - 1 = a := by omega
    have hb_eq : b - 1 + 1 = b := by omega
    rw [ha_eq, hb_eq]
    congr 2
    rw [← hrem_uv]
    apply Multiset.map_congr rfl
    intro z hz
    have hz' := Finset.mem_def.mpr hz
    have hzv : z ≠ v := (mem_erase.mp hz').1
    have hzu : z ≠ u := (mem_erase.mp (mem_erase.mp hz').2).1
    exact hdeg_other' z hzu hzv
  refine ⟨n, G', inferInstance, ?_⟩
  exact eq_of_pairwise_ge_of_coe_eq (degList_pairwise G') hsort₁ (by rw [degList_coe, hmulG'])

theorem isGraphic_of_exchangeStep_chain {s₁ s₂ : List ℕ}
    (hchain : Relation.ReflTransGen ExchangeStep s₁ s₂) (hg₂ : IsGraphic s₂) :
    IsGraphic s₁ := by
  induction hchain with
  | refl => exact hg₂
  | tail _ hstep ih => exact ih (isGraphic_of_exchangeStep hstep hg₂)

theorem isGraphic_havelHakimiStep {s : List ℕ} (hs : IsGraphic s) :
    IsGraphic (SimpleGraph.havelHakimiStep s) := by
  cases s with
  | nil =>
    simp only [SimpleGraph.havelHakimiStep]
    exact ⟨0, ⊥, inferInstance, by simp [degList, degMultiset]⟩
  | cons d rest =>
    rcases hs with ⟨n, G, _, hdegG⟩
    have hd_mem : d ∈ degMultiset G := by
      rw [← degList_coe, hdegG]
      simp
    rcases Multiset.mem_map.mp hd_mem with ⟨v, _, hv_deg⟩
    have hmax : ∀ u : Fin n, G.degree u ≤ G.degree v := by
      intro u
      have hu_mem : G.degree u ∈ d :: rest := by
        rw [← hdegG]
        unfold degList
        rw [Multiset.mem_sort]
        exact Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp (mem_univ u), rfl⟩
      rcases List.mem_cons.mp hu_mem with h | h
      · omega
      · have hpw := degList_pairwise G
        rw [hdegG, List.pairwise_cons] at hpw
        have := hpw.1 _ h
        omega
    have hcons := degList_eq_cons_of_max G v hmax
    rw [hdegG, hv_deg] at hcons
    have hrest : restList G v = rest := (List.cons.inj hcons).2.symm
    have hchain := exchangeStep_chain_of_maxDegDeletion G v
    rw [hv_deg, hrest] at hchain
    exact isGraphic_of_exchangeStep_chain hchain (isGraphic_of_degList (G.induce { u : Fin n | u ≠ v }))

theorem isHHValid_of_isGraphic : ∀ {s : List ℕ}, IsGraphic s → IsHHValid s := by
  intro s
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hs
    cases s with
    | nil => simp
    | cons d rest =>
      rw [isHHValid_cons]
      have hhh_graphic : IsGraphic (SimpleGraph.havelHakimiStep (d :: rest)) :=
        isGraphic_havelHakimiStep hs
      rcases hs with ⟨n, G, _, hdegG⟩
      have hd_mem : d ∈ degMultiset G := by
        rw [← degList_coe, hdegG]
        simp
      rcases Multiset.mem_map.mp hd_mem with ⟨v, _, hv_deg⟩
      have hmax : ∀ u : Fin n, G.degree u ≤ G.degree v := by
        intro u
        have hu_mem : G.degree u ∈ d :: rest := by
          rw [← hdegG]
          unfold degList
          rw [Multiset.mem_sort]
          exact Multiset.mem_map.mpr ⟨u, Finset.mem_def.mp (mem_univ u), rfl⟩
        rcases List.mem_cons.mp hu_mem with h | h
        · omega
        · have hpw := degList_pairwise G
          rw [hdegG, List.pairwise_cons] at hpw
          have := hpw.1 _ h
          omega
      have hcons := degList_eq_cons_of_max G v hmax
      rw [hdegG, hv_deg] at hcons
      have hrest : rest = restList G v := (List.cons.inj hcons).2
      subst hrest
      obtain ⟨S, hScard, hSpos, _⟩ := induce_ne_degList_as_indexed_decrement G v
      rw [hv_deg] at hScard
      have hd_le : d ≤ (restList G v).length := by
        rw [← hScard]
        exact (Finset.card_le_univ S).trans (by simp)
      have htake_pos : ∀ x ∈ (restList G v).take d, 1 ≤ x := by
        intro x hx
        have hmem_top : x ∈ (topFinset (restList G v).length d).val.map (fun i => (restList G v)[i]) := by
          rw [← list_take_coe_eq_topFinset_map]
          exact Multiset.mem_coe.mpr hx
        rcases Multiset.mem_map.mp hmem_top with ⟨i, hi_top, rfl⟩
        by_cases hiS : i ∈ S
        · exact hSpos i hiS
        ·
          have hi_top' : i ∈ topFinset (restList G v).length d := Finset.mem_def.mpr hi_top
          have hcard_top : (topFinset (restList G v).length d).card = d := card_topFinset hd_le
          have h1 := Finset.card_sdiff_add_card_inter (topFinset (restList G v).length d) S
          have h2 := Finset.card_sdiff_add_card_inter S (topFinset (restList G v).length d)
          rw [Finset.inter_comm] at h2
          have hpos_diff : 0 < (topFinset (restList G v).length d \ S).card :=
            Finset.card_pos.mpr ⟨i, mem_sdiff.mpr ⟨hi_top', hiS⟩⟩
          have hSdiff_pos : 0 < (S \ topFinset (restList G v).length d).card := by omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hSdiff_pos
          have hjS : j ∈ S := (mem_sdiff.mp hj).1
          have hj_not : j ∉ topFinset (restList G v).length d := (mem_sdiff.mp hj).2
          have hi_lt : i.1 < d := (mem_filter.mp hi_top').2
          have hj_ge : d ≤ j.1 := by
            simp only [topFinset, mem_filter, mem_univ, true_and, not_lt] at hj_not
            exact hj_not
          have hrest_pw : (restList G v).Pairwise (· ≥ ·) := restList_pairwise G v
          have hle : (restList G v)[j] ≤ (restList G v)[i] :=
            pairwise_ge_getElem_le hrest_pw i.2 j.2 (by omega)
          exact (hSpos j hjS).trans hle
      refine ⟨hd_le, htake_pos, ?_⟩
      apply ih (SimpleGraph.havelHakimiStep (d :: restList G v)).length
      · rw [SimpleGraph.havelHakimiStep_length_cons, ← hlen]
        simp
      · rfl
      · exact hhh_graphic

def addApex {V : Type*} (H : SimpleGraph V) (A : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some j => j ∈ A
    | some i, none => i ∈ A
    | some i, some j => H.Adj i j
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact H.loopless.irrefl i h⟩

instance instDecidableRelAddApex {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) :
    DecidableRel (addApex H A).Adj
  | none, none => isFalse id
  | none, some j => inferInstanceAs (Decidable (j ∈ A))
  | some i, none => inferInstanceAs (Decidable (i ∈ A))
  | some i, some j => inferInstanceAs (Decidable (H.Adj i j))

private lemma addApex_degree_none {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) :
    (addApex H A).degree none = A.card := by
  let someEmb : V ↪ Option V := ⟨some, Option.some_injective V⟩
  have hnb : (addApex H A).neighborFinset none = A.map someEmb := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | none => simp [addApex, someEmb]
    | some j => simp [addApex, someEmb]
  rw [SimpleGraph.degree, hnb, card_map]

private lemma addApex_degree_some {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A : Finset V) (i : V) :
    (addApex H A).degree (some i) = if i ∈ A then H.degree i + 1 else H.degree i := by
  let someEmb : V ↪ Option V := ⟨some, Option.some_injective V⟩
  by_cases hi : i ∈ A
  · have hnb : (addApex H A).neighborFinset (some i) =
        insert none ((H.neighborFinset i).map someEmb) := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | none => simp [addApex, hi]
      | some j => simp [addApex, someEmb, SimpleGraph.mem_neighborFinset]
    have hnone_not : none ∉ (H.neighborFinset i).map someEmb := by
      simp [someEmb]
    rw [if_pos hi, SimpleGraph.degree, hnb, card_insert_of_notMem hnone_not, card_map,
      SimpleGraph.degree]
  · have hnb : (addApex H A).neighborFinset (some i) = (H.neighborFinset i).map someEmb := by
      ext x
      rw [SimpleGraph.mem_neighborFinset]
      cases x with
      | none => simp [addApex, hi, someEmb]
      | some j => simp [addApex, someEmb, SimpleGraph.mem_neighborFinset]
    rw [if_neg hi, SimpleGraph.degree, hnb, card_map, SimpleGraph.degree]

private lemma list_map_sub_one_add_one {l : List ℕ} (h : ∀ x ∈ l, 1 ≤ x) :
    l.map ((· + 1) ∘ (· - 1)) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (by simp)
    have hxs : ∀ y ∈ xs, 1 ≤ y := fun y hy => h y (by simp [hy])
    simp only [List.map_cons, Function.comp_apply, ih hxs]
    congr 1
    omega

theorem isGraphic_of_isHHValid : ∀ {s : List ℕ}, s.Pairwise (· ≥ ·) → IsHHValid s → IsGraphic s := by
  intro s
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hsort hvalid
    cases s with
    | nil =>
      exact ⟨0, ⊥, inferInstance, by simp [degList, degMultiset]⟩
    | cons d rest =>
      rw [isHHValid_cons] at hvalid
      rcases hvalid with ⟨hd_le, htake_pos, hhh_valid⟩
      have hhh_graphic : IsGraphic (SimpleGraph.havelHakimiStep (d :: rest)) := by
        apply ih (SimpleGraph.havelHakimiStep (d :: rest)).length
        · rw [SimpleGraph.havelHakimiStep_length_cons, ← hlen]
          simp
        · rfl
        · exact havelHakimiStep_pairwise _
        · exact hhh_valid
      rcases hhh_graphic with ⟨k, H, _, hdegH⟩
      have hk_len : k = rest.length := by
        have h1 := degList_length H
        rw [hdegH, SimpleGraph.havelHakimiStep_length_cons, Fintype.card_fin] at h1
        exact h1.symm

      let degOfFn : List ℕ := List.ofFn (fun i : Fin k => H.degree i)
      have hdegOfFn_coe : (degOfFn : Multiset ℕ) =
          (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) + (rest.drop d : Multiset ℕ) := by
        have h1 : (degOfFn : Multiset ℕ) = degMultiset H := by
          unfold degMultiset degOfFn
          rw [← finRange_coe_eq_univ_val, Multiset.map_coe, List.ofFn_eq_map]
        rw [h1, ← degList_coe, hdegH, havelHakimiStep_coe]
      obtain ⟨S, hSA, hSB⟩ := exists_finset_of_multiset_add degOfFn
        (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) (rest.drop d : Multiset ℕ) hdegOfFn_coe
      have hlen_ofFn : degOfFn.length = k := List.length_ofFn
      let eLen : Fin degOfFn.length ≃ Fin k := Fin.castOrderIso hlen_ofFn |>.toEquiv
      let A : Finset (Fin k) := S.map eLen.toEmbedding
      have hA_map : A.val.map (fun i => H.degree i) =
          (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
        rw [Finset.map_val, Multiset.map_map, ← hSA]
        apply Multiset.map_congr rfl
        intro i _
        change H.degree (eLen i) = (List.ofFn (fun j : Fin k => H.degree j))[i.1]'(by simpa [degOfFn] using i.2)
        rw [List.getElem_ofFn]
        rfl
      have hcompl_A : Finset.univ \ A = (Finset.univ \ S).map eLen.toEmbedding := by
        ext j
        simp only [A, mem_sdiff, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro hj
          refine ⟨eLen.symm j, ?_, eLen.apply_symm_apply j⟩
          intro hmem
          exact hj ⟨eLen.symm j, hmem, eLen.apply_symm_apply j⟩
        · rintro ⟨i, hi, rfl⟩ ⟨i', hi', heq⟩
          exact hi (eLen.injective heq ▸ hi')
      have hB_map : (Finset.univ \ A).val.map (fun i => H.degree i) = (rest.drop d : Multiset ℕ) := by
        rw [hcompl_A, Finset.map_val, Multiset.map_map, ← hSB]
        apply Multiset.map_congr rfl
        intro i _
        change H.degree (eLen i) = (List.ofFn (fun j : Fin k => H.degree j))[i.1]'(by simpa [degOfFn] using i.2)
        rw [List.getElem_ofFn]
        rfl
      have hA_card : A.card = d := by
        have h1 : A.card = (((rest.take d).map (· - 1) : List ℕ) : Multiset ℕ).card := by
          rw [← hA_map, Multiset.card_map]
          rfl
        simp only [Multiset.coe_card, List.length_map, List.length_take] at h1
        omega

      let G : SimpleGraph (Option (Fin k)) := addApex H A
      let someEmb : Fin k ↪ Option (Fin k) := ⟨some, Option.some_injective _⟩
      have huniv_opt : (Finset.univ : Finset (Option (Fin k))) =
          insert none ((Finset.univ : Finset (Fin k)).map someEmb) := by
        ext x
        cases x with
        | none => simp
        | some i => simp [someEmb]
      have hnone_not : none ∉ (Finset.univ : Finset (Fin k)).map someEmb := by
        simp [someEmb]
      have huniv_split : (Finset.univ : Finset (Fin k)).val = A.val + (Finset.univ \ A).val := by
        have hdisj : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
        have hunion : A ∪ (Finset.univ \ A) = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        calc
          (Finset.univ : Finset (Fin k)).val = (A ∪ (Finset.univ \ A)).val :=
            congrArg Finset.val hunion.symm
          _ = A.val + (Finset.univ \ A).val := finset_union_val_of_disjoint hdisj
      have hmulG : degMultiset G = ((d :: rest : List ℕ) : Multiset ℕ) := by
        unfold degMultiset
        rw [huniv_opt, Finset.insert_val_of_notMem hnone_not, Multiset.map_cons,
          addApex_degree_none H A, hA_card, Finset.map_val, Multiset.map_map]
        have hsome_fun : ((fun x => G.degree x) ∘ ⇑someEmb) =
            (fun i => if i ∈ A then H.degree i + 1 else H.degree i) := by
          funext i
          exact addApex_degree_some H A i
        rw [hsome_fun, huniv_split, Multiset.map_add]
        have hpartA : A.val.map (fun i => if i ∈ A then H.degree i + 1 else H.degree i) =
            (rest.take d : Multiset ℕ) := by
          have h1 : A.val.map (fun i => if i ∈ A then H.degree i + 1 else H.degree i) =
              (A.val.map (fun i => H.degree i)).map (· + 1) := by
            rw [Multiset.map_map]
            apply Multiset.map_congr rfl
            intro i hi
            simp [Finset.mem_def.mpr hi]
          rw [h1, hA_map, Multiset.map_coe, List.map_map]
          congr 1
          exact list_map_sub_one_add_one htake_pos
        have hpartB : (Finset.univ \ A).val.map
            (fun i => if i ∈ A then H.degree i + 1 else H.degree i) =
            (rest.drop d : Multiset ℕ) := by
          rw [← hB_map]
          apply Multiset.map_congr rfl
          intro i hi
          have hnot : i ∉ A := (mem_sdiff.mp (Finset.mem_def.mpr hi)).2
          simp [hnot]
        rw [hpartA, hpartB, Multiset.coe_add, List.take_append_drop]
        rfl
      have hdegG : degList G = d :: rest :=
        eq_of_pairwise_ge_of_coe_eq (degList_pairwise G) hsort (by rw [degList_coe, hmulG])
      rw [← hdegG]
      exact isGraphic_of_degList G

theorem isGraphic_iff_sorted_hhValid (s : List ℕ) :
    IsGraphic s ↔ s.Pairwise (· ≥ ·) ∧ IsHHValid s :=
  ⟨fun h => ⟨isGraphic_pairwise h, isHHValid_of_isGraphic h⟩,
   fun ⟨hs, hv⟩ => isGraphic_of_isHHValid hs hv⟩

theorem isHHValid_of_exchangeStep {s₁ s₂ : List ℕ}
    (hstep : ExchangeStep s₁ s₂) (hv₂ : IsHHValid s₂) : IsHHValid s₁ :=
  isHHValid_of_isGraphic (isGraphic_of_exchangeStep hstep (isGraphic_of_isHHValid hstep.2.1 hv₂))

theorem graphic_exchangeStep_chain_of_end {s₁ s₂ : List ℕ}
    (hchain : Relation.ReflTransGen ExchangeStep s₁ s₂) (hg₂ : IsGraphic s₂) :
    Relation.ReflTransGen (fun a b => ExchangeStep a b ∧ IsGraphic a ∧ IsGraphic b) s₁ s₂ := by
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hgb : IsGraphic b := isGraphic_of_exchangeStep hbc hg₂
    exact Relation.ReflTransGen.tail (ih hgb) ⟨hbc, hgb, hg₂⟩

theorem hhValid_exchangeStep_chain_of_end {s₁ s₂ : List ℕ}
    (hchain : Relation.ReflTransGen ExchangeStep s₁ s₂) (hv₂ : IsHHValid s₂) :
    Relation.ReflTransGen (fun a b => ExchangeStep a b ∧ IsHHValid a ∧ IsHHValid b) s₁ s₂ := by
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    have hvb : IsHHValid b := isHHValid_of_exchangeStep hbc hv₂
    exact Relation.ReflTransGen.tail (ih hvb) ⟨hbc, hvb, hv₂⟩

theorem graphic_exchangeStep_chain_of_maxDegDeletion {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    Relation.ReflTransGen (fun a b => ExchangeStep a b ∧ IsGraphic a ∧ IsGraphic b)
      (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v))
      (degList (Q.induce { u : V | u ≠ v })) :=
  graphic_exchangeStep_chain_of_end
    (exchangeStep_chain_of_maxDegDeletion Q v)
    (isGraphic_of_degList (Q.induce { u : V | u ≠ v }))

theorem hhValid_exchangeStep_chain_of_maxDegDeletion {V : Type*} [Fintype V] [DecidableEq V]
    (Q : SimpleGraph V) [DecidableRel Q.Adj] (v : V) :
    Relation.ReflTransGen (fun a b => ExchangeStep a b ∧ IsHHValid a ∧ IsHHValid b)
      (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v))
      (degList (Q.induce { u : V | u ≠ v })) :=
  hhValid_exchangeStep_chain_of_end
    (exchangeStep_chain_of_maxDegDeletion Q v)
    (isHHValid_of_isGraphic (isGraphic_of_degList (Q.induce { u : V | u ≠ v })))

end HavelHakimiClosure

end WOWII61.ResidueGraph

namespace WOWII61.ResidueGraph

open SimpleGraph Finset WOWII61.PackingBound

def ExchangeStepMonotonePremise : Prop :=
  ∀ s₁ s₂ : List ℕ,
    ExchangeStep s₁ s₂ → IsHHValid s₁ → IsHHValid s₂ →
    SimpleGraph.residueAux s₁ ≤ SimpleGraph.residueAux s₂

def ExchangeStepGraphicMonotonePremise : Prop :=
  ∀ s₁ s₂ : List ℕ,
    ExchangeStep s₁ s₂ → IsGraphic s₁ → IsGraphic s₂ →
    SimpleGraph.residueAux s₁ ≤ SimpleGraph.residueAux s₂

def DominatedByMonotonePremise : Prop :=
  ∀ s₁ s₂ : List ℕ,
    DominatedBy s₁ s₂ → IsHHValid s₁ → IsHHValid s₂ →
    SimpleGraph.residueAux s₁ ≤ SimpleGraph.residueAux s₂

def MultisetDecrementMonotonePremise : Prop :=
  ∀ (d : ℕ) (r : List ℕ) (M_A M_B : Multiset ℕ),
    0 < d →
    (d :: r).Pairwise (· ≥ ·) →
    IsHHValid (d :: r) →
    (r : Multiset ℕ) = M_A + M_B →
    Multiset.card M_A = d →
    (∀ x ∈ M_A, 1 ≤ x) →
    IsHHValid ((M_A.map (· - 1) + M_B).sort (· ≥ ·)) →
    SimpleGraph.residueAux (SimpleGraph.havelHakimiStep (d :: r)) ≤
      SimpleGraph.residueAux ((M_A.map (· - 1) + M_B).sort (· ≥ ·))

def IndexedDecrementMonotonePremise : Prop :=
  ∀ (d : ℕ) (r : List ℕ) (S : Finset (Fin r.length)),
    0 < d →
    (d :: r).Pairwise (· ≥ ·) →
    IsHHValid (d :: r) →
    S.card = d →
    (∀ i ∈ S, 1 ≤ r[i]) →
    let s' := ((List.finRange r.length).map (fun i => if i ∈ S then r[i] - 1 else r[i])).mergeSort
      (· ≥ ·)
    IsHHValid s' →
    SimpleGraph.residueAux (SimpleGraph.havelHakimiStep (d :: r)) ≤
      SimpleGraph.residueAux s'

theorem exchangeStepMonotone_iff_graphic :
    ExchangeStepMonotonePremise ↔ ExchangeStepGraphicMonotonePremise := by
  constructor
  · intro h s₁ s₂ hstep hg₁ hg₂
    exact h s₁ s₂ hstep (isHHValid_of_isGraphic hg₁) (isHHValid_of_isGraphic hg₂)
  · intro h s₁ s₂ hstep hv₁ hv₂
    exact h s₁ s₂ hstep
      (isGraphic_of_isHHValid hstep.1 hv₁)
      (isGraphic_of_isHHValid hstep.2.1 hv₂)

theorem maxDegDeletionResiduePremise_of_exchangeStep
    (hExch : ExchangeStepMonotonePremise) : MaxDegDeletionResiduePremise := by
  intro n Q _ v hmax hpos
  rw [residue_eq_residueAux_hhStep_of_max Q v hmax hpos, residue_eq_residueAux_degList]
  have hmono : ∀ {a b : List ℕ},
      Relation.ReflTransGen (fun x y => ExchangeStep x y ∧ IsHHValid x ∧ IsHHValid y) a b →
      SimpleGraph.residueAux a ≤ SimpleGraph.residueAux b := by
    intro a b hchain
    induction hchain with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (hExch _ _ hstep.1 hstep.2.1 hstep.2.2)
  exact hmono (hhValid_exchangeStep_chain_of_maxDegDeletion Q v)

theorem maxDegDeletionResiduePremise_of_exchangeStepGraphic
    (hExch : ExchangeStepGraphicMonotonePremise) : MaxDegDeletionResiduePremise :=
  maxDegDeletionResiduePremise_of_exchangeStep (exchangeStepMonotone_iff_graphic.mpr hExch)

theorem maxDegDeletionResiduePremise_of_dominatedBy
    (hDom : DominatedByMonotonePremise) : MaxDegDeletionResiduePremise := by
  intro n Q _ v hmax hpos
  rw [residue_eq_residueAux_hhStep_of_max Q v hmax hpos, residue_eq_residueAux_degList]
  have hdom := dominatedBy_of_maxDegDeletion Q v
  have hQ_valid : IsHHValid (Q.degree v :: restList Q v) := by
    rw [← degList_eq_cons_of_max Q v hmax]
    exact isHHValid_of_isGraphic (isGraphic_of_degList Q)
  have hHH_valid : IsHHValid (SimpleGraph.havelHakimiStep (Q.degree v :: restList Q v)) :=
    ((isHHValid_cons _ _).mp hQ_valid).2.2
  have hDel_valid : IsHHValid (degList (Q.induce { u : Fin n | u ≠ v })) :=
    isHHValid_of_isGraphic (isGraphic_of_degList _)
  exact hDom _ _ hdom hHH_valid hDel_valid

theorem maxDegDeletionResiduePremise_of_multisetDecrement
    (hMul : MultisetDecrementMonotonePremise) : MaxDegDeletionResiduePremise := by
  intro n Q _ v hmax hpos
  rw [residue_eq_residueAux_hhStep_of_max Q v hmax hpos, residue_eq_residueAux_degList]
  obtain ⟨M_A, M_B, hrest, hdel, hcard, hposA⟩ := induce_ne_degMultiset_partition Q v
  have hcons : degList Q = Q.degree v :: restList Q v := degList_eq_cons_of_max Q v hmax
  have hsort : (Q.degree v :: restList Q v).Pairwise (· ≥ ·) := hcons ▸ degList_pairwise Q
  have hQ_valid : IsHHValid (Q.degree v :: restList Q v) :=
    hcons ▸ isHHValid_of_isGraphic (isGraphic_of_degList Q)
  have hcoe : ((restList Q v : List ℕ) : Multiset ℕ) = M_A + M_B := by
    rw [restList_coe, hrest]
  have hdel_list : degList (Q.induce { u : Fin n | u ≠ v }) =
      (M_A.map (· - 1) + M_B).sort (· ≥ ·) := by
    unfold degList
    rw [hdel]
  have hdel_valid : IsHHValid ((M_A.map (· - 1) + M_B).sort (· ≥ ·)) := by
    rw [← hdel_list]
    exact isHHValid_of_isGraphic (isGraphic_of_degList _)
  rw [hdel_list]
  exact hMul (Q.degree v) (restList Q v) M_A M_B hpos hsort hQ_valid hcoe hcard hposA hdel_valid

theorem maxDegDeletionResiduePremise_of_indexedDecrement
    (hIdx : IndexedDecrementMonotonePremise) : MaxDegDeletionResiduePremise := by
  intro n Q _ v hmax hpos
  rw [residue_eq_residueAux_hhStep_of_max Q v hmax hpos, residue_eq_residueAux_degList]
  obtain ⟨S, hcard, hposS, hdel⟩ := induce_ne_degList_as_indexed_decrement Q v
  have hcons : degList Q = Q.degree v :: restList Q v := degList_eq_cons_of_max Q v hmax
  have hsort : (Q.degree v :: restList Q v).Pairwise (· ≥ ·) := hcons ▸ degList_pairwise Q
  have hQ_valid : IsHHValid (Q.degree v :: restList Q v) :=
    hcons ▸ isHHValid_of_isGraphic (isGraphic_of_degList Q)
  have hdel_merge : degList (Q.induce { u : Fin n | u ≠ v }) =
      ((List.finRange (restList Q v).length).map
        (fun i => if i ∈ S then (restList Q v)[i] - 1 else (restList Q v)[i])).mergeSort
        (· ≥ ·) := by
    rw [hdel, decrementedSort_eq_mergeSort_finRange]
  have hdel_valid : IsHHValid
      (((List.finRange (restList Q v).length).map
        (fun i => if i ∈ S then (restList Q v)[i] - 1 else (restList Q v)[i])).mergeSort
        (· ≥ ·)) := by
    rw [← hdel_merge]
    exact isHHValid_of_isGraphic (isGraphic_of_degList _)
  rw [hdel_merge]
  exact hIdx (Q.degree v) (restList Q v) S hpos hsort hQ_valid hcard hposS hdel_valid

end WOWII61.ResidueGraph

namespace WOWII61.ResidueSeq

open SimpleGraph

def IsHHValid : List ℕ → Prop
  | [] => True
  | d :: rest =>
    d ≤ rest.length ∧
    (∀ x ∈ rest.take d, 1 ≤ x) ∧
    IsHHValid (SimpleGraph.havelHakimiStep (d :: rest))
termination_by l => l.length
decreasing_by
  simp [SimpleGraph.havelHakimiStep_length_cons]

def ExchangeStep (s₁ s₂ : List ℕ) : Prop :=
  s₁.Pairwise (· ≥ ·) ∧ s₂.Pairwise (· ≥ ·) ∧
  ∃ (m : Multiset ℕ) (a b : ℕ),
    b ≤ a ∧ 1 ≤ b ∧
    (s₁ : Multiset ℕ) = a ::ₘ b ::ₘ m ∧
    (s₂ : Multiset ℕ) = (a + 1) ::ₘ (b - 1) ::ₘ m

def DominatedBy (s₁ s₂ : List ℕ) : Prop :=
  s₁.Pairwise (· ≥ ·) ∧ s₂.Pairwise (· ≥ ·) ∧
  s₁.length = s₂.length ∧ s₁.sum = s₂.sum ∧
  ∀ k : ℕ, (s₁.take k).sum ≤ (s₂.take k).sum

def SafeDoubleDec (b a : List ℕ) : Prop :=
  b.Pairwise (· ≥ ·) ∧ a.Pairwise (· ≥ ·) ∧
  ∃ (d : ℕ) (rb : List ℕ),
    b = d :: rb ∧ 1 ≤ d ∧ d ≤ rb.length ∧
    ((∃ (m : Multiset ℕ) (x y : ℕ),
        1 ≤ y ∧ y ≤ x ∧ y ≤ rb.getD (d - 1) 0 + 1 ∧
        (b : Multiset ℕ) = x ::ₘ y ::ₘ m ∧
        (a : Multiset ℕ) = (x - 1) ::ₘ (y - 1) ::ₘ m) ∨
     (∃ (m : Multiset ℕ) (x : ℕ),
        2 ≤ x ∧ x ≤ rb.getD (d - 1) 0 + 1 ∧
        (b : Multiset ℕ) = x ::ₘ m ∧
        (a : Multiset ℕ) = (x - 2) ::ₘ m))

def phiStep (d : ℕ) (r : List ℕ) : List ℕ :=
  ((r.take d).map (· - 1) ++ r.drop d).mergeSort (· ≥ ·)

@[simp]
theorem isHHValid_nil : IsHHValid [] ↔ True := by
  rw [IsHHValid]

@[simp]
theorem isHHValid_cons (d : ℕ) (rest : List ℕ) :
    IsHHValid (d :: rest) ↔
      d ≤ rest.length ∧
      (∀ x ∈ rest.take d, 1 ≤ x) ∧
      IsHHValid (SimpleGraph.havelHakimiStep (d :: rest)) := by
  conv_lhs => rw [IsHHValid]

theorem havelHakimiStep_cons_eq_phiStep (d : ℕ) (r : List ℕ) :
    SimpleGraph.havelHakimiStep (d :: r) = phiStep d r := by
  simp [SimpleGraph.havelHakimiStep, phiStep, List.splitAt_eq]

theorem isHHValid_havelHakimiStep {s : List ℕ} (h : IsHHValid s) :
    IsHHValid (SimpleGraph.havelHakimiStep s) := by
  cases s with
  | nil => simp [SimpleGraph.havelHakimiStep]
  | cons d rest => exact ((isHHValid_cons d rest).mp h).2.2

theorem pairwise_mergeSort_ge (l : List ℕ) : (l.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
  simpa using (List.pairwise_mergeSort' (r := (· ≥ ·)) l)

theorem pairwise_phiStep (d : ℕ) (r : List ℕ) : (phiStep d r).Pairwise (· ≥ ·) :=
  pairwise_mergeSort_ge _

theorem pairwise_havelHakimiStep_cons (d : ℕ) (r : List ℕ) :
    (SimpleGraph.havelHakimiStep (d :: r)).Pairwise (· ≥ ·) := by
  rw [havelHakimiStep_cons_eq_phiStep]
  exact pairwise_phiStep d r

theorem coe_mergeSort_ge (l : List ℕ) :
    ((l.mergeSort (· ≥ ·) : List ℕ) : Multiset ℕ) = (l : Multiset ℕ) :=
  Quot.sound (List.mergeSort_perm l (· ≥ ·))

theorem coe_phiStep (d : ℕ) (r : List ℕ) :
    (phiStep d r : Multiset ℕ) = (((r.take d).map (· - 1) ++ r.drop d : List ℕ) : Multiset ℕ) :=
  coe_mergeSort_ge _

theorem length_phiStep (d : ℕ) (r : List ℕ) : (phiStep d r).length = r.length := by
  rw [← havelHakimiStep_cons_eq_phiStep, SimpleGraph.havelHakimiStep_length_cons]

theorem eq_of_coe_eq_of_pairwise {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (hcoe : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ)) : l₁ = l₂ := by
  have hperm : l₁.Perm l₂ := Multiset.coe_eq_coe.mp hcoe
  exact hperm.eq_of_pairwise' h₁ h₂

theorem residueAux_nil : SimpleGraph.residueAux [] = 0 := by
  rw [SimpleGraph.residueAux]

theorem residueAux_cons_zero (rest : List ℕ) :
    SimpleGraph.residueAux (0 :: rest) = 1 + rest.length := by
  rw [SimpleGraph.residueAux]

theorem residueAux_cons_pos {d : ℕ} (hd : 1 ≤ d) (rest : List ℕ) :
    SimpleGraph.residueAux (d :: rest) =
      SimpleGraph.residueAux (SimpleGraph.havelHakimiStep (d :: rest)) := by
  cases d with
  | zero => omega
  | succ k =>
    conv_lhs => unfold SimpleGraph.residueAux
    rfl

theorem residueAux_le_length (l : List ℕ) : SimpleGraph.residueAux l ≤ l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [residueAux_nil]
    | cons d rest =>
      cases d with
      | zero =>
        rw [residueAux_cons_zero]
        simp only [List.length_cons] at hn
        omega
      | succ k =>
        rw [residueAux_cons_pos (by omega)]
        have hlen : (SimpleGraph.havelHakimiStep ((k + 1) :: rest)).length = rest.length :=
          SimpleGraph.havelHakimiStep_length_cons (k + 1) rest
        have hlt : (SimpleGraph.havelHakimiStep ((k + 1) :: rest)).length < n := by
          rw [hlen]; simp only [List.length_cons] at hn; omega
        have hle := ih _ hlt _ rfl
        simp only [List.length_cons] at hn
        omega

theorem getElem_ge_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[j] ≤ l[i] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl i j hi hj hlt

theorem le_head_of_pairwise_ge {d : ℕ} {r : List ℕ} (h : (d :: r).Pairwise (· ≥ ·))
    {x : ℕ} (hx : x ∈ r) : x ≤ d :=
  (List.pairwise_cons.mp h).1 x hx

theorem head_eq_of_coe_cons_of_max {l : List ℕ} {d : ℕ} {m : Multiset ℕ}
    (hl : l.Pairwise (· ≥ ·))
    (hcoe : (l : Multiset ℕ) = d ::ₘ m)
    (hmax : ∀ x ∈ m, x ≤ d) :
    ∃ r : List ℕ, l = d :: r ∧ r.Pairwise (· ≥ ·) ∧ (r : Multiset ℕ) = m := by
  let r := m.sort (· ≥ ·)
  have hr_pw : r.Pairwise (· ≥ ·) := Multiset.pairwise_sort m (· ≥ ·)
  have hr_coe : (r : Multiset ℕ) = m := Multiset.sort_eq m (· ≥ ·)
  have hdr_pw : (d :: r).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨?_, hr_pw⟩
    intro x hx
    have hxm : x ∈ m := by rwa [← hr_coe, Multiset.mem_coe]
    exact hmax x hxm
  have hEq : l = d :: r := eq_of_coe_eq_of_pairwise hl hdr_pw (by
    rw [hcoe, ← hr_coe]; rfl)
  exact ⟨r, hEq, hr_pw, hr_coe⟩

theorem sum_eq_zero_of_forall_zero {l : List ℕ} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = 0 := h a (by simp)
    have ht : t.sum = 0 := ih (fun x hx => h x (by simp [hx]))
    simp [ha, ht]

theorem sum_eq_zero_of_head_zero {r : List ℕ} (h : (0 :: r).Pairwise (· ≥ ·)) :
    (0 :: r).sum = 0 := by
  have hall : ∀ x ∈ r, x = 0 := fun x hx => Nat.le_zero.mp (le_head_of_pairwise_ge h hx)
  simp [sum_eq_zero_of_forall_zero hall]

theorem exists_cons_pos_of_sum_pos {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (hsum : 0 < l.sum) :
    ∃ d r, l = d :: r ∧ 1 ≤ d := by
  cases l with
  | nil => simp at hsum
  | cons d r =>
    cases d with
    | zero =>
      have h0 := sum_eq_zero_of_head_zero hl
      omega
    | succ k =>
      exact ⟨k + 1, r, rfl, by omega⟩

theorem sum_map_sub_one {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) :
    (l.map (· - 1)).sum + l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx])
    have := ih ht
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_phiStep {d : ℕ} {r : List ℕ} (hd : d ≤ r.length) (hpos : ∀ x ∈ r.take d, 1 ≤ x) :
    (phiStep d r).sum + d = r.sum := by
  have hperm : (phiStep d r).Perm ((r.take d).map (· - 1) ++ r.drop d) :=
    List.mergeSort_perm _ _
  rw [hperm.sum_eq, List.sum_append]
  have h1 := sum_map_sub_one hpos
  have hlen : (r.take d).length = d := List.length_take_of_le hd
  have h2 : (r.take d).sum + (r.drop d).sum = r.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

theorem sum_eq_of_coe_eq {l₁ l₂ : List ℕ} (h : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ)) :
    l₁.sum = l₂.sum :=
  (Multiset.coe_eq_coe.mp h).sum_eq

theorem length_eq_of_coe_eq {l₁ l₂ : List ℕ} (h : (l₁ : Multiset ℕ) = (l₂ : Multiset ℕ)) :
    l₁.length = l₂.length :=
  (Multiset.coe_eq_coe.mp h).length_eq

theorem countP_ge_le_of_lt {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {idx c : ℕ} (hidx : idx < l.length) (hlt : l[idx] < c) :
    ((l : Multiset ℕ).filter (c ≤ ·)).card ≤ idx := by
  have hsplit : (l : Multiset ℕ) = ((l.take idx : List ℕ) : Multiset ℕ) +
      ((l.drop idx : List ℕ) : Multiset ℕ) := by
    conv_lhs => rw [← List.take_append_drop idx l]
    rfl
  rw [hsplit, Multiset.filter_add, Multiset.card_add]
  have hdrop : Multiset.filter (c ≤ ·) ((l.drop idx : List ℕ) : Multiset ℕ) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [Multiset.mem_filter, Multiset.mem_coe] at hx
    obtain ⟨hmem, hcx⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    have hidxk : idx + k < l.length := by
      rw [List.length_drop] at hk; omega
    have heq : (l.drop idx)[k] = l[idx + k] := List.getElem_drop
    rw [heq] at hcx
    have hle : l[idx + k] ≤ l[idx] := getElem_ge_of_pairwise_ge hl hidx hidxk (by omega)
    omega
  rw [hdrop, Multiset.card_zero, add_zero]
  have h1 : (Multiset.filter (c ≤ ·) ((l.take idx : List ℕ) : Multiset ℕ)).card ≤
      Multiset.card ((l.take idx : List ℕ) : Multiset ℕ) :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  simpa [List.length_take_of_le (Nat.le_of_lt hidx)] using h1

theorem le_getElem_of_filter_card_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {idx c : ℕ} (hidx : idx < l.length)
    (hcard : idx + 1 ≤ ((l : Multiset ℕ).filter (c ≤ ·)).card) :
    c ≤ l[idx] := by
  by_contra hlt
  push Not at hlt
  have := countP_ge_le_of_lt hl hidx hlt
  omega

theorem exists_last_idx {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {v : ℕ} (hv : v ∈ l) :
    ∃ (r : ℕ) (hr : r < l.length),
      l[r]'hr = v ∧ ∀ k, r < k → (hk : k < l.length) → l[k]'hk < v := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    have ⟨ha_ge, ht_pw⟩ := List.pairwise_cons.mp hl
    by_cases hvt : v ∈ t
    · obtain ⟨r, hr, hval, hlast⟩ := ih ht_pw hvt
      refine ⟨r + 1, by simp; omega, by simp [hval], ?_⟩
      intro k hk hkl
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact hlast k' (by omega) (by simp at hkl; omega)
    · have hav : a = v := by
        rcases List.mem_cons.mp hv with rfl | hmem
        · rfl
        · exact absurd hmem hvt
      subst hav
      refine ⟨0, by simp, by simp, ?_⟩
      intro k hk hkl
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < t.length := by simp at hkl; omega
        have hmem : t[k'] ∈ t := List.getElem_mem hk'
        have hle : t[k'] ≤ a := ha_ge _ hmem
        have hne : t[k'] ≠ a := fun heq => hvt (heq ▸ hmem)
        omega

theorem exists_first_idx {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {v : ℕ} (hv : v ∈ l) :
    ∃ (i : ℕ) (hi : i < l.length),
      l[i]'hi = v ∧ ∀ k, k < i → (hk : k < l.length) → v < l[k]'hk := by
  induction l with
  | nil => cases hv
  | cons a t ih =>
    have ⟨ha_ge, ht_pw⟩ := List.pairwise_cons.mp hl
    by_cases hav : a = v
    · subst hav
      exact ⟨0, by simp, by simp, fun k hk _ => by omega⟩
    · have hvt : v ∈ t := by
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact absurd rfl hav
        · exact hmem
      have hva : v < a := by
        have hle := ha_ge v hvt
        omega
      obtain ⟨i, hi, hval, hfirst⟩ := ih ht_pw hvt
      refine ⟨i + 1, by simp; omega, by simp [hval], ?_⟩
      intro k hk hkl
      cases k with
      | zero => simpa using hva
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact hfirst k' (by omega) (by simp at hkl; omega)

theorem coe_set_cons (l : List ℕ) {idx : ℕ} (hidx : idx < l.length) (y : ℕ) :
    l[idx] ::ₘ ((l.set idx y : List ℕ) : Multiset ℕ) = y ::ₘ (l : Multiset ℕ) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    cases idx with
    | zero =>
      change a ::ₘ (y ::ₘ (t : Multiset ℕ)) = y ::ₘ (a ::ₘ (t : Multiset ℕ))
      exact Multiset.cons_swap a y (t : Multiset ℕ)
    | succ k =>
      have hk : k < t.length := by simp at hidx; omega
      change t[k] ::ₘ (a ::ₘ ((t.set k y : List ℕ) : Multiset ℕ)) =
        y ::ₘ (a ::ₘ (t : Multiset ℕ))
      rw [Multiset.cons_swap t[k] a, ih hk, Multiset.cons_swap y a]

theorem coe_set_eq_of_coe_cons {l : List ℕ} {idx v y : ℕ} {m : Multiset ℕ}
    (hidx : idx < l.length) (hval : l[idx] = v) (hcoe : (l : Multiset ℕ) = v ::ₘ m) :
    ((l.set idx y : List ℕ) : Multiset ℕ) = y ::ₘ m := by
  have h := coe_set_cons l hidx y
  rw [hval, hcoe, Multiset.cons_swap y v m] at h
  exact (Multiset.cons_inj_right v).mp h

theorem pairwise_set_dec_last {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {r v : ℕ} (hr : r < l.length) (hval : l[r] = v)
    (hlast : ∀ k, r < k → (hk : k < l.length) → l[k] < v) :
    (l.set r (v - 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.length_set] at hi hj
  rw [List.getElem_set, List.getElem_set]
  split_ifs with h1 h2 h3
  · omega
  · have hlt : l[j] < v := hlast j (by omega) hj
    omega
  · subst h3
    have hle : l[r] ≤ l[i] := getElem_ge_of_pairwise_ge hl hi hj (by omega)
    omega
  · exact getElem_ge_of_pairwise_ge hl hi hj (by omega)

theorem pairwise_set_inc_first {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {i u : ℕ} (hi : i < l.length) (hval : l[i] = u)
    (hfirst : ∀ k, k < i → (hk : k < l.length) → u < l[k]) :
    (l.set i (u + 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  rw [List.length_set] at ha hb
  rw [List.getElem_set, List.getElem_set]
  split_ifs with h1 h2 h3
  · omega
  · subst h1
    have hle : l[b] ≤ l[i] := getElem_ge_of_pairwise_ge hl ha hb (by omega)
    omega
  · have hlt : u < l[a] := hfirst a (by omega) ha
    omega
  · exact getElem_ge_of_pairwise_ge hl ha hb (by omega)

theorem eq_set_dec_last_of_singleDec {M M' : List ℕ} {v : ℕ} {R : Multiset ℕ}
    (hM : M.Pairwise (· ≥ ·)) (hM' : M'.Pairwise (· ≥ ·))
    (hM_eq : (M : Multiset ℕ) = v ::ₘ R)
    (hM'_eq : (M' : Multiset ℕ) = (v - 1) ::ₘ R) :
    ∃ (r : ℕ) (hr : r < M.length),
      M[r]'hr = v ∧
      (∀ k, r < k → (hk : k < M.length) → M[k]'hk < v) ∧
      M' = M.set r (v - 1) := by
  have hvM : v ∈ M := by
    rw [← Multiset.mem_coe, hM_eq]
    exact Multiset.mem_cons_self v R
  obtain ⟨r, hr, hval, hlast⟩ := exists_last_idx hM hvM
  have hpw := pairwise_set_dec_last hM hr hval hlast
  have hcoe := coe_set_eq_of_coe_cons hr hval hM_eq (y := v - 1)
  have hEq : M' = M.set r (v - 1) :=
    eq_of_coe_eq_of_pairwise hM' hpw (by rw [hM'_eq, hcoe])
  exact ⟨r, hr, hval, hlast, hEq⟩

theorem length_eq_of_singleDec {M M' : List ℕ} {v : ℕ} {R : Multiset ℕ}
    (hM_eq : (M : Multiset ℕ) = v ::ₘ R)
    (hM'_eq : (M' : Multiset ℕ) = (v - 1) ::ₘ R) :
    M'.length = M.length := by
  have hc₁ : M.length = (v ::ₘ R).card := by
    rw [← Multiset.coe_card, hM_eq]
  have hc₂ : M'.length = ((v - 1) ::ₘ R).card := by
    rw [← Multiset.coe_card, hM'_eq]
  simp only [Multiset.card_cons] at hc₁ hc₂
  omega

theorem getElem_le_of_singleDec {M M' : List ℕ} {v : ℕ} {R : Multiset ℕ}
    (hM : M.Pairwise (· ≥ ·)) (hM' : M'.Pairwise (· ≥ ·))
    (hM_eq : (M : Multiset ℕ) = v ::ₘ R)
    (hM'_eq : (M' : Multiset ℕ) = (v - 1) ::ₘ R)
    {i : ℕ} (hi : i < M.length) (hi' : i < M'.length) :
    M'[i]'hi' ≤ M[i]'hi := by
  obtain ⟨r, hr, hval, _, rfl⟩ := eq_set_dec_last_of_singleDec hM hM' hM_eq hM'_eq
  rw [List.getElem_set]
  split_ifs with h
  · subst h; omega
  · exact le_rfl

theorem getD_eq_getElem_nat (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_eq_zero_of_ge (l : List ℕ) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem getD_le_of_singleDec {M M' : List ℕ} {v : ℕ} {R : Multiset ℕ}
    (hM : M.Pairwise (· ≥ ·)) (hM' : M'.Pairwise (· ≥ ·))
    (hM_eq : (M : Multiset ℕ) = v ::ₘ R)
    (hM'_eq : (M' : Multiset ℕ) = (v - 1) ::ₘ R) (i : ℕ) :
    M'.getD i 0 ≤ M.getD i 0 := by
  have hlen := length_eq_of_singleDec hM_eq hM'_eq
  by_cases hi : i < M.length
  · have hi' : i < M'.length := by omega
    rw [getD_eq_getElem_nat M' hi', getD_eq_getElem_nat M hi]
    exact getElem_le_of_singleDec hM hM' hM_eq hM'_eq hi hi'
  · have hi' : M'.length ≤ i := by omega
    rw [getD_eq_zero_of_ge M' hi', getD_eq_zero_of_ge M (by omega)]

theorem take_set_of_lt (l : List ℕ) {r d y : ℕ} (hrd : r < d) :
    (l.set r y).take d = (l.take d).set r y := by
  induction l generalizing r d with
  | nil => simp
  | cons a t ih =>
    cases d with
    | zero => omega
    | succ d' =>
      cases r with
      | zero => simp
      | succ r' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih (by omega)

theorem drop_set_of_lt (l : List ℕ) {r d y : ℕ} (hrd : r < d) :
    (l.set r y).drop d = l.drop d := by
  induction l generalizing r d with
  | nil => simp
  | cons a t ih =>
    cases d with
    | zero => omega
    | succ d' =>
      cases r with
      | zero => simp
      | succ r' =>
        simp only [List.set_cons_succ, List.drop_succ_cons]
        exact ih (by omega)

theorem take_set_of_ge (l : List ℕ) {r d y : ℕ} (hdr : d ≤ r) :
    (l.set r y).take d = l.take d := by
  induction l generalizing r d with
  | nil => simp
  | cons a t ih =>
    cases d with
    | zero => simp
    | succ d' =>
      cases r with
      | zero => omega
      | succ r' =>
        simp only [List.set_cons_succ, List.take_succ_cons]
        congr 1
        exact ih (by omega)

theorem drop_set_of_ge (l : List ℕ) {r d y : ℕ} (hdr : d ≤ r) :
    (l.set r y).drop d = (l.drop d).set (r - d) y := by
  induction l generalizing r d with
  | nil => simp
  | cons a t ih =>
    cases d with
    | zero => simp
    | succ d' =>
      cases r with
      | zero => omega
      | succ r' =>
        simp only [List.set_cons_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
        exact ih (by omega)

theorem phiStep_singleDec
    {M M' : List ℕ} {d v : ℕ} {R : Multiset ℕ}
    (hM : M.Pairwise (· ≥ ·)) (hM' : M'.Pairwise (· ≥ ·))
    (hd : d ≤ M.length)
    (hposM' : ∀ z ∈ M'.take d, 1 ≤ z)
    (hv : 1 ≤ v)
    (hM_eq : (M : Multiset ℕ) = v ::ₘ R)
    (hM'_eq : (M' : Multiset ℕ) = (v - 1) ::ₘ R) :
    ∃ (w : ℕ) (T : Multiset ℕ),
      1 ≤ w ∧
      (phiStep d M : Multiset ℕ) = w ::ₘ T ∧
      (phiStep d M' : Multiset ℕ) = (w - 1) ::ₘ T ∧
      ((w = v - 1 ∧ M'.drop d = M.drop d) ∨
       (w = v ∧ w ≤ M.getD d 0 ∧ v ∈ M.drop d)) := by
  obtain ⟨r, hr, hval, _, hM'_set⟩ := eq_set_dec_last_of_singleDec hM hM' hM_eq hM'_eq
  by_cases hrd : r < d
  ·
    have hr_take : r < (M.take d).length := by
      rw [List.length_take_of_le hd]; exact hrd
    have hM'_take : M'.take d = (M.take d).set r (v - 1) := by
      rw [hM'_set, take_set_of_lt M hrd]
    have hM'_drop : M'.drop d = M.drop d := by
      rw [hM'_set, drop_set_of_lt M hrd]
    have hv1 : 1 ≤ v - 1 := by
      have hmem : v - 1 ∈ M'.take d := by
        rw [hM'_take]
        have hr_len : r < ((M.take d).set r (v - 1)).length := by
          rw [List.length_set]; exact hr_take
        have hgm := List.getElem_mem hr_len
        simpa using hgm
      exact hposM' (v - 1) hmem
    have hmap_len : r < ((M.take d).map (· - 1)).length := by
      rw [List.length_map]; exact hr_take
    have hmap_val : ((M.take d).map (· - 1))[r]'hmap_len = v - 1 := by
      simp [List.getElem_take, hval]
    have hmap_set : (M'.take d).map (· - 1) =
        ((M.take d).map (· - 1)).set r ((v - 1) - 1) := by
      rw [hM'_take, List.map_set]
    have hcoe_map := coe_set_cons ((M.take d).map (· - 1)) hmap_len ((v - 1) - 1)
    rw [hmap_val, ← hmap_set] at hcoe_map
    have hmem_map : v - 1 ∈ (((M.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
      rw [Multiset.mem_coe, ← hmap_val]
      exact List.getElem_mem hmap_len
    obtain ⟨T₀, hT₀⟩ := Multiset.exists_cons_of_mem hmem_map
    have hT₀' : (((M'.take d).map (· - 1) : List ℕ) : Multiset ℕ) = ((v - 1) - 1) ::ₘ T₀ := by
      rw [hT₀, Multiset.cons_swap ((v - 1) - 1) (v - 1) T₀] at hcoe_map
      exact (Multiset.cons_inj_right (v - 1)).mp hcoe_map
    refine ⟨v - 1, T₀ + (M.drop d : Multiset ℕ), hv1, ?_, ?_, Or.inl ⟨rfl, hM'_drop⟩⟩
    · rw [coe_phiStep, ← Multiset.coe_add, hT₀, Multiset.cons_add]
    · rw [coe_phiStep, ← Multiset.coe_add, hT₀', hM'_drop, Multiset.cons_add]
  ·
    have hdr : d ≤ r := Nat.le_of_not_lt hrd
    have hM'_take : M'.take d = M.take d := by
      rw [hM'_set, take_set_of_ge M hdr]
    have hM'_drop : M'.drop d = (M.drop d).set (r - d) (v - 1) := by
      rw [hM'_set, drop_set_of_ge M hdr]
    have hr_drop : r - d < (M.drop d).length := by
      rw [List.length_drop]; omega
    have hdrop_val : (M.drop d)[r - d]'hr_drop = v := by
      rw [List.getElem_drop]
      have : d + (r - d) = r := by omega
      simp [this, hval]
    have hv_drop : v ∈ M.drop d := by
      rw [← hdrop_val]
      exact List.getElem_mem hr_drop
    have hd_lt : d < M.length := by omega
    have hv_le : v ≤ M.getD d 0 := by
      rw [getD_eq_getElem_nat M hd_lt, ← hval]
      exact getElem_ge_of_pairwise_ge hM hd_lt hr hdr
    have hcoe_drop := coe_set_cons (M.drop d) hr_drop (v - 1)
    rw [hdrop_val, ← hM'_drop] at hcoe_drop
    have hmem_drop : v ∈ (M.drop d : Multiset ℕ) := Multiset.mem_coe.mpr hv_drop
    obtain ⟨T₀, hT₀⟩ := Multiset.exists_cons_of_mem hmem_drop
    have hT₀' : (M'.drop d : Multiset ℕ) = (v - 1) ::ₘ T₀ := by
      rw [hT₀, Multiset.cons_swap (v - 1) v T₀] at hcoe_drop
      exact (Multiset.cons_inj_right v).mp hcoe_drop
    refine ⟨v, (((M.take d).map (· - 1) : List ℕ) : Multiset ℕ) + T₀, hv, ?_, ?_,
      Or.inr ⟨rfl, hv_le, hv_drop⟩⟩
    · rw [coe_phiStep, ← Multiset.coe_add, hT₀, Multiset.add_cons]
    · rw [coe_phiStep, ← Multiset.coe_add, hM'_take, hT₀', Multiset.add_cons]

end WOWII61.ResidueSeq

namespace WOWII61.ResidueSeq

open SimpleGraph

private theorem exists_cons_cons_of_getElem_ne (l : List ℕ) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    ∃ M : Multiset ℕ, (l : Multiset ℕ) = l[i] ::ₘ l[j] ::ₘ M := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        have hj' : j' < t.length := by simp at hj; omega
        have hmem : t[j'] ∈ (t : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem hj')
        obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hmem
        refine ⟨M, ?_⟩
        change a ::ₘ (t : Multiset ℕ) = a ::ₘ t[j'] ::ₘ M
        rw [hM]
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < t.length := by simp at hi; omega
        have hmem : t[i'] ∈ (t : Multiset ℕ) := Multiset.mem_coe.mpr (List.getElem_mem hi')
        obtain ⟨M, hM⟩ := Multiset.exists_cons_of_mem hmem
        refine ⟨M, ?_⟩
        change a ::ₘ (t : Multiset ℕ) = t[i'] ::ₘ a ::ₘ M
        rw [hM, Multiset.cons_swap]
      | succ j' =>
        have hi' : i' < t.length := by simp at hi; omega
        have hj' : j' < t.length := by simp at hj; omega
        obtain ⟨M, hM⟩ := ih hi' hj' (by omega)
        refine ⟨a ::ₘ M, ?_⟩
        change a ::ₘ (t : Multiset ℕ) = t[i'] ::ₘ t[j'] ::ₘ a ::ₘ M
        rw [hM, Multiset.cons_swap a t[i'], Multiset.cons_swap a t[j']]

private theorem coe_set_two (l : List ℕ) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) (u' v' : ℕ) :
    ∃ M : Multiset ℕ,
      (l : Multiset ℕ) = l[i] ::ₘ l[j] ::ₘ M ∧
      (((l.set i u').set j v' : List ℕ) : Multiset ℕ) = u' ::ₘ v' ::ₘ M := by
  obtain ⟨M, hM⟩ := exists_cons_cons_of_getElem_ne l hi hj hne
  have hmid : ((l.set i u' : List ℕ) : Multiset ℕ) = l[j] ::ₘ (u' ::ₘ M) := by
    rw [coe_set_eq_of_coe_cons hi rfl hM, Multiset.cons_swap]
  have hj' : j < (l.set i u').length := by rw [List.length_set]; exact hj
  have hval_j : (l.set i u')[j]'hj' = l[j] := by
    rw [List.getElem_set]
    simp [hne]
  have hfin : (((l.set i u').set j v' : List ℕ) : Multiset ℕ) = u' ::ₘ v' ::ₘ M := by
    rw [coe_set_eq_of_coe_cons hj' hval_j hmid, Multiset.cons_swap]
  exact ⟨M, hM, hfin⟩

private theorem coe_phiStep_split_succ {d : ℕ} {l : List ℕ} (hd : d < l.length) :
    (phiStep d l : Multiset ℕ) =
      (((l.take d).map (· - 1) : List ℕ) : Multiset ℕ) +
        (l[d] ::ₘ (l.drop (d + 1) : Multiset ℕ)) ∧
    (phiStep (d + 1) l : Multiset ℕ) =
      (((l.take d).map (· - 1) : List ℕ) : Multiset ℕ) +
        ((l[d] - 1) ::ₘ (l.drop (d + 1) : Multiset ℕ)) := by
  have hdrop : l.drop d = l[d] :: l.drop (d + 1) := by
    simp [List.cons_getElem_drop_succ (h := hd)]
  have htake : l.take (d + 1) = l.take d ++ [l[d]] :=
    List.take_succ_eq_append_getElem hd
  constructor
  · rw [coe_phiStep, hdrop, ← Multiset.coe_add]
    rfl
  · rw [coe_phiStep, htake, List.map_append, List.map_singleton, ← Multiset.coe_add,
        ← Multiset.coe_add]
    change (((l.take d).map (· - 1) : List ℕ) : Multiset ℕ) +
        ((l[d] - 1) ::ₘ (0 : Multiset ℕ)) + (l.drop (d + 1) : Multiset ℕ) = _
    rw [add_assoc, Multiset.cons_add, zero_add]

private theorem mem_phiStep_of_mem_take {d : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l.take d) :
    x - 1 ∈ phiStep d l := by
  rw [← Multiset.mem_coe, coe_phiStep, ← Multiset.coe_add, Multiset.mem_add]
  exact Or.inl (Multiset.mem_coe.mpr (List.mem_map_of_mem hx))

private theorem mem_phiStep_of_mem_drop {d : ℕ} {l : List ℕ} {x : ℕ} (hx : x ∈ l.drop d) :
    x ∈ phiStep d l := by
  rw [← Multiset.mem_coe, coe_phiStep, ← Multiset.coe_add, Multiset.mem_add]
  exact Or.inr (Multiset.mem_coe.mpr hx)

private theorem exchangeStep_caseA1 {d : ℕ} {rb ra : List ℕ}
    (hEx : ExchangeStep rb ra)
    (hd : d ≤ rb.length)
    (hpos_ra : ∀ z ∈ ra.take d, 1 ≤ z) :
    phiStep d rb = phiStep d ra ∨ ExchangeStep (phiStep d rb) (phiStep d ra) := by
  rcases hEx with ⟨hrb_pw, hra_pw, m, u, v, hvu, hv1, hrb_coe, hra_coe⟩
  have hu_mem : u ∈ rb := by
    rw [← Multiset.mem_coe, hrb_coe]
    exact Multiset.mem_cons_self u _
  obtain ⟨i, hi, hrb_i, hfirst⟩ := exists_first_idx hrb_pw hu_mem
  let mid := rb.set i (u + 1)
  have hmid_pw : mid.Pairwise (· ≥ ·) := pairwise_set_inc_first hrb_pw hi hrb_i hfirst
  have hmid_coe : (mid : Multiset ℕ) = (u + 1) ::ₘ v ::ₘ m :=
    coe_set_eq_of_coe_cons hi hrb_i hrb_coe
  have hmid_len : mid.length = rb.length := List.length_set
  have hv_mem : v ∈ mid := by
    rw [← Multiset.mem_coe, hmid_coe]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self v m)
  obtain ⟨j, hj_mid, hmid_j, hlast⟩ := exists_last_idx hmid_pw hv_mem
  have hj : j < rb.length := by omega
  have hij : i < j := by
    by_contra hji
    have hle : j ≤ i := Nat.le_of_not_lt hji
    have hi_mid : i < mid.length := by omega
    have hge : mid[i]'hi_mid ≤ mid[j]'hj_mid := getElem_ge_of_pairwise_ge hmid_pw hj_mid hi_mid hle
    have hmid_i : mid[i]'hi_mid = u + 1 := by simp [mid]
    rw [hmid_i, hmid_j] at hge
    omega
  have hrb_j : rb[j]'hj = v := by
    have hne : i ≠ j := by omega
    have : mid[j]'hj_mid = rb[j]'hj := by simp [mid, hne]
    omega
  have hra_eq : ra = mid.set j (v - 1) := by
    have hpw := pairwise_set_dec_last hmid_pw hj_mid hmid_j hlast
    have hcoe : ((mid.set j (v - 1) : List ℕ) : Multiset ℕ) = (u + 1) ::ₘ (v - 1) ::ₘ m := by
      have hmid_swap : (mid : Multiset ℕ) = v ::ₘ ((u + 1) ::ₘ m) := by
        rw [hmid_coe, Multiset.cons_swap]
      rw [coe_set_eq_of_coe_cons hj_mid hmid_j hmid_swap, Multiset.cons_swap]
    exact eq_of_coe_eq_of_pairwise hra_pw hpw (by rw [hra_coe, hcoe])

  by_cases hjd : j < d
  ·
    have hid : i < d := by omega
    have hra_take : ra.take d = ((rb.take d).set i (u + 1)).set j (v - 1) := by
      rw [hra_eq, take_set_of_lt _ hjd, take_set_of_lt _ hid]
    have hra_drop : ra.drop d = rb.drop d := by
      rw [hra_eq, drop_set_of_lt _ hjd, drop_set_of_lt _ hid]
    have hi_t : i < (rb.take d).length := by rw [List.length_take_of_le hd]; exact hid
    have hj_t : j < (rb.take d).length := by rw [List.length_take_of_le hd]; exact hjd
    have hv2 : 1 ≤ v - 1 := by
      have hj_ra : j < (ra.take d).length := by
        rw [hra_take, List.length_set, List.length_set]; exact hj_t
      have hmem : (ra.take d)[j]'hj_ra ∈ ra.take d := List.getElem_mem hj_ra
      have hval : (ra.take d)[j]'hj_ra = v - 1 := by simp [hra_take]
      rw [hval] at hmem
      exact hpos_ra (v - 1) hmem
    have hmap_eq : (ra.take d).map (· - 1) =
        (((rb.take d).map (· - 1)).set i u).set j (v - 1 - 1) := by
      rw [hra_take, List.map_set, List.map_set]
      have : (u + 1) - 1 = u := by omega
      rw [this]
    have hi_m : i < ((rb.take d).map (· - 1)).length := by rw [List.length_map]; exact hi_t
    have hj_m : j < ((rb.take d).map (· - 1)).length := by rw [List.length_map]; exact hj_t
    obtain ⟨M₀, hM₀_b, hM₀_a⟩ := coe_set_two ((rb.take d).map (· - 1)) hi_m hj_m (by omega) u (v - 1 - 1)
    have hmi : ((rb.take d).map (· - 1))[i]'hi_m = u - 1 := by simp [List.getElem_take, hrb_i]
    have hmj : ((rb.take d).map (· - 1))[j]'hj_m = v - 1 := by simp [List.getElem_take, hrb_j]
    rw [hmi, hmj] at hM₀_b
    rw [← hmap_eq] at hM₀_a
    refine Or.inr ⟨pairwise_phiStep d rb, pairwise_phiStep d ra,
      M₀ + (rb.drop d : Multiset ℕ), u - 1, v - 1, by omega, hv2, ?_, ?_⟩
    · rw [coe_phiStep, ← Multiset.coe_add, hM₀_b, Multiset.cons_add, Multiset.cons_add]
    · rw [coe_phiStep, ← Multiset.coe_add, hM₀_a, hra_drop, Multiset.cons_add, Multiset.cons_add]
      have : (u - 1) + 1 = u := by omega
      rw [this]
  · by_cases hdi : d ≤ i
    ·
      have hdj : d ≤ j := by omega
      have hra_take : ra.take d = rb.take d := by
        rw [hra_eq, take_set_of_ge _ hdj, take_set_of_ge _ hdi]
      have hra_drop : ra.drop d = ((rb.drop d).set (i - d) (u + 1)).set (j - d) (v - 1) := by
        rw [hra_eq, drop_set_of_ge _ hdj, drop_set_of_ge _ hdi]
      have hi_d : i - d < (rb.drop d).length := by rw [List.length_drop]; omega
      have hj_d : j - d < (rb.drop d).length := by rw [List.length_drop]; omega
      obtain ⟨M₀, hM₀_b, hM₀_a⟩ :=
        coe_set_two (rb.drop d) hi_d hj_d (by omega) (u + 1) (v - 1)
      have hdi_val : (rb.drop d)[i - d]'hi_d = u := by
        rw [List.getElem_drop]
        have : d + (i - d) = i := by omega
        simp [this, hrb_i]
      have hdj_val : (rb.drop d)[j - d]'hj_d = v := by
        rw [List.getElem_drop]
        have : d + (j - d) = j := by omega
        simp [this, hrb_j]
      rw [hdi_val, hdj_val] at hM₀_b
      rw [← hra_drop] at hM₀_a
      refine Or.inr ⟨pairwise_phiStep d rb, pairwise_phiStep d ra,
        (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) + M₀, u, v, hvu, hv1, ?_, ?_⟩
      · rw [coe_phiStep, ← Multiset.coe_add, hM₀_b, Multiset.add_cons, Multiset.add_cons]
      · rw [coe_phiStep, ← Multiset.coe_add, hra_take, hM₀_a, Multiset.add_cons, Multiset.add_cons]
    ·
      have hid : i < d := Nat.lt_of_not_ge hdi
      have hdj : d ≤ j := Nat.le_of_not_lt hjd
      have hra_take : ra.take d = (rb.take d).set i (u + 1) := by
        rw [hra_eq, take_set_of_ge _ hdj, take_set_of_lt _ hid]
      have hra_drop : ra.drop d = (rb.drop d).set (j - d) (v - 1) := by
        rw [hra_eq, drop_set_of_ge _ hdj, drop_set_of_lt _ hid]
      have hi_t : i < (rb.take d).length := by rw [List.length_take_of_le hd]; exact hid
      have hi_m : i < ((rb.take d).map (· - 1)).length := by rw [List.length_map]; exact hi_t
      have hmi : ((rb.take d).map (· - 1))[i]'hi_m = u - 1 := by simp [List.getElem_take, hrb_i]
      have hmem_m : u - 1 ∈ (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
        rw [Multiset.mem_coe, ← hmi]; exact List.getElem_mem hi_m
      obtain ⟨M₁, hM₁_b⟩ := Multiset.exists_cons_of_mem hmem_m
      have hM₁_a : (((ra.take d).map (· - 1) : List ℕ) : Multiset ℕ) = u ::ₘ M₁ := by
        have hmap : (ra.take d).map (· - 1) = ((rb.take d).map (· - 1)).set i u := by
          rw [hra_take, List.map_set]
          have : (u + 1) - 1 = u := by omega
          rw [this]
        rw [hmap]
        exact coe_set_eq_of_coe_cons hi_m hmi hM₁_b
      have hj_d : j - d < (rb.drop d).length := by rw [List.length_drop]; omega
      have hdj_val : (rb.drop d)[j - d]'hj_d = v := by
        rw [List.getElem_drop]
        have : d + (j - d) = j := by omega
        simp [this, hrb_j]
      have hmem_d : v ∈ (rb.drop d : Multiset ℕ) := by
        rw [Multiset.mem_coe, ← hdj_val]; exact List.getElem_mem hj_d
      obtain ⟨M₂, hM₂_b⟩ := Multiset.exists_cons_of_mem hmem_d
      have hM₂_a : (ra.drop d : Multiset ℕ) = (v - 1) ::ₘ M₂ := by
        rw [hra_drop]
        exact coe_set_eq_of_coe_cons hj_d hdj_val hM₂_b
      have hb'_coe : (phiStep d rb : Multiset ℕ) = (u - 1) ::ₘ v ::ₘ (M₁ + M₂) := by
        rw [coe_phiStep, ← Multiset.coe_add, hM₁_b, hM₂_b, Multiset.cons_add, Multiset.add_cons]
      have ha'_coe : (phiStep d ra : Multiset ℕ) = u ::ₘ (v - 1) ::ₘ (M₁ + M₂) := by
        rw [coe_phiStep, ← Multiset.coe_add, hM₁_a, hM₂_a, Multiset.cons_add, Multiset.add_cons]
      rcases Nat.eq_or_lt_of_le hvu with rfl | hlt
      · refine Or.inl (eq_of_coe_eq_of_pairwise (pairwise_phiStep d rb) (pairwise_phiStep d ra) ?_)
        rw [hb'_coe, ha'_coe, Multiset.cons_swap]
      · refine Or.inr ⟨pairwise_phiStep d rb, pairwise_phiStep d ra,
          M₁ + M₂, u - 1, v, by omega, hv1, hb'_coe, ?_⟩
        rw [ha'_coe]
        have : (u - 1) + 1 = u := by omega
        rw [this]

private theorem exchangeStep_caseA2 {d v : ℕ} {rb ra : List ℕ} {m : Multiset ℕ}
    (hb_pw : (d :: rb).Pairwise (· ≥ ·))
    (ha_pw : ((d + 1) :: ra).Pairwise (· ≥ ·))
    (hVb : IsHHValid (d :: rb))
    (hVa : IsHHValid ((d + 1) :: ra))
    (hv1 : 1 ≤ v)
    (hrb_coe : (rb : Multiset ℕ) = v ::ₘ m)
    (hra_coe : (ra : Multiset ℕ) = (v - 1) ::ₘ m) :
    SafeDoubleDec (phiStep d rb) (phiStep (d + 1) ra) := by
  have hrb_pw : rb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hb_pw).2
  have hra_pw : ra.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha_pw).2
  obtain ⟨hd_rb, hpos_rb, hVb'⟩ := (isHHValid_cons d rb).mp hVb
  obtain ⟨hd1_ra, hpos_ra, _⟩ := (isHHValid_cons (d + 1) ra).mp hVa
  have hlen_eq : ra.length = rb.length := length_eq_of_singleDec hrb_coe hra_coe
  have hd_lt : d < rb.length := by omega
  have hd_lt_ra : d < ra.length := by omega
  let b' := phiStep d rb
  let a' := phiStep (d + 1) ra
  have hb'_pw : b'.Pairwise (· ≥ ·) := pairwise_phiStep d rb
  have ha'_pw : a'.Pairwise (· ≥ ·) := pairwise_phiStep (d + 1) ra

  have hsum_rb : rb.sum = ra.sum + 1 := by
    have h1 : rb.sum = (v ::ₘ m).sum := by rw [← hrb_coe, Multiset.sum_coe]
    have h2 : ra.sum = ((v - 1) ::ₘ m).sum := by rw [← hra_coe, Multiset.sum_coe]
    simp only [Multiset.sum_cons] at h1 h2
    omega
  have hsum_b' : b'.sum + d = rb.sum := sum_phiStep hd_rb hpos_rb
  have hsum_a' : a'.sum + (d + 1) = ra.sum := sum_phiStep hd1_ra hpos_ra
  have hb'_sum_pos : 0 < b'.sum := by omega
  obtain ⟨d', rb', hb'_eq, hd'1⟩ := exists_cons_pos_of_sum_pos hb'_pw hb'_sum_pos
  rw [havelHakimiStep_cons_eq_phiStep] at hVb'
  have hVb'_cons : IsHHValid (d' :: rb') := hb'_eq ▸ hVb'
  have hd'_le_len : d' ≤ rb'.length := ((isHHValid_cons d' rb').mp hVb'_cons).1
  have hd'_lt : d' < b'.length := by rw [hb'_eq, List.length_cons]; omega

  have hd'_le_d : d' ≤ d := by
    have hd'_mem : d' ∈ b' := by rw [hb'_eq]; simp
    rw [← Multiset.mem_coe, coe_phiStep, ← Multiset.coe_add, Multiset.mem_add,
        Multiset.mem_coe, Multiset.mem_coe] at hd'_mem
    rcases hd'_mem with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
      have hz_rb : z ∈ rb := List.mem_of_mem_take hz
      have := le_head_of_pairwise_ge hb_pw hz_rb
      omega
    · have := le_head_of_pairwise_ge hb_pw (List.mem_of_mem_drop h2)
      omega

  have hthresh : rb[d]'hd_lt ≤ rb'.getD (d' - 1) 0 + 1 := by
    have hcard_ge : d' + 1 ≤ ((b' : Multiset ℕ).filter (rb[d]'hd_lt - 1 ≤ ·)).card := by
      rw [coe_phiStep, ← Multiset.coe_add, Multiset.filter_add, Multiset.card_add]
      have htake_all :
          Multiset.filter (rb[d]'hd_lt - 1 ≤ ·)
            (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) =
          (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
        rw [Multiset.filter_eq_self]
        intro z hz
        rw [Multiset.mem_coe] at hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        have hk_d : k < d := by rw [List.length_take_of_le hd_rb] at hk; exact hk
        have hkeq : (rb.take d)[k]'hk = rb[k]'(by omega) := List.getElem_take
        rw [hkeq]
        have hle := getElem_ge_of_pairwise_ge hrb_pw (by omega : k < rb.length) hd_lt (by omega)
        omega
      have hcard_take :
          (Multiset.filter (rb[d]'hd_lt - 1 ≤ ·)
            (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ)).card = d := by
        rw [htake_all, Multiset.coe_card, List.length_map, List.length_take_of_le hd_rb]
      have hdrop_pos :
          1 ≤ (Multiset.filter (rb[d]'hd_lt - 1 ≤ ·) (rb.drop d : Multiset ℕ)).card := by
        have hmem_f : rb[d]'hd_lt ∈ Multiset.filter (rb[d]'hd_lt - 1 ≤ ·) (rb.drop d : Multiset ℕ) := by
          rw [Multiset.mem_filter, Multiset.mem_coe]
          refine ⟨?_, by omega⟩
          have h0 : 0 < (rb.drop d).length := by rw [List.length_drop]; omega
          have hget : (rb.drop d)[0]'h0 = rb[d]'hd_lt := by simp [List.getElem_drop]
          rw [← hget]
          exact List.getElem_mem h0
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem_f
        rw [ht, Multiset.card_cons]
        omega
      omega
    have hle := le_getElem_of_filter_card_ge hb'_pw hd'_lt hcard_ge
    have hidx_eq : b'[d']'hd'_lt = rb'.getD (d' - 1) 0 := by
      have hd'1_lt : d' - 1 < rb'.length := by omega
      rw [getD_eq_getElem_nat rb' hd'1_lt]
      cases d' with
      | zero => omega
      | succ k =>
        simp [hb'_eq]
    rw [hidx_eq] at hle
    omega

  obtain ⟨j, hj, hrb_j, _, hra_set⟩ := eq_set_dec_last_of_singleDec hrb_pw hra_pw hrb_coe hra_coe
  obtain ⟨hb'_split, _⟩ := coe_phiStep_split_succ hd_lt
  obtain ⟨_, ha'_split⟩ := coe_phiStep_split_succ hd_lt_ra
  refine ⟨hb'_pw, ha'_pw, d', rb', hb'_eq, hd'1, hd'_le_len, ?_⟩
  by_cases hjd : j < d
  ·
    have hra_take : ra.take d = (rb.take d).set j (v - 1) := by
      rw [hra_set, take_set_of_lt rb hjd]
    have hra_d : ra[d]'hd_lt_ra = rb[d]'hd_lt := by
      simp [hra_set, Nat.ne_of_lt hjd]
    have hra_drop1 : ra.drop (d + 1) = rb.drop (d + 1) := by
      rw [hra_set, drop_set_of_lt rb (by omega)]
    have hrb_d_pos : 1 ≤ rb[d]'hd_lt := by
      have hmem : ra[d]'hd_lt_ra ∈ ra.take (d + 1) := by
        have hlen : d < (ra.take (d + 1)).length := by
          rw [List.length_take_of_le hd1_ra]; omega
        have hget : (ra.take (d + 1))[d]'hlen = ra[d]'hd_lt_ra := List.getElem_take
        rw [← hget]; exact List.getElem_mem hlen
      rw [hra_d] at hmem
      exact hpos_ra _ hmem
    have hv1_pos : 1 ≤ v - 1 := by
      have hmem : v - 1 ∈ ra.take (d + 1) := by
        have hlen : j < (ra.take (d + 1)).length := by
          rw [List.length_take_of_le hd1_ra]; omega
        have hget : (ra.take (d + 1))[j]'hlen = v - 1 := by
          rw [List.getElem_take]; simp [hra_set]
        rw [← hget]; exact List.getElem_mem hlen
      exact hpos_ra _ hmem
    have hj_t : j < (rb.take d).length := by rw [List.length_take_of_le hd_rb]; exact hjd
    have hj_m : j < ((rb.take d).map (· - 1)).length := by rw [List.length_map]; exact hj_t
    have hmj : ((rb.take d).map (· - 1))[j]'hj_m = v - 1 := by simp [List.getElem_take, hrb_j]
    have hmem_m : v - 1 ∈ (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
      rw [Multiset.mem_coe, ← hmj]; exact List.getElem_mem hj_m
    obtain ⟨M₀, hM₀_b⟩ := Multiset.exists_cons_of_mem hmem_m
    have hM₀_a : (((ra.take d).map (· - 1) : List ℕ) : Multiset ℕ) = (v - 1 - 1) ::ₘ M₀ := by
      rw [hra_take, List.map_set]
      exact coe_set_eq_of_coe_cons hj_m hmj hM₀_b
    have hb'_m : (b' : Multiset ℕ) = (v - 1) ::ₘ (rb[d]'hd_lt) ::ₘ (M₀ + (rb.drop (d + 1) : Multiset ℕ)) := by
      change (phiStep d rb : Multiset ℕ) = _
      rw [hb'_split, hM₀_b, Multiset.cons_add, Multiset.add_cons]
    have ha'_m : (a' : Multiset ℕ) =
        (v - 1 - 1) ::ₘ (rb[d]'hd_lt - 1) ::ₘ (M₀ + (rb.drop (d + 1) : Multiset ℕ)) := by
      change (phiStep (d + 1) ra : Multiset ℕ) = _
      rw [ha'_split, hM₀_a, hra_d, hra_drop1, Multiset.cons_add, Multiset.add_cons]
    refine Or.inl ?_
    by_cases hcmp : v - 1 ≤ rb[d]'hd_lt
    · refine ⟨M₀ + (rb.drop (d + 1) : Multiset ℕ), rb[d]'hd_lt, v - 1, hv1_pos, hcmp, by omega, ?_, ?_⟩
      · rw [hb'_m, Multiset.cons_swap]
      · rw [ha'_m, Multiset.cons_swap]
    · refine ⟨M₀ + (rb.drop (d + 1) : Multiset ℕ), v - 1, rb[d]'hd_lt, hrb_d_pos, by omega, hthresh,
        hb'_m, ha'_m⟩
  · by_cases hjeq : j = d
    ·
      subst hjeq
      have hra_take : ra.take j = rb.take j := by rw [hra_set, take_set_of_ge rb le_rfl]
      have hra_j : ra[j]'hd_lt_ra = v - 1 := by simp [hra_set]
      have hra_drop1 : ra.drop (j + 1) = rb.drop (j + 1) := by
        rw [hra_set, drop_set_of_lt rb (by omega)]
      have hv2 : 2 ≤ v := by
        have hmem : v - 1 ∈ ra.take (j + 1) := by
          have hlen : j < (ra.take (j + 1)).length := by
            rw [List.length_take_of_le hd1_ra]; omega
          have hget : (ra.take (j + 1))[j]'hlen = v - 1 := by
            rw [List.getElem_take]; exact hra_j
          rw [← hget]; exact List.getElem_mem hlen
        have := hpos_ra _ hmem
        omega
      refine Or.inr ⟨(((rb.take j).map (· - 1) : List ℕ) : Multiset ℕ) + (rb.drop (j + 1) : Multiset ℕ),
        v, hv2, hrb_j ▸ hthresh, ?_, ?_⟩
      · rw [hb'_split, hrb_j, Multiset.add_cons]
      · rw [ha'_split, hra_take, hra_j, hra_drop1, Multiset.add_cons]
        have : (v - 1) - 1 = v - 2 := by omega
        rw [this]
    ·
      have hdj : d < j := by omega
      have hra_take : ra.take d = rb.take d := by rw [hra_set, take_set_of_ge rb (by omega)]
      have hra_d : ra[d]'hd_lt_ra = rb[d]'hd_lt := by
        simp [hra_set, Nat.ne_of_gt hdj]
      have hra_drop1 : ra.drop (d + 1) = (rb.drop (d + 1)).set (j - (d + 1)) (v - 1) := by
        rw [hra_set, drop_set_of_ge rb (by omega)]
      have hrb_d_pos : 1 ≤ rb[d]'hd_lt := by
        have hmem : ra[d]'hd_lt_ra ∈ ra.take (d + 1) := by
          have hlen : d < (ra.take (d + 1)).length := by
            rw [List.length_take_of_le hd1_ra]; omega
          have hget : (ra.take (d + 1))[d]'hlen = ra[d]'hd_lt_ra := List.getElem_take
          rw [← hget]; exact List.getElem_mem hlen
        rw [hra_d] at hmem
        exact hpos_ra _ hmem
      have hv_le_rbd : v ≤ rb[d]'hd_lt := by
        rw [← hrb_j]
        exact getElem_ge_of_pairwise_ge hrb_pw hd_lt hj (by omega)
      have hj_d1 : j - (d + 1) < (rb.drop (d + 1)).length := by rw [List.length_drop]; omega
      have hval_j : (rb.drop (d + 1))[j - (d + 1)]'hj_d1 = v := by
        rw [List.getElem_drop]
        have : (d + 1) + (j - (d + 1)) = j := by omega
        simp [this, hrb_j]
      have hmem_d1 : v ∈ (rb.drop (d + 1) : Multiset ℕ) := by
        rw [Multiset.mem_coe, ← hval_j]; exact List.getElem_mem hj_d1
      obtain ⟨M₀, hM₀_b⟩ := Multiset.exists_cons_of_mem hmem_d1
      have hM₀_a : (ra.drop (d + 1) : Multiset ℕ) = (v - 1) ::ₘ M₀ := by
        rw [hra_drop1]
        exact coe_set_eq_of_coe_cons hj_d1 hval_j hM₀_b
      refine Or.inl ⟨(((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) + M₀,
        rb[d]'hd_lt, v, hv1, hv_le_rbd, by omega, ?_, ?_⟩
      · rw [hb'_split, hM₀_b, Multiset.add_cons, Multiset.add_cons]
      · rw [ha'_split, hra_take, hra_d, hM₀_a, Multiset.add_cons, Multiset.add_cons]

private theorem exists_replicate_append_of_le (l : List ℕ) (v : ℕ)
    (hl : l.Pairwise (· ≥ ·)) (hle : ∀ z ∈ l, z ≤ v) :
    ∃ (k : ℕ) (tail : List ℕ),
      l = List.replicate k v ++ tail ∧ tail.Pairwise (· ≥ ·) ∧ ∀ z ∈ tail, z < v := by
  induction l with
  | nil => exact ⟨0, [], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
  | cons a t ih =>
    have ⟨ha_ge, ht_pw⟩ := List.pairwise_cons.mp hl
    have ha_le : a ≤ v := hle a (by simp)
    by_cases hav : a = v
    · subst hav
      obtain ⟨k, tail, hsplit, htpw, htle⟩ := ih ht_pw (fun z hz => hle z (by simp [hz]))
      exact ⟨k + 1, tail, by simp [List.replicate_succ, hsplit], htpw, htle⟩
    · refine ⟨0, a :: t, rfl, hl, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := ha_ge z hzt; omega

private theorem safeDoubleDec_caseB1a {d : ℕ} {rb ra : List ℕ}
    (hrb_pw : rb.Pairwise (· ≥ ·))
    (hra_pw : ra.Pairwise (· ≥ ·))
    (hd2 : 2 ≤ d) (hd_rb : d ≤ rb.length)
    (hrb_le : ∀ z ∈ rb, z ≤ d - 1)
    (hsafe : d ≤ rb.getD (d - 1) 0 + 1)
    (hra_coe : (d - 1) ::ₘ (ra : Multiset ℕ) = (d - 2) ::ₘ (rb : Multiset ℕ)) :
    phiStep d rb = phiStep (d - 1) ra := by
  have hd1_lt : d - 1 < rb.length := by omega
  have hrb_d1 : rb[d - 1]'hd1_lt = d - 1 := by
    rw [getD_eq_getElem_nat rb hd1_lt] at hsafe
    have hle := hrb_le _ (List.getElem_mem hd1_lt)
    omega
  have htake_rb : rb.take d = List.replicate d (d - 1) := by
    apply List.ext_getElem
    · rw [List.length_take_of_le hd_rb, List.length_replicate]
    · intro k hk1 hk2
      rw [List.length_take_of_le hd_rb] at hk1
      rw [List.getElem_take, List.getElem_replicate]
      have hge := getElem_ge_of_pairwise_ge hrb_pw (by omega : k < rb.length) hd1_lt (by omega)
      have hle := hrb_le _ (List.getElem_mem (by omega : k < rb.length))
      omega

  obtain ⟨k, tail, hdrop_split, htail_pw, htail_lt⟩ :=
    exists_replicate_append_of_le (rb.drop d) (d - 1) hrb_pw.drop
      (fun z hz => hrb_le z (List.mem_of_mem_drop hz))
  have hrb_decomp : rb = List.replicate (d + k) (d - 1) ++ tail := by
    rw [← List.take_append_drop d rb, htake_rb, hdrop_split, ← List.append_assoc,
        ← List.replicate_add]
  have htail_le : ∀ z ∈ tail, z ≤ d - 2 := fun z hz => by
    have := htail_lt z hz; omega

  have hra_exact : ra = List.replicate (d - 1 + k) (d - 1) ++ ((d - 2) :: tail) := by
    have hpw_rhs : (List.replicate (d - 1 + k) (d - 1) ++ ((d - 2) :: tail)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ?_, ?_⟩
      · rw [List.pairwise_cons]
        exact ⟨fun z hz => htail_le z hz, htail_pw⟩
      · intro x hx y hy
        have hx' : x = d - 1 := List.eq_of_mem_replicate hx
        subst hx'
        rcases List.mem_cons.mp hy with rfl | hz
        · omega
        · have := htail_le y hz; omega
    have hcoe_rhs :
        (d - 1) ::ₘ ((List.replicate (d - 1 + k) (d - 1) ++ ((d - 2) :: tail) : List ℕ) : Multiset ℕ) =
          (d - 2) ::ₘ (rb : Multiset ℕ) := by
      rw [hrb_decomp]
      have hdk : d + k = (d - 1 + k) + 1 := by omega
      rw [hdk, List.replicate_succ]
      simp only [← Multiset.coe_add]
      change (d - 1) ::ₘ ((List.replicate (d - 1 + k) (d - 1) : List ℕ) : Multiset ℕ) +
          ((d - 2) ::ₘ (tail : Multiset ℕ)) =
        (d - 2) ::ₘ (((d - 1) ::ₘ ((List.replicate (d - 1 + k) (d - 1) : List ℕ) : Multiset ℕ)) +
          (tail : Multiset ℕ))
      rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_swap]
    have hcoe_eq : (ra : Multiset ℕ) =
        ((List.replicate (d - 1 + k) (d - 1) ++ ((d - 2) :: tail) : List ℕ) : Multiset ℕ) :=
      (Multiset.cons_inj_right (d - 1)).mp (hra_coe.trans hcoe_rhs.symm)
    exact eq_of_coe_eq_of_pairwise hra_pw hpw_rhs hcoe_eq

  apply eq_of_coe_eq_of_pairwise (pairwise_phiStep d rb) (pairwise_phiStep (d - 1) ra)
  rw [coe_phiStep, coe_phiStep]
  have hrb_drop_eq : rb.drop d = List.replicate k (d - 1) ++ tail := hdrop_split
  have hra_take : ra.take (d - 1) = List.replicate (d - 1) (d - 1) := by
    rw [hra_exact, List.replicate_add, List.append_assoc, List.take_left' (by simp)]
  have hra_drop : ra.drop (d - 1) = List.replicate k (d - 1) ++ ((d - 2) :: tail) := by
    rw [hra_exact, List.replicate_add, List.append_assoc, List.drop_left' (by simp)]
  rw [htake_rb, hrb_drop_eq, hra_take, hra_drop]
  simp only [List.map_replicate, ← Multiset.coe_add]
  have hd_succ : d = (d - 1) + 1 := by omega
  conv_lhs => rw [hd_succ, List.replicate_succ]
  have hsub : d - 1 - 1 = d - 2 := by omega
  rw [hsub]
  change ((d - 2) ::ₘ ((List.replicate (d - 1) (d - 2) : List ℕ) : Multiset ℕ)) +
      (((List.replicate k (d - 1) : List ℕ) : Multiset ℕ) + (tail : Multiset ℕ)) =
    ((List.replicate (d - 1) (d - 2) : List ℕ) : Multiset ℕ) +
      (((List.replicate k (d - 1) : List ℕ) : Multiset ℕ) + ((d - 2) ::ₘ (tail : Multiset ℕ)))
  rw [Multiset.cons_add, Multiset.add_cons, Multiset.add_cons]

private theorem safeDoubleDec_caseB1b {d y : ℕ} {rb ra : List ℕ} {m : Multiset ℕ}
    (hrb_pw : rb.Pairwise (· ≥ ·))
    (hra_pw : ra.Pairwise (· ≥ ·))
    (hd2 : 2 ≤ d) (hd_rb : d ≤ rb.length)
    (hy1 : 1 ≤ y) (hsafe : y ≤ rb.getD (d - 1) 0 + 1)
    (hpos_ra : ∀ z ∈ ra.take (d - 1), 1 ≤ z)
    (hrb_coe : (rb : Multiset ℕ) = y ::ₘ m)
    (hra_coe : (ra : Multiset ℕ) = (y - 1) ::ₘ m) :
    phiStep d rb = phiStep (d - 1) ra ∨ ExchangeStep (phiStep d rb) (phiStep (d - 1) ra) := by
  have hd0 : d - 1 < rb.length := by omega
  have hlen : ra.length = rb.length := length_eq_of_singleDec hrb_coe hra_coe
  have hd0_ra : d - 1 < ra.length := by omega
  obtain ⟨q, hq, hrb_q, hlast, hra_set⟩ := eq_set_dec_last_of_singleDec hrb_pw hra_pw hrb_coe hra_coe
  have hdd : (d - 1) + 1 = d := by omega
  obtain ⟨_, hb'_split⟩ := coe_phiStep_split_succ hd0
  obtain ⟨ha'_split, _⟩ := coe_phiStep_split_succ hd0_ra
  rw [hdd] at hb'_split ha'_split
  by_cases hq_eq : q = d - 1
  ·
    subst hq_eq
    refine Or.inl (eq_of_coe_eq_of_pairwise (pairwise_phiStep d rb) (pairwise_phiStep (d - 1) ra) ?_)
    have hra_take : ra.take (d - 1) = rb.take (d - 1) := by
      rw [hra_set, take_set_of_ge rb le_rfl]
    have hra_q : ra[d - 1]'hd0_ra = y - 1 := by simp [hra_set]
    have hra_drop : ra.drop d = rb.drop d := by rw [hra_set, drop_set_of_lt rb (by omega)]
    rw [hb'_split, ha'_split, hra_take, hra_q, hra_drop, hrb_q]
  · by_cases hqd : d - 1 < q
    ·
      have hra_take : ra.take (d - 1) = rb.take (d - 1) := by
        rw [hra_set, take_set_of_ge rb (by omega)]
      have hra_d0 : ra[d - 1]'hd0_ra = rb[d - 1]'hd0 := by
        simp [hra_set, Nat.ne_of_gt hqd]
      have hra_drop : ra.drop d = (rb.drop d).set (q - d) (y - 1) := by
        rw [hra_set, drop_set_of_ge rb (by omega)]
      have hq_d : q - d < (rb.drop d).length := by rw [List.length_drop]; omega
      have hval_q : (rb.drop d)[q - d]'hq_d = y := by
        rw [List.getElem_drop]
        have : d + (q - d) = q := by omega
        simp [this, hrb_q]
      have hmem_d : y ∈ (rb.drop d : Multiset ℕ) := by
        rw [Multiset.mem_coe, ← hval_q]; exact List.getElem_mem hq_d
      obtain ⟨M₀, hM₀_b⟩ := Multiset.exists_cons_of_mem hmem_d
      have hM₀_a : (ra.drop d : Multiset ℕ) = (y - 1) ::ₘ M₀ := by
        rw [hra_drop]
        exact coe_set_eq_of_coe_cons hq_d hval_q hM₀_b
      have hb'_m : (phiStep d rb : Multiset ℕ) =
          (rb[d - 1]'hd0 - 1) ::ₘ y ::ₘ
            ((((rb.take (d - 1)).map (· - 1) : List ℕ) : Multiset ℕ) + M₀) := by
        rw [hb'_split, hM₀_b, Multiset.add_cons, Multiset.add_cons]
      have ha'_m : (phiStep (d - 1) ra : Multiset ℕ) =
          (rb[d - 1]'hd0) ::ₘ (y - 1) ::ₘ
            ((((rb.take (d - 1)).map (· - 1) : List ℕ) : Multiset ℕ) + M₀) := by
        rw [ha'_split, hra_take, hra_d0, hM₀_a, Multiset.add_cons, Multiset.add_cons]
      have hy_le : y ≤ rb[d - 1]'hd0 := by
        rw [← hrb_q]
        exact getElem_ge_of_pairwise_ge hrb_pw hd0 hq (by omega)
      rcases Nat.eq_or_lt_of_le hy_le with heq | hlt
      · refine Or.inl (eq_of_coe_eq_of_pairwise (pairwise_phiStep d rb)
            (pairwise_phiStep (d - 1) ra) ?_)
        rw [hb'_m, ha'_m, heq, Multiset.cons_swap]
      · refine Or.inr ⟨pairwise_phiStep d rb, pairwise_phiStep (d - 1) ra,
          (((rb.take (d - 1)).map (· - 1) : List ℕ) : Multiset ℕ) + M₀,
          rb[d - 1]'hd0 - 1, y, by omega, hy1, hb'_m, ?_⟩
        rw [ha'_m]
        have : (rb[d - 1]'hd0 - 1) + 1 = rb[d - 1]'hd0 := by omega
        rw [this]
    ·
      have hq_lt : q < d - 1 := by omega
      have hrb_d0_lt : rb[d - 1]'hd0 < y := hlast (d - 1) hq_lt hd0
      rw [getD_eq_getElem_nat rb hd0] at hsafe
      have hrb_d0_eq : rb[d - 1]'hd0 = y - 1 := by omega
      have hra_take : ra.take (d - 1) = (rb.take (d - 1)).set q (y - 1) := by
        rw [hra_set, take_set_of_lt rb hq_lt]
      have hra_d0 : ra[d - 1]'hd0_ra = y - 1 := by
        simp [hra_set, Nat.ne_of_lt hq_lt, hrb_d0_eq]
      have hra_drop : ra.drop d = rb.drop d := by
        rw [hra_set, drop_set_of_lt rb (by omega)]
      have hq_t : q < (rb.take (d - 1)).length := by
        rw [List.length_take_of_le (by omega)]; exact hq_lt
      have hq_m : q < ((rb.take (d - 1)).map (· - 1)).length := by rw [List.length_map]; exact hq_t
      have hmq : ((rb.take (d - 1)).map (· - 1))[q]'hq_m = y - 1 := by
        simp [List.getElem_take, hrb_q]
      have hmem_m : y - 1 ∈ (((rb.take (d - 1)).map (· - 1) : List ℕ) : Multiset ℕ) := by
        rw [Multiset.mem_coe, ← hmq]; exact List.getElem_mem hq_m
      obtain ⟨M₀, hM₀_b⟩ := Multiset.exists_cons_of_mem hmem_m
      have hM₀_a : (((ra.take (d - 1)).map (· - 1) : List ℕ) : Multiset ℕ) = (y - 1 - 1) ::ₘ M₀ := by
        rw [hra_take, List.map_set]
        exact coe_set_eq_of_coe_cons hq_m hmq hM₀_b
      have _ := hpos_ra
      refine Or.inl (eq_of_coe_eq_of_pairwise (pairwise_phiStep d rb)
          (pairwise_phiStep (d - 1) ra) ?_)
      rw [hb'_split, ha'_split, hM₀_b, hM₀_a, hrb_d0_eq, hra_d0, hra_drop]
      rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.add_cons,
          Multiset.cons_swap]

private theorem safeDoubleDec_caseB2 {d : ℕ} {rb ra : List ℕ}
    (hb_pw : (d :: rb).Pairwise (· ≥ ·))
    (ha_pw : (d :: ra).Pairwise (· ≥ ·))
    (hVb : IsHHValid (d :: rb))
    (hVa : IsHHValid (d :: ra))
    (hd1 : 1 ≤ d)
    (hdec :
      (∃ (m : Multiset ℕ) (x y : ℕ),
          1 ≤ y ∧ y ≤ x ∧ y ≤ rb.getD (d - 1) 0 + 1 ∧
          (rb : Multiset ℕ) = x ::ₘ y ::ₘ m ∧
          (ra : Multiset ℕ) = (x - 1) ::ₘ (y - 1) ::ₘ m) ∨
      (∃ (m : Multiset ℕ) (x : ℕ),
          2 ≤ x ∧ x ≤ rb.getD (d - 1) 0 + 1 ∧
          (rb : Multiset ℕ) = x ::ₘ m ∧
          (ra : Multiset ℕ) = (x - 2) ::ₘ m)) :
    SafeDoubleDec (phiStep d rb) (phiStep d ra) := by
  have hrb_pw : rb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hb_pw).2
  have hra_pw : ra.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha_pw).2
  obtain ⟨hd_rb, hpos_rb, hVb'⟩ := (isHHValid_cons d rb).mp hVb
  obtain ⟨hd_ra, hpos_ra, _⟩ := (isHHValid_cons d ra).mp hVa
  have hd1_lt : d - 1 < rb.length := by omega
  let b' := phiStep d rb
  let a' := phiStep d ra
  have hb'_pw : b'.Pairwise (· ≥ ·) := pairwise_phiStep d rb
  have ha'_pw : a'.Pairwise (· ≥ ·) := pairwise_phiStep d ra

  have hsum_diff : rb.sum = ra.sum + 2 := by
    rcases hdec with ⟨m, x, y, hy1, hyx, _, hrb_m, hra_m⟩ | ⟨m, x, hx2, _, hrb_m, hra_m⟩
    · have h1 : rb.sum = (x ::ₘ y ::ₘ m).sum := by rw [← hrb_m, Multiset.sum_coe]
      have h2 : ra.sum = ((x - 1) ::ₘ (y - 1) ::ₘ m).sum := by rw [← hra_m, Multiset.sum_coe]
      simp only [Multiset.sum_cons] at h1 h2; omega
    · have h1 : rb.sum = (x ::ₘ m).sum := by rw [← hrb_m, Multiset.sum_coe]
      have h2 : ra.sum = ((x - 2) ::ₘ m).sum := by rw [← hra_m, Multiset.sum_coe]
      simp only [Multiset.sum_cons] at h1 h2; omega
  have hsum_b' : b'.sum + d = rb.sum := sum_phiStep hd_rb hpos_rb
  have hsum_a' : a'.sum + d = ra.sum := sum_phiStep hd_ra hpos_ra
  have hb'_sum_pos : 0 < b'.sum := by omega
  obtain ⟨d', rb', hb'_eq, hd'1⟩ := exists_cons_pos_of_sum_pos hb'_pw hb'_sum_pos
  rw [havelHakimiStep_cons_eq_phiStep] at hVb'
  have hVb'_cons : IsHHValid (d' :: rb') := hb'_eq ▸ hVb'
  have hd'_le_len : d' ≤ rb'.length := ((isHHValid_cons d' rb').mp hVb'_cons).1
  have hd'_lt : d' < b'.length := by rw [hb'_eq, List.length_cons]; omega

  have hd'_le_d : d' ≤ d := by
    have hd'_mem : d' ∈ b' := by rw [hb'_eq]; simp
    rw [← Multiset.mem_coe, coe_phiStep, ← Multiset.coe_add, Multiset.mem_add,
        Multiset.mem_coe, Multiset.mem_coe] at hd'_mem
    rcases hd'_mem with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
      have := le_head_of_pairwise_ge hb_pw (List.mem_of_mem_take hz)
      omega
    · exact le_head_of_pairwise_ge hb_pw (List.mem_of_mem_drop h2)

  have hthresh : rb[d - 1]'hd1_lt ≤ rb'.getD (d' - 1) 0 + 1 := by
    have htake_all :
        Multiset.filter (rb[d - 1]'hd1_lt - 1 ≤ ·)
          (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) =
        (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ) := by
      rw [Multiset.filter_eq_self]
      intro z hz
      rw [Multiset.mem_coe] at hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      have hk_d : k < d := by rw [List.length_take_of_le hd_rb] at hk; exact hk
      have hkeq : (rb.take d)[k]'hk = rb[k]'(by omega) := List.getElem_take
      rw [hkeq]
      have hle := getElem_ge_of_pairwise_ge hrb_pw (by omega : k < rb.length) hd1_lt (by omega)
      omega
    have hcard_take :
        (Multiset.filter (rb[d - 1]'hd1_lt - 1 ≤ ·)
          (((rb.take d).map (· - 1) : List ℕ) : Multiset ℕ)).card = d := by
      rw [htake_all, Multiset.coe_card, List.length_map, List.length_take_of_le hd_rb]
    have hcard_ge : d' + 1 ≤ ((b' : Multiset ℕ).filter (rb[d - 1]'hd1_lt - 1 ≤ ·)).card := by
      rw [coe_phiStep, ← Multiset.coe_add, Multiset.filter_add, Multiset.card_add, hcard_take]
      rcases Nat.eq_or_lt_of_le hd'_le_d with heq | hlt
      ·
        have hd_in_drop : d ∈ rb.drop d := by
          have hd_mem : d ∈ b' := by rw [hb'_eq, heq]; simp
          rw [← Multiset.mem_coe, coe_phiStep, ← Multiset.coe_add, Multiset.mem_add,
              Multiset.mem_coe, Multiset.mem_coe] at hd_mem
          rcases hd_mem with h1 | h2
          · obtain ⟨z, hz, hz_eq⟩ := List.mem_map.mp h1
            have := le_head_of_pairwise_ge hb_pw (List.mem_of_mem_take hz)
            omega
          · exact h2
        have hdrop_pos :
            1 ≤ (Multiset.filter (rb[d - 1]'hd1_lt - 1 ≤ ·) (rb.drop d : Multiset ℕ)).card := by
          have hmem_f : d ∈ Multiset.filter (rb[d - 1]'hd1_lt - 1 ≤ ·) (rb.drop d : Multiset ℕ) := by
            rw [Multiset.mem_filter, Multiset.mem_coe]
            refine ⟨hd_in_drop, ?_⟩
            have := le_head_of_pairwise_ge hb_pw (List.getElem_mem hd1_lt)
            omega
          obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem_f
          rw [ht, Multiset.card_cons]
          omega
        omega
      · omega
    have hle := le_getElem_of_filter_card_ge hb'_pw hd'_lt hcard_ge
    have hidx_eq : b'[d']'hd'_lt = rb'.getD (d' - 1) 0 := by
      have hd'1_lt : d' - 1 < rb'.length := by omega
      rw [getD_eq_getElem_nat rb' hd'1_lt]
      cases d' with
      | zero => omega
      | succ k => simp [hb'_eq]
    rw [hidx_eq] at hle
    omega

  have htwo_steps :
      ∃ (M_mid : List ℕ) (x v₂ : ℕ) (R₁ R₂ : Multiset ℕ),
        M_mid.Pairwise (· ≥ ·) ∧
        1 ≤ x ∧ 1 ≤ v₂ ∧
        v₂ ≤ rb[d - 1]'hd1_lt + 1 ∧
        (rb : Multiset ℕ) = x ::ₘ R₁ ∧
        (M_mid : Multiset ℕ) = (x - 1) ::ₘ R₁ ∧
        (M_mid : Multiset ℕ) = v₂ ::ₘ R₂ ∧
        (ra : Multiset ℕ) = (v₂ - 1) ::ₘ R₂ ∧
        (x ≤ rb[d - 1]'hd1_lt + 1 ∨ v₂ ∈ rb) := by
    rcases hdec with ⟨m, x, y, hy1, hyx, hysafe, hrb_m, hra_m⟩ | ⟨m, x, hx2, hxsafe, hrb_m, hra_m⟩
    · rw [getD_eq_getElem_nat rb hd1_lt] at hysafe
      let M_mid := ((x - 1) ::ₘ y ::ₘ m).sort (· ≥ ·)
      have hmid_pw : M_mid.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
      have hmid_coe : (M_mid : Multiset ℕ) = (x - 1) ::ₘ y ::ₘ m := Multiset.sort_eq _ _
      refine ⟨M_mid, x, y, y ::ₘ m, (x - 1) ::ₘ m, hmid_pw, by omega, hy1, hysafe,
        hrb_m, hmid_coe, ?_, ?_, Or.inr ?_⟩
      · rw [hmid_coe, Multiset.cons_swap]
      · rw [hra_m, Multiset.cons_swap]
      · rw [← Multiset.mem_coe, hrb_m]
        exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self y m)
    · rw [getD_eq_getElem_nat rb hd1_lt] at hxsafe
      let M_mid := ((x - 1) ::ₘ m).sort (· ≥ ·)
      have hmid_pw : M_mid.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
      have hmid_coe : (M_mid : Multiset ℕ) = (x - 1) ::ₘ m := Multiset.sort_eq _ _
      refine ⟨M_mid, x, x - 1, m, m, hmid_pw, by omega, by omega, by omega,
        hrb_m, hmid_coe, hmid_coe, ?_, Or.inl hxsafe⟩
      rw [hra_m]
      have : (x - 1) - 1 = x - 2 := by omega
      rw [this]
  obtain ⟨M_mid, x, v₂, R₁, R₂, hmid_pw, hx1, hv2_1, hv2_safe,
          hrb_R1, hmid_R1, hmid_R2, hra_R2, hx_or_v2⟩ := htwo_steps
  have hmid_len : M_mid.length = rb.length := length_eq_of_singleDec hrb_R1 hmid_R1
  have hpos_mid : ∀ z ∈ M_mid.take d, 1 ≤ z := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    have hkd : k < d := by rw [List.length_take_of_le (by omega)] at hk; exact hk
    have hkeq : (M_mid.take d)[k]'hk = M_mid[k]'(by omega) := List.getElem_take
    rw [hkeq]
    have hle := getElem_le_of_singleDec hmid_pw hra_pw hmid_R2 hra_R2
      (by omega : k < M_mid.length) (by omega : k < ra.length)
    have hra_k_mem : ra[k]'(by omega) ∈ ra.take d := by
      have hk_t : k < (ra.take d).length := by rw [List.length_take_of_le hd_ra]; exact hkd
      have heq : (ra.take d)[k]'hk_t = ra[k]'(by omega) := List.getElem_take
      rw [← heq]; exact List.getElem_mem hk_t
    have := hpos_ra _ hra_k_mem
    omega

  obtain ⟨w₁, T₁, hw₁_pos, hb'_T1, hmid'_T1, hw₁_info⟩ :=
    phiStep_singleDec hrb_pw hmid_pw hd_rb hpos_mid hx1 hrb_R1 hmid_R1
  obtain ⟨w₂, T₂, hw₂_pos, hmid'_T2, ha'_T2, hw₂_info⟩ :=
    phiStep_singleDec hmid_pw hra_pw (by omega) hpos_ra hv2_1 hmid_R2 hra_R2

  have hw₂_le_rbd1 : w₂ ≤ rb[d - 1]'hd1_lt := by
    rcases hw₂_info with ⟨rfl, _⟩ | ⟨_, hw₂_getD, _⟩
    · omega
    · have hgetD_le : M_mid.getD d 0 ≤ rb.getD d 0 :=
        getD_le_of_singleDec hrb_pw hmid_pw hrb_R1 hmid_R1 d
      have hrb_d_le : rb.getD d 0 ≤ rb[d - 1]'hd1_lt := by
        by_cases hd_lt : d < rb.length
        · rw [getD_eq_getElem_nat rb hd_lt]
          exact getElem_ge_of_pairwise_ge hrb_pw hd1_lt hd_lt (by omega)
        · rw [getD_eq_zero_of_ge rb (Nat.le_of_not_lt hd_lt)]
          exact Nat.zero_le _
      omega
  refine ⟨hb'_pw, ha'_pw, d', rb', hb'_eq, hd'1, hd'_le_len, ?_⟩

  by_cases hw2_in : w₂ ∈ T₁
  ·
    obtain ⟨T₃, hT₃⟩ := Multiset.exists_cons_of_mem hw2_in
    have hT2_eq : T₂ = (w₁ - 1) ::ₘ T₃ := by
      have hEq : (w₁ - 1) ::ₘ T₁ = w₂ ::ₘ T₂ := hmid'_T1.symm.trans hmid'_T2
      rw [hT₃, Multiset.cons_swap] at hEq
      exact ((Multiset.cons_inj_right w₂).mp hEq).symm
    have hb'_m : (b' : Multiset ℕ) = w₁ ::ₘ w₂ ::ₘ T₃ := by
      change (phiStep d rb : Multiset ℕ) = _; rw [hb'_T1, hT₃]
    have ha'_m : (a' : Multiset ℕ) = (w₁ - 1) ::ₘ (w₂ - 1) ::ₘ T₃ := by
      change (phiStep d ra : Multiset ℕ) = _
      rw [ha'_T2, hT2_eq, Multiset.cons_swap]
    refine Or.inl ?_
    by_cases hcmp : w₂ ≤ w₁
    · exact ⟨T₃, w₁, w₂, hw₂_pos, hcmp, by omega, hb'_m, ha'_m⟩
    · refine ⟨T₃, w₂, w₁, hw₁_pos, by omega, by omega, ?_, ?_⟩
      · rw [hb'_m, Multiset.cons_swap]
      · rw [ha'_m, Multiset.cons_swap]
  ·
    have hw2_mem_mid : w₂ ∈ (w₁ - 1) ::ₘ T₁ := by
      rw [← hmid'_T1, hmid'_T2]
      exact Multiset.mem_cons_self w₂ T₂
    have hw2_eq : w₂ = w₁ - 1 := by
      rcases Multiset.mem_cons.mp hw2_mem_mid with h | h
      · exact h
      · exact absurd h hw2_in
    have hT2_eq : T₂ = T₁ := by
      have hEq : (w₁ - 1) ::ₘ T₁ = w₂ ::ₘ T₂ := hmid'_T1.symm.trans hmid'_T2
      rw [hw2_eq] at hEq
      exact ((Multiset.cons_inj_right (w₁ - 1)).mp hEq).symm
    have hw₁_ge2 : 2 ≤ w₁ := by omega

    have hw₁_le_rbd1 : w₁ ≤ rb[d - 1]'hd1_lt := by
      by_contra hgt
      have hw₁_eq : w₁ = rb[d - 1]'hd1_lt + 1 := by omega
      have hw₂_eq_rb : w₂ = rb[d - 1]'hd1_lt := by omega
      have hnotmem_b' : rb[d - 1]'hd1_lt ∉ b' := by
        intro hmem
        rw [← Multiset.mem_coe] at hmem
        change rb[d - 1]'hd1_lt ∈ (phiStep d rb : Multiset ℕ) at hmem
        rw [hb'_T1, Multiset.mem_cons] at hmem
        rcases hmem with heq | hmem_T1
        · omega
        · exact hw2_in (hw₂_eq_rb ▸ hmem_T1)

      have hstep1 : w₁ = x - 1 ∧ M_mid.drop d = rb.drop d := by
        rcases hw₁_info with h1 | ⟨_, hw₁_le_d, _⟩
        · exact h1
        · have hrb_d_le : rb.getD d 0 ≤ rb[d - 1]'hd1_lt := by
            by_cases hd_lt : d < rb.length
            · rw [getD_eq_getElem_nat rb hd_lt]
              exact getElem_ge_of_pairwise_ge hrb_pw hd1_lt hd_lt (by omega)
            · rw [getD_eq_zero_of_ge rb (Nat.le_of_not_lt hd_lt)]
              exact Nat.zero_le _
          omega
      have hx_eq : x = rb[d - 1]'hd1_lt + 2 := by omega
      have hv2_in_rb : v₂ ∈ rb := by
        rcases hx_or_v2 with hx_le | hv2_mem
        · omega
        · exact hv2_mem

      rcases hw₂_info with ⟨hw₂_v2, _⟩ | ⟨hw₂_v2, _, hv2_drop⟩
      ·
        have hv2_eq : v₂ = rb[d - 1]'hd1_lt + 1 := by omega
        obtain ⟨k, hk, hrb_k⟩ := List.getElem_of_mem hv2_in_rb
        have hkd : k < d := by
          by_contra hge
          have hle := getElem_ge_of_pairwise_ge hrb_pw hd1_lt hk (by omega)
          omega
        have hk_t : k < (rb.take d).length := by rw [List.length_take_of_le hd_rb]; exact hkd
        have hv2_take : v₂ ∈ rb.take d := by
          have heq : (rb.take d)[k]'hk_t = v₂ := by rw [List.getElem_take]; exact hrb_k
          rw [← heq]; exact List.getElem_mem hk_t
        have hmem_b' : v₂ - 1 ∈ b' := mem_phiStep_of_mem_take hv2_take
        have : v₂ - 1 = rb[d - 1]'hd1_lt := by omega
        exact hnotmem_b' (this ▸ hmem_b')
      ·
        rw [hstep1.2] at hv2_drop
        have hmem_b' : v₂ ∈ b' := mem_phiStep_of_mem_drop hv2_drop
        have : v₂ = rb[d - 1]'hd1_lt := by omega
        exact hnotmem_b' (this ▸ hmem_b')
    refine Or.inr ⟨T₁, w₁, hw₁_ge2, by omega, hb'_T1, ?_⟩
    rw [ha'_T2, hT2_eq, hw2_eq]
    have : (w₁ - 1) - 1 = w₁ - 2 := by omega
    rw [this]

private theorem residueAux_monotone_aux (n : ℕ) :
    (∀ b a : List ℕ, b.length = n → ExchangeStep b a → IsHHValid b → IsHHValid a →
      SimpleGraph.residueAux b ≤ SimpleGraph.residueAux a) ∧
    (∀ b a : List ℕ, b.length = n → SafeDoubleDec b a → IsHHValid b → IsHHValid a →
      SimpleGraph.residueAux b ≤ SimpleGraph.residueAux a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    constructor
    ·
      intro b a hlen hEx hVb hVa
      rcases hEx with ⟨hb_pw, ha_pw, m, u, v, hvu, hv1, hb_coe, ha_coe⟩
      cases b with
      | nil =>
        have : u ∈ ([] : List ℕ) := by
          rw [← Multiset.mem_coe, hb_coe]; exact Multiset.mem_cons_self u _
        cases this
      | cons d rb =>
        have hu_mem : u ∈ d :: rb := by
          rw [← Multiset.mem_coe, hb_coe]; exact Multiset.mem_cons_self u _
        have hu_le_d : u ≤ d := by
          rcases List.mem_cons.mp hu_mem with rfl | hmem
          · exact le_rfl
          · exact le_head_of_pairwise_ge hb_pw hmem
        have hd1 : 1 ≤ d := by omega
        rcases Nat.eq_or_lt_of_le hu_le_d with rfl | hu_lt_d
        ·
          have hrb_coe : (rb : Multiset ℕ) = v ::ₘ m :=
            (Multiset.cons_inj_right u).mp hb_coe
          have hmax_a : ∀ z ∈ (v - 1) ::ₘ m, z ≤ u + 1 := by
            intro z hz
            rcases Multiset.mem_cons.mp hz with rfl | hzm
            · omega
            · have hz_rb : z ∈ rb := by
                rw [← Multiset.mem_coe, hrb_coe]; exact Multiset.mem_cons_of_mem hzm
              have := le_head_of_pairwise_ge hb_pw hz_rb
              omega
          obtain ⟨ra, rfl, _, hra_coe⟩ := head_eq_of_coe_cons_of_max ha_pw ha_coe hmax_a
          rw [residueAux_cons_pos hd1, residueAux_cons_pos (by omega),
              havelHakimiStep_cons_eq_phiStep, havelHakimiStep_cons_eq_phiStep]
          have hSafe := exchangeStep_caseA2 hb_pw ha_pw hVb hVa hv1 hrb_coe hra_coe
          have hVb' : IsHHValid (phiStep u rb) := by
            rw [← havelHakimiStep_cons_eq_phiStep]; exact isHHValid_havelHakimiStep hVb
          have hVa' : IsHHValid (phiStep (u + 1) ra) := by
            rw [← havelHakimiStep_cons_eq_phiStep]; exact isHHValid_havelHakimiStep hVa
          have hlen' : (phiStep u rb).length < n := by
            rw [length_phiStep]; simp at hlen; omega
          exact (ih _ hlen').2 _ _ rfl hSafe hVb' hVa'
        ·
          have hd_in_m : d ∈ m := by
            have hd_mem : d ∈ u ::ₘ v ::ₘ m := by
              rw [← hb_coe, Multiset.mem_coe]; simp
            rcases Multiset.mem_cons.mp hd_mem with h1 | h2
            · omega
            · rcases Multiset.mem_cons.mp h2 with h3 | h4
              · omega
              · exact h4
          obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hd_in_m
          have hrb_coe : (rb : Multiset ℕ) = u ::ₘ v ::ₘ m' := by
            have : d ::ₘ (rb : Multiset ℕ) = d ::ₘ u ::ₘ v ::ₘ m' := by
              change ((d :: rb : List ℕ) : Multiset ℕ) = _
              rw [hb_coe, Multiset.cons_swap v d m', Multiset.cons_swap u d (v ::ₘ m')]
            exact (Multiset.cons_inj_right d).mp this
          have ha_coe' : (a : Multiset ℕ) = d ::ₘ (u + 1) ::ₘ (v - 1) ::ₘ m' := by
            rw [ha_coe, Multiset.cons_swap (v - 1) d m', Multiset.cons_swap (u + 1) d ((v - 1) ::ₘ m')]
          have hmax_a : ∀ z ∈ (u + 1) ::ₘ (v - 1) ::ₘ m', z ≤ d := by
            intro z hz
            rcases Multiset.mem_cons.mp hz with rfl | hz'
            · omega
            · rcases Multiset.mem_cons.mp hz' with rfl | hzm'
              · omega
              · have hz_rb : z ∈ rb := by
                  rw [← Multiset.mem_coe, hrb_coe]
                  exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hzm')
                exact le_head_of_pairwise_ge hb_pw hz_rb
          obtain ⟨ra, rfl, hra_pw, hra_coe⟩ := head_eq_of_coe_cons_of_max ha_pw ha_coe' hmax_a
          have hrb_pw : rb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hb_pw).2
          obtain ⟨hd_rb, _, hVb'⟩ := (isHHValid_cons d rb).mp hVb
          obtain ⟨_, hpos_ra, hVa'⟩ := (isHHValid_cons d ra).mp hVa
          rw [residueAux_cons_pos hd1, residueAux_cons_pos hd1,
              havelHakimiStep_cons_eq_phiStep, havelHakimiStep_cons_eq_phiStep]
          rw [havelHakimiStep_cons_eq_phiStep] at hVb' hVa'
          have hEx_r : ExchangeStep rb ra :=
            ⟨hrb_pw, hra_pw, m', u, v, hvu, hv1, hrb_coe, hra_coe⟩
          rcases exchangeStep_caseA1 hEx_r hd_rb hpos_ra with heq | hEx'
          · rw [heq]
          · have hlen' : (phiStep d rb).length < n := by
              rw [length_phiStep]; simp at hlen; omega
            exact (ih _ hlen').1 _ _ rfl hEx' hVb' hVa'
    ·
      intro b a hlen hSafe hVb hVa
      rcases hSafe with ⟨hb_pw, ha_pw, d, rb, rfl, hd1, hd_rb, hdec⟩
      cases a with
      | nil =>
        have hlen_ab : (d :: rb).length = ([] : List ℕ).length := by
          rcases hdec with ⟨m, x, y, _, _, _, hbm, ham⟩ | ⟨m, x, _, _, hbm, ham⟩
          · have hc1 : (d :: rb).length = (x ::ₘ y ::ₘ m).card := by rw [← Multiset.coe_card, hbm]
            have hc2 : ([] : List ℕ).length = ((x - 1) ::ₘ (y - 1) ::ₘ m).card := by
              rw [← Multiset.coe_card, ham]
            simp only [Multiset.card_cons] at hc1 hc2; omega
          · have hc1 : (d :: rb).length = (x ::ₘ m).card := by rw [← Multiset.coe_card, hbm]
            have hc2 : ([] : List ℕ).length = ((x - 2) ::ₘ m).card := by
              rw [← Multiset.coe_card, ham]
            simp only [Multiset.card_cons] at hc1 hc2; omega
        simp at hlen_ab
      | cons d_a ra =>
        have hlen_eq : (d_a :: ra).length = (d :: rb).length := by
          rcases hdec with ⟨m, x, y, _, _, _, hbm, ham⟩ | ⟨m, x, _, _, hbm, ham⟩
          · have hc1 : (d :: rb).length = (x ::ₘ y ::ₘ m).card := by rw [← Multiset.coe_card, hbm]
            have hc2 : (d_a :: ra).length = ((x - 1) ::ₘ (y - 1) ::ₘ m).card := by
              rw [← Multiset.coe_card, ham]
            simp only [Multiset.card_cons] at hc1 hc2; omega
          · have hc1 : (d :: rb).length = (x ::ₘ m).card := by rw [← Multiset.coe_card, hbm]
            have hc2 : (d_a :: ra).length = ((x - 2) ::ₘ m).card := by
              rw [← Multiset.coe_card, ham]
            simp only [Multiset.card_cons] at hc1 hc2; omega
        cases d_a with
        | zero =>

          rw [residueAux_cons_pos hd1, residueAux_cons_zero]
          have hle := residueAux_le_length (SimpleGraph.havelHakimiStep (d :: rb))
          rw [SimpleGraph.havelHakimiStep_length_cons] at hle
          simp only [List.length_cons] at hlen_eq
          omega
        | succ k =>
          let da := k + 1
          change SimpleGraph.residueAux (d :: rb) ≤ SimpleGraph.residueAux (da :: ra)
          have hda1 : 1 ≤ da := by omega

          have hda_le_d : da ≤ d := by
            have hda_in : da ∈ (da :: ra : Multiset ℕ) := by rw [Multiset.mem_coe]; simp
            have hle_b : ∀ z ∈ (d :: rb : Multiset ℕ), z ≤ d := by
              intro z hz
              rw [Multiset.mem_coe] at hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact le_rfl
              · exact le_head_of_pairwise_ge hb_pw hmem
            rcases hdec with ⟨m, x, y, _, _, _, hbm, ham⟩ | ⟨m, x, _, _, hbm, ham⟩
            · rw [ham] at hda_in
              rcases Multiset.mem_cons.mp hda_in with h1 | h2
              · have := hle_b x (hbm ▸ Multiset.mem_cons_self x _); omega
              · rcases Multiset.mem_cons.mp h2 with h2' | h3
                · have := hle_b y (hbm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self y _)); omega
                · exact hle_b da (hbm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h3))
            · rw [ham] at hda_in
              rcases Multiset.mem_cons.mp hda_in with h1 | h2
              · have := hle_b x (hbm ▸ Multiset.mem_cons_self x _); omega
              · exact hle_b da (hbm ▸ Multiset.mem_cons_of_mem h2)

          have hda_ge : d - 1 ≤ da := by
            by_contra hlt
            have hda_le_d2 : da + 2 ≤ d := by omega
            have hle_a : ∀ z ∈ (da :: ra : Multiset ℕ), z ≤ da := by
              intro z hz
              rw [Multiset.mem_coe] at hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact le_rfl
              · exact le_head_of_pairwise_ge ha_pw hmem
            have hd_in_b : d ∈ (d :: rb : Multiset ℕ) := by rw [Multiset.mem_coe]; simp
            rcases hdec with ⟨m, x, y, _, _, _, hbm, ham⟩ | ⟨m, x, _, hxsafe, hbm, ham⟩
            · rw [hbm] at hd_in_b
              rcases Multiset.mem_cons.mp hd_in_b with rfl | h2
              · have := hle_a (d - 1) (ham ▸ Multiset.mem_cons_self _ _); omega
              · rcases Multiset.mem_cons.mp h2 with rfl | h3
                · have := hle_a (d - 1) (ham ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
                  omega
                · have := hle_a d (ham ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h3))
                  omega
            · rw [hbm] at hd_in_b
              rcases Multiset.mem_cons.mp hd_in_b with rfl | h2
              · have hrb_m : (rb : Multiset ℕ) = m := (Multiset.cons_inj_right d).mp hbm
                have hd1_lt : d - 1 < rb.length := by omega
                have hrb_d1_le : rb[d - 1]'hd1_lt ≤ da := by
                  have hmem_m : rb[d - 1]'hd1_lt ∈ m := by
                    rw [← hrb_m, Multiset.mem_coe]; exact List.getElem_mem hd1_lt
                  exact hle_a _ (ham ▸ Multiset.mem_cons_of_mem hmem_m)
                rw [getD_eq_getElem_nat rb hd1_lt] at hxsafe
                omega
              · have := hle_a d (ham ▸ Multiset.mem_cons_of_mem h2)
                omega

          rw [residueAux_cons_pos hd1, residueAux_cons_pos hda1,
              havelHakimiStep_cons_eq_phiStep, havelHakimiStep_cons_eq_phiStep]
          have hVb' : IsHHValid (phiStep d rb) := by
            rw [← havelHakimiStep_cons_eq_phiStep]; exact isHHValid_havelHakimiStep hVb
          have hVa' : IsHHValid (phiStep da ra) := by
            rw [← havelHakimiStep_cons_eq_phiStep]; exact isHHValid_havelHakimiStep hVa
          have hlen' : (phiStep d rb).length < n := by
            rw [length_phiStep]; simp at hlen; omega
          rcases Nat.eq_or_lt_of_le hda_le_d with rfl | hda_lt_d
          ·
            have hdec_r :
                (∃ (m : Multiset ℕ) (x y : ℕ),
                    1 ≤ y ∧ y ≤ x ∧ y ≤ rb.getD (da - 1) 0 + 1 ∧
                    (rb : Multiset ℕ) = x ::ₘ y ::ₘ m ∧
                    (ra : Multiset ℕ) = (x - 1) ::ₘ (y - 1) ::ₘ m) ∨
                (∃ (m : Multiset ℕ) (x : ℕ),
                    2 ≤ x ∧ x ≤ rb.getD (da - 1) 0 + 1 ∧
                    (rb : Multiset ℕ) = x ::ₘ m ∧
                    (ra : Multiset ℕ) = (x - 2) ::ₘ m) := by
              have hda_in_a : da ∈ (da :: ra : Multiset ℕ) := by rw [Multiset.mem_coe]; simp
              have hle_b : ∀ z ∈ (da :: rb : Multiset ℕ), z ≤ da := by
                intro z hz
                rw [Multiset.mem_coe] at hz
                rcases List.mem_cons.mp hz with rfl | hmem
                · exact le_rfl
                · exact le_head_of_pairwise_ge hb_pw hmem
              rcases hdec with ⟨m, x, y, hy1, hyx, hysafe, hbm, ham⟩ | ⟨m, x, hx2, hxsafe, hbm, ham⟩
              · have hx_le := hle_b x (hbm ▸ Multiset.mem_cons_self x _)
                have hy_le := hle_b y (hbm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self y _))
                have hda_in_m : da ∈ m := by
                  rw [ham] at hda_in_a
                  rcases Multiset.mem_cons.mp hda_in_a with h1 | h2
                  · omega
                  · rcases Multiset.mem_cons.mp h2 with h3 | h4
                    · omega
                    · exact h4
                obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hda_in_m
                refine Or.inl ⟨m', x, y, hy1, hyx, hysafe, ?_, ?_⟩
                · have : da ::ₘ (rb : Multiset ℕ) = da ::ₘ x ::ₘ y ::ₘ m' := by
                    change ((da :: rb : List ℕ) : Multiset ℕ) = _
                    rw [hbm, Multiset.cons_swap y da m', Multiset.cons_swap x da (y ::ₘ m')]
                  exact (Multiset.cons_inj_right da).mp this
                · have : da ::ₘ (ra : Multiset ℕ) = da ::ₘ (x - 1) ::ₘ (y - 1) ::ₘ m' := by
                    change (((k + 1) :: ra : List ℕ) : Multiset ℕ) = _
                    rw [ham, Multiset.cons_swap (y - 1) da m',
                        Multiset.cons_swap (x - 1) da ((y - 1) ::ₘ m')]
                  exact (Multiset.cons_inj_right da).mp this
              · have hx_le := hle_b x (hbm ▸ Multiset.mem_cons_self x _)
                have hda_in_m : da ∈ m := by
                  rw [ham] at hda_in_a
                  rcases Multiset.mem_cons.mp hda_in_a with h1 | h2
                  · omega
                  · exact h2
                obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hda_in_m
                refine Or.inr ⟨m', x, hx2, hxsafe, ?_, ?_⟩
                · have : da ::ₘ (rb : Multiset ℕ) = da ::ₘ x ::ₘ m' := by
                    change ((da :: rb : List ℕ) : Multiset ℕ) = _
                    rw [hbm, Multiset.cons_swap x da m']
                  exact (Multiset.cons_inj_right da).mp this
                · have : da ::ₘ (ra : Multiset ℕ) = da ::ₘ (x - 2) ::ₘ m' := by
                    change (((k + 1) :: ra : List ℕ) : Multiset ℕ) = _
                    rw [ham, Multiset.cons_swap (x - 2) da m']
                  exact (Multiset.cons_inj_right da).mp this
            have hSafe' := safeDoubleDec_caseB2 hb_pw ha_pw hVb hVa hd1 hdec_r
            exact (ih _ hlen').2 _ _ rfl hSafe' hVb' hVa'
          ·
            have hda_eq : da = d - 1 := by omega
            have hd2 : 2 ≤ d := by omega
            have hrb_pw : rb.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hb_pw).2
            have hra_pw : ra.Pairwise (· ≥ ·) := (List.pairwise_cons.mp ha_pw).2
            have hd_notin_a : d ∉ (da :: ra : Multiset ℕ) := by
              intro hmem
              rw [Multiset.mem_coe] at hmem
              rcases List.mem_cons.mp hmem with h1 | h2
              · omega
              · have := le_head_of_pairwise_ge ha_pw h2; omega
            have hd_in_b : d ∈ (d :: rb : Multiset ℕ) := by rw [Multiset.mem_coe]; simp
            rcases hdec with ⟨m, x, y, hy1, hyx, hysafe, hbm, ham⟩ | ⟨m, x, hx2, hxsafe, hbm, ham⟩
            ·
              have hd_notin_m : d ∉ m := fun hm =>
                hd_notin_a (ham ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hm))
              have hx_eq_d : x = d := by
                have hle_x : x ≤ d := by
                  have hmem : x ∈ d :: rb := by
                    rw [← Multiset.mem_coe, hbm]; exact Multiset.mem_cons_self x _
                  rcases List.mem_cons.mp hmem with rfl | h
                  · exact le_rfl
                  · exact le_head_of_pairwise_ge hb_pw h
                rw [hbm] at hd_in_b
                rcases Multiset.mem_cons.mp hd_in_b with h1 | h2
                · exact h1.symm
                · rcases Multiset.mem_cons.mp h2 with h3 | h4
                  · omega
                  · exact absurd h4 hd_notin_m
              subst hx_eq_d
              have hrb_coe : (rb : Multiset ℕ) = y ::ₘ m := (Multiset.cons_inj_right x).mp hbm
              have hra_coe : (ra : Multiset ℕ) = (y - 1) ::ₘ m := by
                have h1 : da ::ₘ (ra : Multiset ℕ) = (x - 1) ::ₘ (y - 1) ::ₘ m := ham
                rw [hda_eq] at h1
                exact (Multiset.cons_inj_right (x - 1)).mp h1
              have hpos_ra : ∀ z ∈ ra.take (x - 1), 1 ≤ z := by
                have := ((isHHValid_cons da ra).mp hVa).2.1
                rwa [hda_eq] at this
              rw [hda_eq] at hVa' ⊢
              rcases safeDoubleDec_caseB1b hrb_pw hra_pw hd2 hd_rb hy1 hysafe hpos_ra
                  hrb_coe hra_coe with heq | hEx'
              · rw [heq]
              · exact (ih _ hlen').1 _ _ rfl hEx' hVb' hVa'
            ·
              have hd_notin_m : d ∉ m := fun hm =>
                hd_notin_a (ham ▸ Multiset.mem_cons_of_mem hm)
              have hx_eq_d : x = d := by
                rw [hbm] at hd_in_b
                rcases Multiset.mem_cons.mp hd_in_b with h1 | h2
                · exact h1.symm
                · exact absurd h2 hd_notin_m
              subst hx_eq_d
              have hrb_coe : (rb : Multiset ℕ) = m := (Multiset.cons_inj_right x).mp hbm
              have hra_coe : (x - 1) ::ₘ (ra : Multiset ℕ) = (x - 2) ::ₘ (rb : Multiset ℕ) := by
                rw [hrb_coe, ← hda_eq]; exact ham
              have hrb_le : ∀ z ∈ rb, z ≤ x - 1 := by
                intro z hz
                have hz_m : z ∈ m := by rwa [← hrb_coe, Multiset.mem_coe]
                have hz_a : z ∈ da :: ra := by
                  rw [← Multiset.mem_coe, ham]; exact Multiset.mem_cons_of_mem hz_m
                rcases List.mem_cons.mp hz_a with rfl | h
                · omega
                · have := le_head_of_pairwise_ge ha_pw h; omega
              rw [hda_eq]
              rw [safeDoubleDec_caseB1a hrb_pw hra_pw hd2 hd_rb hrb_le hxsafe hra_coe]

theorem residueAux_le_of_exchangeStep {s₁ s₂ : List ℕ}
    (hEx : ExchangeStep s₁ s₂) (h₁ : IsHHValid s₁) (h₂ : IsHHValid s₂) :
    SimpleGraph.residueAux s₁ ≤ SimpleGraph.residueAux s₂ :=
  (residueAux_monotone_aux s₁.length).1 s₁ s₂ rfl hEx h₁ h₂

theorem residueAux_le_of_safeDoubleDec {b a : List ℕ}
    (hSafe : SafeDoubleDec b a) (hb : IsHHValid b) (ha : IsHHValid a) :
    SimpleGraph.residueAux b ≤ SimpleGraph.residueAux a :=
  (residueAux_monotone_aux b.length).2 b a rfl hSafe hb ha

theorem residueAux_le_of_hhValid_exchangeChain {s₁ s₂ : List ℕ}
    (hChain : Relation.ReflTransGen
      (fun a b => ExchangeStep a b ∧ IsHHValid a ∧ IsHHValid b) s₁ s₂) :
    SimpleGraph.residueAux s₁ ≤ SimpleGraph.residueAux s₂ := by
  induction hChain with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    exact ih.trans (residueAux_le_of_exchangeStep hstep.1 hstep.2.1 hstep.2.2)

theorem residueAux_le_of_leaf_edge_dec {b a : List ℕ}
    (hb_sorted : b.Pairwise (· ≥ ·)) (ha_sorted : a.Pairwise (· ≥ ·))
    (hb : IsHHValid b) (ha : IsHHValid a)
    {m : Multiset ℕ} {x : ℕ} (hx : 1 ≤ x)
    (hbm : (b : Multiset ℕ) = x ::ₘ 1 ::ₘ m)
    (ham : (a : Multiset ℕ) = (x - 1) ::ₘ 0 ::ₘ m) :
    SimpleGraph.residueAux b ≤ SimpleGraph.residueAux a := by
  cases b with
  | nil =>
    have : x ∈ ([] : List ℕ) := by
      rw [← Multiset.mem_coe, hbm]; exact Multiset.mem_cons_self x _
    cases this
  | cons d rb =>
    have hx_mem : x ∈ d :: rb := by
      rw [← Multiset.mem_coe, hbm]; exact Multiset.mem_cons_self x _
    have hx_le : x ≤ d := by
      rcases List.mem_cons.mp hx_mem with rfl | hmem
      · exact le_rfl
      · exact le_head_of_pairwise_ge hb_sorted hmem
    have hd_rb : d ≤ rb.length := ((isHHValid_cons d rb).mp hb).1
    refine residueAux_le_of_safeDoubleDec
      ⟨hb_sorted, ha_sorted, d, rb, rfl, by omega, hd_rb,
        Or.inl ⟨m, x, 1, le_rfl, hx, by omega, hbm, ?_⟩⟩ hb ha
    simpa using ham

theorem residueAux_append_zero {s : List ℕ}
    (hs : s.Pairwise (· ≥ ·)) (hV : IsHHValid s) :
    SimpleGraph.residueAux (s ++ [0]) = SimpleGraph.residueAux s + 1 := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases s with
    | nil =>
      simp [residueAux_nil, residueAux_cons_zero]
    | cons d rest =>
      cases d with
      | zero =>
        simp [residueAux_cons_zero]
        omega
      | succ k =>
        obtain ⟨hd_rest, _, hV'⟩ := (isHHValid_cons (k + 1) rest).mp hV
        rw [List.cons_append, residueAux_cons_pos (by omega), residueAux_cons_pos (by omega),
            havelHakimiStep_cons_eq_phiStep, havelHakimiStep_cons_eq_phiStep]
        have hstep_eq : phiStep (k + 1) (rest ++ [0]) = phiStep (k + 1) rest ++ [0] := by
          have hpw_rhs : (phiStep (k + 1) rest ++ [0]).Pairwise (· ≥ ·) := by
            rw [List.pairwise_append]
            exact ⟨pairwise_phiStep (k + 1) rest, List.pairwise_singleton _ _,
              fun x _ y hy => by simp at hy; subst hy; exact Nat.zero_le x⟩
          apply eq_of_coe_eq_of_pairwise (pairwise_phiStep (k + 1) (rest ++ [0])) hpw_rhs
          rw [coe_phiStep, ← Multiset.coe_add, ← Multiset.coe_add, coe_phiStep, ← Multiset.coe_add,
              List.take_append_of_le_length hd_rest, List.drop_append_of_le_length hd_rest,
              ← Multiset.coe_add, add_assoc]
        rw [hstep_eq]
        rw [havelHakimiStep_cons_eq_phiStep] at hV'
        have hlen' : (phiStep (k + 1) rest).length < n := by
          rw [length_phiStep]; simp at hn; omega
        exact ih _ hlen' (pairwise_phiStep (k + 1) rest) hV' rfl

end WOWII61.ResidueSeq

namespace WOWII61

private theorem seqValid_of_graphValid (s : List ℕ) (h : ResidueGraph.IsHHValid s) :
    ResidueSeq.IsHHValid s := by
  cases s with
  | nil => exact ResidueSeq.isHHValid_nil.mpr trivial
  | cons d rest =>
    obtain ⟨hsize, hpos, hnext⟩ := (ResidueGraph.isHHValid_cons d rest).mp h
    exact (ResidueSeq.isHHValid_cons d rest).mpr
      ⟨hsize, hpos, seqValid_of_graphValid _ hnext⟩
termination_by s.length
decreasing_by
  subst s
  simp [SimpleGraph.havelHakimiStep_length_cons]

theorem maxDegreeDeletion_of_exchange
    (mono : ∀ {a b : List ℕ}, ResidueSeq.ExchangeStep a b →
      ResidueSeq.IsHHValid a → ResidueSeq.IsHHValid b →
      SimpleGraph.residueAux a ≤ SimpleGraph.residueAux b) :
    PackingBound.MaxDegDeletionResiduePremise :=
  ResidueGraph.maxDegDeletionResiduePremise_of_exchangeStep fun a b hab ha hb =>
    mono hab (seqValid_of_graphValid a ha) (seqValid_of_graphValid b hb)

end WOWII61

namespace WOWII61

theorem positiveMaximumDeletion : PackingBound.MaxDegDeletionResiduePremise :=
  maxDegreeDeletion_of_exchange ResidueSeq.residueAux_le_of_exchangeStep

theorem inducedMatchingResidue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (M : PackingForest.InducedMatching G k) :
    SimpleGraph.residue G ≤ max (G.induce { u : V | u ∉ M.A }).indepNum
      (G.induce { u : V | u ∉ M.B }).indepNum :=
  MatchingResidue.imr_of_maxDegDeletion G M positiveMaximumDeletion

theorem natForestBound {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    SimpleGraph.residue G + (G.diam + 2) / 3 ≤ G.largestInducedForestSize :=
  MatchingResidue.wowii61_of_maxDegDeletion G h positiveMaximumDeletion

theorem realForestBound {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    (SimpleGraph.residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (G.largestInducedForestSize : ℝ) :=
  realBoundOfMaxDegreeDeletion positiveMaximumDeletion G h

end WOWII61

public theorem solution : type_of% @_root_.WrittenOnTheWallII.GraphConjecture61.conjecture61 := by
  intro α _ _ _ G _ h
  exact WOWII61.realForestBound G h
