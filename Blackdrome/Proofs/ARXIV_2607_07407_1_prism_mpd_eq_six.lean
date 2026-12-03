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
import Blackdrome.Statements.ARXIV_2607_07407_1

open SimpleGraph Arxiv.«2607.07407»

namespace BdHelp

def idx (v : Fin 8 × Fin 2) : Fin 16 := ⟨2 * v.1.val + v.2.val, by omega⟩

def col (v : Fin 8 × Fin 2) : Fin 5 := (![3, 0, 3, 0, 1, 3, 3, 3, 1, 3, 1, 1, 3, 2, 4, 3] : Fin 16 → Fin 5) (idx v)

def tab (v : Fin 8 × Fin 2) : Fin 5 → ℕ :=
  (![![1, 2, 3, 0, 1], ![0, 3, 2, 1, 2], ![1, 1, 4, 0, 2], ![0, 2, 3, 1, 3], ![2, 0, 5, 1, 3], ![1, 1, 4, 0, 4], ![3, 1, 4, 0, 4], ![2, 2, 3, 0, 5], ![4, 0, 3, 1, 3], ![3, 1, 2, 0, 4], ![4, 0, 2, 1, 2], ![3, 0, 1, 1, 3], ![3, 1, 1, 0, 1], ![2, 1, 0, 1, 2], ![2, 2, 2, 1, 0], ![1, 2, 1, 0, 1]] : Fin 16 → Fin 5 → ℕ) (idx v)

def D (u v : Fin 8 × Fin 2) : ℕ :=
  min ((u.1.val + 8 - v.1.val) % 8) ((v.1.val + 8 - u.1.val) % 8) + (if u.2 = v.2 then 0 else 1)

instance : DecidableRel (prism 8).Adj := fun u v => by
  unfold prism
  rw [boxProd_adj, cycleGraph_adj, top_adj]
  infer_instance

lemma D_self : ∀ u, D u u = 0 := by decide
lemma D_zero : ∀ u v, D u v = 0 → u = v := by decide
lemma D_lip : ∀ u w v, (prism 8).Adj u w → D u v ≤ D w v + 1 := by decide
lemma D_step : ∀ u v, u ≠ v → ∃ w, (prism 8).Adj u w ∧ D w v + 1 = D u v := by decide

lemma exists_walk (v : Fin 8 × Fin 2) :
    ∀ n u, D u v = n → ∃ p : (prism 8).Walk u v, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro u h
    obtain rfl := D_zero u v h
    exact ⟨Walk.nil, rfl⟩
  | succ n ih =>
    intro u h
    have hne : u ≠ v := by
      rintro rfl
      rw [D_self] at h
      omega
    obtain ⟨w, hw, hd⟩ := D_step u v hne
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨Walk.cons hw p, by simp [hp]⟩

lemma D_le_length {u v : Fin 8 × Fin 2} (p : (prism 8).Walk u v) : D u v ≤ p.length := by
  induction p with
  | nil => simp [D_self]
  | @cons a b c h p ih =>
    have := D_lip a b c h
    simp only [Walk.length_cons]
    omega

lemma dist_eq (u v : Fin 8 × Fin 2) : (prism 8).dist u v = D u v := by
  obtain ⟨p, hp⟩ := exists_walk v _ u rfl
  apply le_antisymm
  · exact hp ▸ dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact hq ▸ D_le_length q

lemma tab_ex : ∀ v i, ∃ x, col x = i ∧ D v x = tab v i := by decide
lemma tab_le : ∀ v i x, col x = i → tab v i ≤ D v x := by decide

lemma partDist_eq (v : Fin 8 × Fin 2) (i : Fin 5) : partDist (prism 8) col v i = tab v i := by
  unfold partDist
  apply le_antisymm
  · obtain ⟨x, hx, h⟩ := tab_ex v i
    exact Nat.sInf_le ⟨x, hx, by rw [dist_eq, h]⟩
  · obtain ⟨x, hx, h⟩ := tab_ex v i
    refine le_csInf ⟨_, x, hx, rfl⟩ ?_
    rintro n ⟨y, hy, rfl⟩
    rw [dist_eq]
    exact tab_le v i y hy

lemma col_surj : Function.Surjective col := by
  unfold Function.Surjective; decide

lemma tab_inj : ∀ u v : Fin 8 × Fin 2,
    (Finset.univ : Finset (Fin 5)).val.map (tab u) = (Finset.univ : Finset (Fin 5)).val.map (tab v) → u = v := by
  decide

lemma resolving : IsResolvingMultisetPartition (prism 8) col := by
  refine ⟨col_surj, fun u v h => tab_inj u v ?_⟩
  have key : ∀ w, mpRep (prism 8) col w = (Finset.univ : Finset (Fin 5)).val.map (tab w) := by
    intro w
    unfold mpRep
    exact Multiset.map_congr rfl fun i _ => partDist_eq w i
  rwa [key, key] at h

end BdHelp

theorem solution : ¬ (type_of% @_root_.Arxiv.«2607.07407».prism_mpd_eq_six) := by
  intro h
  have h6 := h 8 le_rfl
  have h5 : mpd (prism 8) ≤ 5 := Nat.sInf_le ⟨BdHelp.col, BdHelp.resolving⟩
  omega
