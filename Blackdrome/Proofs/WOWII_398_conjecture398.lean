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
import Blackdrome.Statements.WOWII_398

open SimpleGraph WrittenOnTheWallII.GraphConjecture430a

def g5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun i j => i.val + 1 = j.val)

instance g5dec : DecidableRel g5.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))

lemma g5_conn : g5.Connected := by
  have h : ∀ i : Fin 5, g5.Reachable 0 i := by
    have a01 : g5.Adj 0 1 := by decide
    have a12 : g5.Adj 1 2 := by decide
    have a23 : g5.Adj 2 3 := by decide
    have a34 : g5.Adj 3 4 := by decide
    intro i
    fin_cases i
    · exact Reachable.refl _
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
    · exact (a01.reachable.trans a12.reachable).trans a23.reachable
    · exact ((a01.reachable.trans a12.reachable).trans a23.reachable).trans a34.reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

lemma g5_P : Finset.univ.filter (fun v => g5.degree v = 1) = ({0, 4} : Finset (Fin 5)) := by
  decide

lemma g5_NP : setNeighborhood g5 {0, 4} = ({1, 3} : Finset (Fin 5)) := by
  decide

lemma g5_NNP : setNeighborhood g5 {1, 3} = ({0, 2, 4} : Finset (Fin 5)) := by
  decide

lemma g5_int : (internalEdges g5 (Finset.univ \ {0, 2, 4})).card = 0 := by
  rw [Finset.card_eq_zero, internalEdges, Finset.filter_eq_empty_iff]
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [Sym2.toFinset_mk_eq]
    revert he
    revert a b
    decide

lemma g5_t2 : (Finset.univ.filter (fun v =>
          ((Finset.univ \ ({1, 3} : Finset (Fin 5))).filter (fun u => g5.Adj v u)).card = 1)).card = 0 := by
  decide

lemma g5_t3 : ∑ v ∈ ({0, 4} : Finset (Fin 5)),
    ((Finset.univ \ ({0, 4} : Finset (Fin 5))).filter (fun u => g5.Adj v u)).card = 2 := by
  decide

lemma g5_dom : ∀ D : Finset (Fin 5),
    (∀ v, v ∉ D → 2 ≤ (D.filter (fun u => g5.Adj v u)).card) → 3 ≤ D.card := by
  decide

theorem solution : ¬ (type_of% @_root_.WrittenOnTheWallII.GraphConjecture398.conjecture398) := by
  intro h
  have := h g5 g5_conn (by decide)
  simp only [g5_P, g5_NP, g5_NNP, g5_int, g5_t2, g5_t3] at this
  obtain ⟨D, hD, hc⟩ := this
  have := g5_dom D hD
  omega
