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
import Blackdrome.Statements.WOWII_448b

open WrittenOnTheWallII.GraphConjecture448b SimpleGraph

lemma pc_le : (⊤ : SimpleGraph (Fin 4)).pathCoverNumber ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨{Finset.univ}, rfl, ?_, ?_, ?_⟩
  · simp
  · intro x _; simp
  · intro s hs
    simp only [Finset.mem_singleton] at hs
    subst hs
    let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
      .cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
          (.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 3) .nil))
    refine ⟨0, 3, p, ?_, ?_⟩
    · simp [p]
    · decide +revert

lemma ti : (⊤ : SimpleGraph (Fin 4)).IsTwoIndependent {0, 1} := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> decide

lemma a2_ge : 2 ≤ (⊤ : SimpleGraph (Fin 4)).alphaTwo := by
  classical
  unfold alphaTwo
  refine le_trans ?_ (Finset.le_sup (f := Finset.card) (b := ({0, 1} : Finset (Fin 4))) ?_)
  · decide
  · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ti

theorem solution : ¬ (type_of% @_root_.WrittenOnTheWallII.GraphConjecture448b.conjecture448b) := by
  intro h
  have := @h (Fin 4) _ _ ⊤ _ (by decide) (by simp)
  simp only at this
  have h1 := pc_le
  have h2 := a2_ge
  have h5 : ∀ v w : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v ≤ (⊤ : SimpleGraph (Fin 4)).degree w := by decide
  have h6 : ∀ v w : Fin 4, ¬ ((⊤ : SimpleGraph (Fin 4)).Adj v w ∧ (⊤ : SimpleGraph (Fin 4)).degree w = 1) := by decide
  simp only [h5, h6, implies_true, Finset.filter_true, Finset.sdiff_self, Finset.card_empty, exists_false, Finset.filter_false] at this
  have h4 : (internalEdges (⊤ : SimpleGraph (Fin 4)) (WrittenOnTheWallII.GraphConjecture430a.setNeighborhood ⊤ ∅)).card = 0 := by decide
  rw [h4] at this
  omega
