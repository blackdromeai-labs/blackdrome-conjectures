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
import Blackdrome.Statements.WOWII_432a

open SimpleGraph in
theorem solution : ¬ (type_of% @_root_.WrittenOnTheWallII.GraphConjecture432a.conjecture432a) := by
  intro h
  have key := @h (Fin 4) _ _ (⊤ : SimpleGraph (Fin 4)) (fun a b => inferInstanceAs (Decidable (a ≠ b))) (by simp) (by simp) 0
  have hdist : ∀ w : Fin 4, w ≠ 0 → (⊤ : SimpleGraph (Fin 4)).dist 0 w = 1 := by
    intro w hw
    rw [SimpleGraph.dist_eq_one_iff_adj]; simpa using hw.symm
  have hE : (⊤ : SimpleGraph (Fin 4)).distEven 0 = 1 := by
    unfold SimpleGraph.distEven
    have : (Finset.univ.filter fun w : Fin 4 => Even ((⊤ : SimpleGraph (Fin 4)).dist 0 w)) = {0} := by
      ext w
      by_cases hw : w = 0
      · subst hw; simp
      · simp [hw, hdist w hw]
    rw [this]; simp
  have hann : (⊤ : SimpleGraph (Fin 4)).annihilationNumber ≤ 2 := by
    unfold SimpleGraph.annihilationNumber
    decide
  have hi : 1 ≤ (⊤ : SimpleGraph (Fin 4)).indepDominationNumber := by
    have hne : {n | ∃ D : Finset (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsNIndepDominatingSet n D}.Nonempty :=
      ⟨1, {0}, by
        refine ⟨?_, ?_, by simp⟩
        · simp [SimpleGraph.IsIndepSet]
        · intro v
          by_cases hv : v = 0
          · left; simp [hv]
          · right; exact ⟨0, by simp, by simpa using hv⟩⟩
    obtain ⟨D, hD⟩ := Nat.sInf_mem hne
    have hc := hD.card_eq
    rcases Nat.eq_zero_or_pos (sInf {n | ∃ D : Finset (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsNIndepDominatingSet n D}) with h0 | h0
    · exfalso
      have := hD.isDominating 0
      rw [h0] at hc
      have : D = ∅ := Finset.card_eq_zero.mp hc
      subst this
      simpa using hD.isDominating 0
    · exact h0
  rw [hE] at key
  simp only [Fintype.card_fin] at key
  omega
