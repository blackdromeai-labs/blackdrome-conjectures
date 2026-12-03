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
import Blackdrome.Statements.ARXIV_2606_29199_1

open SimpleGraph

def prism : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun u v : Fin 6 => u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3)

instance prismDec : DecidableRel prism.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val / 3 = v.val / 3 ∨ u.val % 3 = v.val % 3) ∨
    (v.val / 3 = u.val / 3 ∨ v.val % 3 = u.val % 3))))

lemma prism_regular : prism.IsRegularOfDegree 3 := by
  unfold IsRegularOfDegree; decide

lemma prism_clawfree : Arxiv.«2606.29199».ClawFree prism := by
  unfold Arxiv.«2606.29199».ClawFree
  intro v a b c; revert a b c; fin_cases v <;> decide

lemma altpath : ∀ u v : Fin 6, prism.Adj u v → ∃ a b : Fin 6,
    prism.Adj u a ∧ prism.Adj a b ∧ prism.Adj b v ∧
    s(u, a) ≠ s(u, v) ∧ s(a, b) ≠ s(u, v) ∧ s(b, v) ≠ s(u, v) := by
  decide

lemma prism_bridgeless : Arxiv.«2606.29199».Bridgeless prism := by
  intro u v h
  obtain ⟨a, b, h1, h2, h3, n1, n2, n3⟩ := altpath u v h
  have e1 : (prism.deleteEdges {s(u, v)}).Adj u a := by
    rw [deleteEdges_adj]; exact ⟨h1, n1⟩
  have e2 : (prism.deleteEdges {s(u, v)}).Adj a b := by
    rw [deleteEdges_adj]; exact ⟨h2, n2⟩
  have e3 : (prism.deleteEdges {s(u, v)}).Adj b v := by
    rw [deleteEdges_adj]; exact ⟨h3, n3⟩
  have hr : (prism.deleteEdges {s(u, v)}).Reachable u v :=
    e1.reachable.trans (e2.reachable.trans e3.reachable)
  rw [isBridge_iff]; intro hb; exact hb hr

lemma dom_aux : ∀ S : Finset (Fin 6), S.card ≤ 1 →
    ∃ v : Fin 6, v ∉ S ∧ ∀ u ∈ S, ¬ prism.Adj u v := by
  decide

lemma pack_aux : ∀ S : Finset (Fin 6), 2 ≤ S.card →
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (prism.Adj u v ∨ ∃ w, prism.Adj u w ∧ prism.Adj w v) := by
  decide

lemma prism_dom : 2 ≤ Arxiv.«2606.29199».dominationNumber prism := by
  unfold Arxiv.«2606.29199».dominationNumber
  have hne : ({k : ℕ | ∃ S : Finset (Fin 6), S.card = k ∧
      Arxiv.«2606.29199».IsDominatingSet prism S}).Nonempty :=
    ⟨6, Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩
  apply le_csInf hne
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨v, hv, hn⟩ := dom_aux S (by omega)
  rcases hS v with h | ⟨u, hu, hadj⟩
  · exact hv h
  · exact hn u hu hadj

lemma prism_pack : Arxiv.«2606.29199».packingNumber prism ≤ 1 := by
  unfold Arxiv.«2606.29199».packingNumber
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp [Arxiv.«2606.29199».IsPacking]⟩
  rintro k ⟨S, rfl, hS⟩
  by_contra hlt
  obtain ⟨u, hu, v, hv, huv, h⟩ := pack_aux S (by omega)
  have := hS u hu v hv huv
  rcases h with h | ⟨w, hw⟩
  · exact this.1 h
  · exact this.2 w hw

theorem solution :
    ¬ (type_of% @_root_.Arxiv.«2606.29199».claw_free_cubic_domination_packing.{0}) := by
  intro h
  have := h (G := prism) prism_regular prism_clawfree prism_bridgeless
  have := prism_dom
  have := prism_pack
  omega
