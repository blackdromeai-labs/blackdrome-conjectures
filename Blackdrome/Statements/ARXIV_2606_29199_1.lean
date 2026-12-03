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

public import FormalConjecturesUtil

/-!
# Domination--packing bounds in claw-free cubic graphs

*Reference:* [arXiv:2606.29199](https://arxiv.org/abs/2606.29199)
**Improved Domination--Packing Bounds in Claw-Free Cubic Graphs and Unit Disk Graphs**
by *Juan Gutiérrez, Kaustav Paul*, Section 3, Conjecture 7.
-/

@[expose] public section

namespace Arxiv.«2606.29199»

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- `S` is a dominating set of `G`: every vertex is in `S` or adjacent to a vertex of `S`. -/
def IsDominatingSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `S` is a packing of `G`: its vertices are pairwise at distance at least `3`, i.e. no two
distinct vertices of `S` are equal, adjacent, or have a common neighbour. -/
def IsPacking (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)

/-- The domination number $\gamma(G)$. -/
noncomputable def dominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsDominatingSet G S}

/-- The packing number $\rho(G)$: the maximum size of a set of vertices pairwise at
distance at least `3`. -/
noncomputable def packingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsPacking G S}

/-- `G` is claw-free: no vertex has three pairwise non-adjacent neighbours. -/
def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- `G` is bridgeless: no edge is a bridge. -/
def Bridgeless (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → ¬ G.IsBridge s(u, v)

/-- Sanity check: in the empty graph on `Fin 3` the full vertex set is dominating. -/
@[category test, AMS 5]
example : IsDominatingSet (⊥ : SimpleGraph (Fin 3)) Finset.univ := by
  intro v; left; simp

/-- Sanity check: a single vertex is always a packing. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 3)) : IsPacking G {0} := by
  intro u hu v hv huv
  simp at hu hv
  exact absurd (hu.trans hv.symm) huv

/--
**Conjecture 7 of arXiv:2606.29199.** For every bridgeless claw-free cubic graph $G$,
$\gamma(G) \le \frac{5}{4}\rho(G)$.

This is false: the triangular prism (two triangles joined by a perfect matching) is a
bridgeless, claw-free cubic graph with $\gamma = 2$ and $\rho = 1$, so
$4\gamma = 8 > 5 = 5\rho$.
-/
@[category research solved, AMS 5]
theorem claw_free_cubic_domination_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) (hclaw : ClawFree G) (hbr : Bridgeless G) :
    4 * dominationNumber G ≤ 5 * packingNumber G := by
  sorry

end Arxiv.«2606.29199»
