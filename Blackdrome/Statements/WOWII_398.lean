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

public import FormalConjectures.WrittenOnTheWallII.GraphConjecture430a

/-! # Written on the Wall II, Conjecture 398 -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture398

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture430a (setNeighborhood)

/-- WOWII 398: If G is a connected graph on n > 2 vertices and P is the set of
pendants, then gamma_2(G) <= |E(G[V - N(N(P))])| +
|{v : |N(v) intersect [V - N(P)]| = 1}| + |E(P, V - P)|. -/
@[category research solved, AMS 5]
theorem conjecture398 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 < Fintype.card V) :
    let P := Finset.univ.filter (fun v => G.degree v = 1)
    let NP := setNeighborhood G P
    let NNP := setNeighborhood G NP
    ∃ D : Finset V,
      (∀ v, v ∉ D → 2 ≤ (D.filter (fun u => G.Adj v u)).card) ∧
      D.card ≤ (internalEdges G (Finset.univ \ NNP)).card +
        (Finset.univ.filter (fun v =>
          ((Finset.univ \ NP).filter (fun u => G.Adj v u)).card = 1)).card +
        ∑ v ∈ P, ((Finset.univ \ P).filter (fun u => G.Adj v u)).card := by
  sorry

end WrittenOnTheWallII.GraphConjecture398
