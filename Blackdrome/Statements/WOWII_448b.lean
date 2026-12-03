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

/-! # Written on the Wall II, Conjecture 448b -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture448b

open SimpleGraph
open WrittenOnTheWallII.GraphConjecture430a (setNeighborhood)

/-- WOWII 448b: Let G be a connected graph on n > 3 vertices. Then
alpha_2(G) ≤ |V - A| + |E(G[N(S)])| + p(G), where A is the set of minimum
 degree vertices and S is the set of support vertices. -/
@[category research solved, AMS 5]
theorem conjecture448b {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 3 < Fintype.card V) :
    let A := Finset.univ.filter (fun v => ∀ w, G.degree v ≤ G.degree w)
    let S := Finset.univ.filter (fun v => ∃ w, G.Adj v w ∧ G.degree w = 1)
    alphaTwo G ≤ (Finset.univ \ A).card + (internalEdges G (setNeighborhood G S)).card +
      G.pathCoverNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture448b
