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

/-! # Written on the Wall II, Conjecture 432a -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture432a

open SimpleGraph

/-- WOWII 432a: Let G be a connected graph on n > 3 vertices. Then i(G) is at
most the annihilation number plus the minimum, over vertices v, of the number
of vertices at even distance from v minus the number at odd distance from v. -/
@[category research solved, AMS 5]
theorem conjecture432a {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 3 < Fintype.card V) :
    ∀ v : V, (G.indepDominationNumber : ℤ) ≤
      (G.annihilationNumber : ℤ) + (G.distEven v : ℤ) -
        ((Fintype.card V : ℤ) - (G.distEven v : ℤ)) := by
  sorry

end WrittenOnTheWallII.GraphConjecture432a
