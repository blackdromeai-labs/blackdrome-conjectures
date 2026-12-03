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
# Multiset partition dimension of graphs

*Reference:* [arXiv:2607.07407](https://arxiv.org/abs/2607.07407)
**Multiset Partition Dimension of Graphs**, Section 3 (prism graphs, concluding conjecture).
-/

@[expose] public section

namespace Arxiv.«2607.07407»

open SimpleGraph

/-- The prism graph $P_m$: two $m$-cycles joined by a perfect matching, i.e. the Cartesian
product $C_m \,\square\, K_2$. -/
def prism (m : ℕ) : SimpleGraph (Fin m × Fin 2) :=
  cycleGraph m □ (⊤ : SimpleGraph (Fin 2))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- $d(v, S_i) = \min\{d(v,x) : x \in S_i\}$ for the part $S_i = f^{-1}(i)$ of the partition
of $V$ given by the surjection `f : V → Fin t`. -/
noncomputable def partDist (G : SimpleGraph V) {t : ℕ} (f : V → Fin t) (v : V) (i : Fin t) : ℕ :=
  sInf {n : ℕ | ∃ x : V, f x = i ∧ G.dist v x = n}

/-- The multiset partition representation $r_{mp}(v \mid \Pi)$ of `v`: the multiset
$\{d(v,S_1), \dots, d(v,S_t)\}$. -/
noncomputable def mpRep (G : SimpleGraph V) {t : ℕ} (f : V → Fin t) (v : V) : Multiset ℕ :=
  (Finset.univ : Finset (Fin t)).val.map (partDist G f v)

/-- The partition of `V` into the `t` nonempty parts `f⁻¹(i)` is a resolving multiset partition:
distinct vertices have distinct multiset partition representations. -/
def IsResolvingMultisetPartition (G : SimpleGraph V) {t : ℕ} (f : V → Fin t) : Prop :=
  Function.Surjective f ∧ Function.Injective (mpRep G f)

/-- The multiset partition dimension $\mathrm{mpd}(G)$: the least number of parts of a resolving
multiset partition of $V(G)$. -/
noncomputable def mpd (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | ∃ f : V → Fin t, IsResolvingMultisetPartition G f}

/-- Sanity check: the prism $P_3$ has no loops. -/
@[category test, AMS 5]
example : ¬ (prism 3).Adj (0, 0) (0, 0) := (prism 3).loopless.irrefl _

/-- Sanity check: the two vertices of a column of the prism are adjacent. -/
@[category test, AMS 5]
example : (prism 5).Adj (2, 0) (2, 1) := by
  simp [prism]

/--
**Conjecture (arXiv:2607.07407, Section 3).** For the prism graph $P_m$ with two $m$-vertex
cycles, $m \ge 8$, $\mathrm{mpd}(P_m) = 6$.
(The paper proves $\mathrm{mpd}(P_m) \le 6$ and verified this by computer for $m \le 70$.)

This is false: for $m = 8$ the partition into $5$ parts
$\{(1,0),(1,1)\}$, $\{(0,2),(0,4),(0,5),(1,5)\}$, $\{(1,6)\}$,
$\{(0,0),(0,1),(0,3),(0,6),(1,2),(1,3),(1,4),(1,7)\}$, $\{(0,7)\}$
is resolving, and resolving partitions with $5$ (even $4$, for $m=10,11,12$) parts exist
for all tested $m \ge 8$.
-/
@[category research solved, AMS 5]
theorem prism_mpd_eq_six (m : ℕ) (hm : 8 ≤ m) : mpd (prism m) = 6 := by
  sorry

end Arxiv.«2607.07407»
