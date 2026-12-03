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
# Generalizing OOOOOOB, Version B with few tokens per pile

*Reference:* [arXiv:2605.23213](https://arxiv.org/abs/2605.23213)
**Generalizing OOOOOOB**
by *Alon Danai, Paul Ellis, Thotsaporn Aek Thanatipanonda*, Section 2.2, Conjecture 2.2.

In Version B of the multi-pile game, a position is a finite multiset of positive pile sizes
(empty piles disappear). A move is either to remove one token from a single pile, or to remove one
token from every pile. The last player to move wins.
-/

@[expose] public section

namespace Arxiv.«2605.23213».Conj22

/-- `MoveB G H`: `H` is obtained from `G` by one move of Version B: either remove a single token
from some pile, or remove one token from each pile (piles that become empty disappear). -/
def MoveB (G H : Multiset ℕ) : Prop :=
  (∃ p ∈ G, 0 < p ∧ H = (G.erase p) + (if p = 1 then 0 else {p - 1})) ∨
  (G ≠ 0 ∧ H = (G.map (fun x => x - 1)).filter (fun x => 0 < x))

/-- `P` is the set of previous-player-win positions: a position is in `P` iff every option has an
option in `P` (the terminal empty position is in `P`). Since every move decreases the number of
tokens, on multisets of positive piles there is exactly one such set. -/
def IsPSetB (P : Set (Multiset ℕ)) : Prop :=
  ∀ G, G ∈ P ↔ ∀ H, MoveB G H → ∃ J, MoveB H J ∧ J ∈ P

/-- Sanity check: the empty position lies in every `P` set. -/
@[category test, AMS 91]
example (P : Set (Multiset ℕ)) (hP : IsPSetB P) : (0 : Multiset ℕ) ∈ P := by
  rw [hP]
  intro H hH
  rcases hH with ⟨p, hp, _, _⟩ | ⟨h, _⟩
  · simp at hp
  · exact absurd rfl h

/--
**Conjecture 2.2 of arXiv:2605.23213.** Let $n \ge 3$. Suppose we have a Version B position with
$a_i$ piles of size $i$ for $1 \le i \le n$, and that $a_n \ge 2n-4$. Then the outcome class is a
function of the parities of $a_1, a_2, \ldots, a_{n-1}$.

This is false for $n = 7$: the positions with $(a_1,\ldots,a_7) = (0,1,0,0,0,0,10)$ and
$(0,1,0,0,0,4,10)$ have the same parities of $a_1,\ldots,a_6$ and $a_7 = 10 = 2n-4$, but the first
is a $\mathcal{P}$-position and the second an $\mathcal{N}$-position.
-/
@[category research solved, AMS 91]
theorem version_B_parity_function (P : Set (Multiset ℕ)) (hP : IsPSetB P) (n : ℕ) (hn : 3 ≤ n)
    (G₁ G₂ : Multiset ℕ)
    (h₁ : ∀ p ∈ G₁, 1 ≤ p ∧ p ≤ n) (h₂ : ∀ p ∈ G₂, 1 ≤ p ∧ p ≤ n)
    (hn₁ : 2 * n - 4 ≤ G₁.count n) (hn₂ : 2 * n - 4 ≤ G₂.count n)
    (hpar : ∀ i, 1 ≤ i → i < n → G₁.count i % 2 = G₂.count i % 2) :
    G₁ ∈ P ↔ G₂ ∈ P := by
  sorry

end Arxiv.«2605.23213».Conj22
