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
# Generalizing OOOOOOB, Version B

*Reference:* [arXiv:2605.23213](https://arxiv.org/abs/2605.23213)
**Generalizing OOOOOOB**
by *Alon Danai, Paul Ellis, Thotsaporn Aek Thanatipanonda*, Section 2.1, Conjecture 2.1.

In Version B of the multi-pile game, a position is a finite multiset of positive pile sizes
(empty piles disappear). A move is either to remove one token from a single pile, or to remove one
token from every pile. The last player to move wins.
-/

@[expose] public section

namespace Arxiv.«2605.23213»

/-- `Move G H`: `H` is obtained from `G` by one move of Version B: either remove a single token
from some pile, or remove one token from each pile (piles that become empty disappear). -/
def Move (G H : Multiset ℕ) : Prop :=
  (∃ p ∈ G, H = (G.erase p) + (if p = 1 then 0 else {p - 1})) ∨
  (G ≠ 0 ∧ H = (G.map (fun x => x - 1)).filter (fun x => 0 < x))

/-- `P` is the set of previous-player-win positions: a position is in `P` iff every option has an
option in `P` (the terminal empty position is in `P`). Since every move decreases the number of
tokens, there is exactly one such set. -/
def IsPSet (P : Set (Multiset ℕ)) : Prop :=
  ∀ G, G ∈ P ↔ ∀ H, Move G H → ∃ J, Move H J ∧ J ∈ P

/-- The number of piles with an odd number of tokens. -/
def oddCount (G : Multiset ℕ) : ℕ := (G.filter (fun p => p % 2 = 1)).card

/-- The set of numbers of odd piles predicted by Conjecture 2.1 for `k` piles:
* `k` odd: any even number;
* `k ≡ 0 mod 4`: `0, 2, 4, …, k/2 - 2` and `k/2 + 1, …, k - 3, k - 1`;
* `k ≡ 2 mod 4`: `0, 2, 4, …, k/2 - 1` and `k/2 + 2, …, k - 3, k - 1`. -/
def oddCountAllowed (k j : ℕ) : Prop :=
  if k % 2 = 1 then j % 2 = 0
  else if k % 4 = 0 then (j % 2 = 0 ∧ j + 2 ≤ k / 2) ∨ (j % 2 = 1 ∧ k / 2 + 1 ≤ j)
  else (j % 2 = 0 ∧ j + 1 ≤ k / 2) ∨ (j % 2 = 1 ∧ k / 2 + 2 ≤ j)

/-- Sanity check: for `k = 4` the allowed numbers of odd piles are `0` and `3`. -/
@[category test, AMS 91]
example : oddCountAllowed 4 0 ∧ oddCountAllowed 4 3 ∧ ¬ oddCountAllowed 4 2 := by
  unfold oddCountAllowed
  decide

/-- Sanity check: the empty position has no moves, so it lies in every `P` set. -/
@[category test, AMS 91]
example (P : Set (Multiset ℕ)) (hP : IsPSet P) : (0 : Multiset ℕ) ∈ P := by
  rw [hP]
  intro H hH
  rcases hH with ⟨p, hp, _⟩ | ⟨h, _⟩
  · simp at hp
  · exact absurd rfl h

/--
**Conjecture 2.1 of arXiv:2605.23213.** Suppose we have $k \ge 3$ piles of tokens (Version B).
Let $m = \lceil k/3 \rceil$. Suppose each pile has more than $m$ tokens. Then it is a
$\mathcal{P}$-position precisely when: if $k$ is odd, the number of odd piles is even; if
$k \equiv 0 \pmod 4$, the number of odd piles is $0, 2, 4, \ldots, k/2-2, k/2+1, \ldots, k-3, k-1$;
if $k \equiv 2 \pmod 4$, the number of odd piles is $0, 2, 4, \ldots, k/2-1, k/2+2, \ldots, k-3, k-1$.

The authors verified this by computer up to 11 piles and 10 tokens per pile. It fails for
$k = 12$: the position with six piles of size $5$ and six piles of size $6$ is a
$\mathcal{P}$-position, although $6$ is not an allowed number of odd piles.
-/
@[category research solved, AMS 91]
theorem version_B_P_positions (P : Set (Multiset ℕ)) (hP : IsPSet P) (k : ℕ) (hk : 3 ≤ k)
    (G : Multiset ℕ) (hcard : Multiset.card G = k) (hbig : ∀ p ∈ G, (k + 2) / 3 < p) :
    G ∈ P ↔ oddCountAllowed k (oddCount G) := by
  sorry

end Arxiv.«2605.23213»
