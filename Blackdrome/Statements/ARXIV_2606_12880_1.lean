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
# Monochromatic $k$ in a row: conjectures on the toric board

*Reference:* [arXiv:2606.12880](https://arxiv.org/abs/2606.12880)
**Monochromatic $k$ in a row** by *Kuo-Han Ku*, Section 5.1.1.
-/

@[expose] public section

namespace Arxiv.«2606.12880»

/-- The directions of the $k$-lines of the toric board $(\mathbb{Z}/k\mathbb{Z})^2$: the nonzero
vectors in $\{-1,0,1\}^2$, as in Definition 2.2 of the source. -/
def IsDirection (k : ℕ) (d : ZMod k × ZMod k) : Prop :=
  ∃ a b : ℤ, -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (a ≠ 0 ∨ b ≠ 0) ∧
    d = ((a : ZMod k), (b : ZMod k))

/-- A $k$-line of the toric board $(\mathbb{Z}/k\mathbb{Z})^2$: a set
$\{p, p + d, \dots, p + (k-1) d\}$ with $d \in \{-1,0,1\}^2 \setminus \{0\}$. -/
def IsLine (k : ℕ) (L : Finset (ZMod k × ZMod k)) : Prop :=
  ∃ p d : ZMod k × ZMod k, IsDirection k d ∧
    L = (Finset.range k).image (fun i : ℕ => p + i • d)

/-- A set $A$ of the toric board meets every $k$-line in at least two points. -/
def MeetsEveryLineAtLeastTwice (k : ℕ) (A : Finset (ZMod k × ZMod k)) : Prop :=
  ∀ L : Finset (ZMod k × ZMod k), IsLine k L → 2 ≤ (L ∩ A).card

/-- A set $A$ of the toric board meets every $k$-line in exactly two points. -/
def MeetsEveryLineExactlyTwice (k : ℕ) (A : Finset (ZMod k × ZMod k)) : Prop :=
  ∀ L : Finset (ZMod k × ZMod k), IsLine k L → (L ∩ A).card = 2

/-- Sanity check: $(1,0)$ is a direction. -/
@[category test, AMS 5]
example : IsDirection 6 (1, 0) :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl one_ne_zero, by simp⟩

/-- Sanity check: the board $(\mathbb{Z}/3\mathbb{Z})^2$ has $9$ points. -/
@[category test, AMS 5]
example : (Finset.univ : Finset (ZMod 3 × ZMod 3)).card = 9 := by
  simp [Fintype.card_prod, ZMod.card]

/--
**Conjecture 5.4 of arXiv:2606.12880 (Ku).** For every $k \in 3\mathbb{N}$ there is no subset
$A \subseteq (\mathbb{Z}/k\mathbb{Z})^2$ with $|A| \le 2k+2$ such that
$|L \cap A| \ge 2$ for every axis-parallel or diagonal line $L$.
-/
@[category research solved, AMS 5]
theorem ku_conjecture_5_4 (k : ℕ) (hk0 : 0 < k) (hk : 3 ∣ k) :
    ¬ ∃ A : Finset (ZMod k × ZMod k), A.card ≤ 2 * k + 2 ∧ MeetsEveryLineAtLeastTwice k A := by
  sorry

end Arxiv.«2606.12880»
