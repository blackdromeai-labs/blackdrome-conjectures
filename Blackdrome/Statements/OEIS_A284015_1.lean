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
# Conjectures associated with A284015

Positions of 1 in the fixed point of the morphism 0->1, 1->10101: 1, 3, 5, 6, 7, 9, ...

*References:*
- [A284015](https://oeis.org/A284015)
-/

@[expose] public section

namespace OeisA284015

/-- The morphism `0 ↦ 1`, `1 ↦ 10101` on words over `{0, 1}`. -/
def sigma (c : ℕ) : List ℕ := if c = 0 then [1] else [1, 0, 1, 0, 1]

/-- `w k = σ^k(1)`; each `w k` is a prefix of `w (k+1)` because `σ(1)` begins with `1`. -/
def w : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (w k).flatMap sigma

/-- Term `t m` (0-indexed) of the fixed point of the morphism (the sequence listed in the
`Positions of` comment's parent entry). -/
def t (m : ℕ) : ℕ := (w (Nat.log 2 m + 1)).getD m 0

/-- A284015: the positions (1-indexed) of the letter `1` in the fixed point of the morphism
`0 -> 1, 1 -> 10101` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => t m = 1) (n - 1) + 1

/-- `a n = v` when `t (v-1) = 1` and exactly `n - 1` earlier positions carry `1`. -/
theorem a_eq_of (n v : ℕ) (hv : 1 ≤ v) (h1 : t (v - 1) = 1)
    (h2 : Nat.count (fun m => t m = 1) (v - 1) = n - 1) : a n = v := by
  have h := Nat.nth_count (p := fun m => t m = 1) h1
  rw [h2] at h
  unfold a
  omega

@[category test, AMS 11]
theorem a_1 : a 1 = 1 :=
  a_eq_of 1 1 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_2 : a 2 = 3 :=
  a_eq_of 2 3 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_3 : a 3 = 5 :=
  a_eq_of 3 5 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_4 : a 4 = 6 :=
  a_eq_of 4 6 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_5 : a 5 = 7 :=
  a_eq_of 5 7 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_6 : a 6 = 9 :=
  a_eq_of 6 9 (by decide) (by decide +kernel) (by decide +kernel)

/-- Conjecture (A284015 %C line): `-1 < n * c - a(n) < 2` for all `n ≥ 1`, where `c = s = (-1+sqrt(17))/2`.
Checked for `n` up to about `5 * 10^5`. -/
@[category research solved, AMS 11]
theorem a_approx (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℝ) < n * ((-1 + Real.sqrt 17) / 2) - a n ∧ (n : ℝ) * ((-1 + Real.sqrt 17) / 2) - a n < 2 := by
  sorry

end OeisA284015
