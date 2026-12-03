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
# Conjectures associated with A284506

Positions of 0 in the fixed point of the morphism 0->1, 1->1100: 3, 4, 7, 8, 13, 14, ...

*References:*
- [A284506](https://oeis.org/A284506)
-/

@[expose] public section

namespace OeisA284506

/-- The morphism `0 ↦ 1`, `1 ↦ 1100` on words over `{0, 1}`. -/
def sigma (c : ℕ) : List ℕ := if c = 0 then [1] else [1, 1, 0, 0]

/-- `w k = σ^k(1)`; each `w k` is a prefix of `w (k+1)` because `σ(1)` begins with `1`. -/
def w : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => (w k).flatMap sigma

/-- Term `t m` (0-indexed) of the fixed point of the morphism (the sequence listed in the
`Positions of` comment's parent entry). -/
def t (m : ℕ) : ℕ := (w (Nat.log 2 m + 1)).getD m 0

/-- A284506: the positions (1-indexed) of the letter `0` in the fixed point of the morphism
`0 -> 1, 1 -> 1100` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => t m = 0) (n - 1) + 1

/-- `a n = v` when `t (v-1) = 0` and exactly `n - 1` earlier positions carry `0`. -/
theorem a_eq_of (n v : ℕ) (hv : 1 ≤ v) (h1 : t (v - 1) = 0)
    (h2 : Nat.count (fun m => t m = 0) (v - 1) = n - 1) : a n = v := by
  have h := Nat.nth_count (p := fun m => t m = 0) h1
  rw [h2] at h
  unfold a
  omega

@[category test, AMS 11]
theorem a_1 : a 1 = 3 :=
  a_eq_of 1 3 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_2 : a 2 = 4 :=
  a_eq_of 2 4 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_3 : a 3 = 7 :=
  a_eq_of 3 7 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_4 : a 4 = 8 :=
  a_eq_of 4 8 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_5 : a 5 = 13 :=
  a_eq_of 5 13 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_6 : a 6 = 14 :=
  a_eq_of 6 14 (by decide) (by decide +kernel) (by decide +kernel)

/-- Conjecture (A284506 %C line): `-3 < n * c - a(n) < 4` for all `n ≥ 1`, where `c = r = (3+sqrt(3))/2`.
Checked for `n` up to about `5 * 10^5`. -/
@[category research solved, AMS 11]
theorem a_approx (n : ℕ) (hn : 1 ≤ n) :
    (-3 : ℝ) < n * ((3 + Real.sqrt 3) / 2) - a n ∧ (n : ℝ) * ((3 + Real.sqrt 3) / 2) - a n < 4 := by
  sorry

end OeisA284506
