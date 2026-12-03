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
# Conjectures associated with A284365

Positions of 0 in the limiting word of the morphism 0->1, 1->101010 (A284364): 2, 4, 6, 9, 11, 13, ...

*References:*
- [A284365](https://oeis.org/A284365)
-/

@[expose] public section

namespace OeisA284365

/-- The morphism `0 ↦ 1`, `1 ↦ 101010` on words over `{0, 1}`. -/
def sigma (c : ℕ) : List ℕ := if c = 0 then [1] else [1, 0, 1, 0, 1, 0]

/-- `w k = σ^(2k)(1)`; each `w k` is a prefix of `w (k+1)` (the limiting word starting with `1`). -/
def w : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => ((w k).flatMap sigma).flatMap sigma

/-- Term `t m` (0-indexed) of the limiting word (the parent entry A284364). -/
def t (m : ℕ) : ℕ := (w (Nat.log 2 m + 1)).getD m 0

/-- A284365: the positions (1-indexed) of the letter `0` in the parent word A284364 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => t m = 0) (n - 1) + 1

/-- `a n = v` when `t (v-1) = 0` and exactly `n - 1` earlier positions carry `0`. -/
theorem a_eq_of (n v : ℕ) (hv : 1 ≤ v) (h1 : t (v - 1) = 0)
    (h2 : Nat.count (fun m => t m = 0) (v - 1) = n - 1) : a n = v := by
  have h := Nat.nth_count (p := fun m => t m = 0) h1
  rw [h2] at h
  unfold a
  omega

@[category test, AMS 11]
theorem a_1 : a 1 = 2 :=
  a_eq_of 1 2 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_2 : a 2 = 4 :=
  a_eq_of 2 4 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_3 : a 3 = 6 :=
  a_eq_of 3 6 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_4 : a 4 = 9 :=
  a_eq_of 4 9 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_5 : a 5 = 11 :=
  a_eq_of 5 11 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_6 : a 6 = 13 :=
  a_eq_of 6 13 (by decide) (by decide +kernel) (by decide +kernel)

/-- Conjecture (A284365 %C line): `-2 < n * r - a(n) < 2` for all `n ≥ 1`, where `r = (9+sqrt(21))/6`.
Checked for `n` up to 200000. -/
@[category research solved, AMS 11]
theorem a_approx (n : ℕ) (hn : 1 ≤ n) :
    (-2 : ℝ) < n * (Real.sqrt (21)/6 + 3/2) - a n ∧ (n : ℝ) * (Real.sqrt (21)/6 + 3/2) - a n < 2 := by
  sorry

end OeisA284365
