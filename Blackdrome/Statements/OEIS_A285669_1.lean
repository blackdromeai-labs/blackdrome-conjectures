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
# Conjectures associated with A285669

Positions of 0 in the limiting word of the morphism 0->11, 1->1101 (A285668): 3, 7, 13, 17, 21, 27, ...

*References:*
- [A285669](https://oeis.org/A285669)
-/

@[expose] public section

namespace OeisA285669

/-- The morphism `0 ↦ 11`, `1 ↦ 1101` on words over `{0, 1}`. -/
def sigma (c : ℕ) : List ℕ := if c = 0 then [1, 1] else [1, 1, 0, 1]

/-- `w k = σ^(2k)(1)`; each `w k` is a prefix of `w (k+1)` (the limiting word starting with `1`). -/
def w : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => ((w k).flatMap sigma).flatMap sigma

/-- Term `t m` (0-indexed) of the limiting word (the parent entry A285668). -/
def t (m : ℕ) : ℕ := (w (Nat.log 2 m + 1)).getD m 0

/-- A285669: the positions (1-indexed) of the letter `0` in the parent word A285668 (offset 1). -/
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
theorem a_2 : a 2 = 7 :=
  a_eq_of 2 7 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_3 : a 3 = 13 :=
  a_eq_of 3 13 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_4 : a 4 = 17 :=
  a_eq_of 4 17 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_5 : a 5 = 21 :=
  a_eq_of 5 21 (by decide) (by decide +kernel) (by decide +kernel)

@[category test, AMS 11]
theorem a_6 : a 6 = 27 :=
  a_eq_of 6 27 (by decide) (by decide +kernel) (by decide +kernel)

/-- Conjecture (A285669 %C line): `-1 < n * r - a(n) < 4` for all `n ≥ 1`, where `r = (5 + sqrt(17))/2`.
Checked for `n` up to 131534. -/
@[category research solved, AMS 11]
theorem a_approx (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℝ) < n * (Real.sqrt (17)/2 + 5/2) - a n ∧ (n : ℝ) * (Real.sqrt (17)/2 + 5/2) - a n < 4 := by
  sorry

end OeisA285669
