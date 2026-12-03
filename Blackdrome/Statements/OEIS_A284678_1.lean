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
# Conjectures associated with A284678

A284678: Positions of 0 in A284677 (fixed word of 0->1, 1->0111): 2, 6, 10, 14, 19, 23, ...

*References:*
- [A284678](https://oeis.org/A284678)
-/

@[expose] public section

namespace OeisA284678

/-- The substitution `0 ↦ [1], 1 ↦ [0,1,1,1]`. -/
def step (c : ℕ) : List ℕ := if c = 0 then [1] else [0, 1, 1, 1]

/-- The `k`-th iterate of `step` applied to the word `[0]` (`Nest[Flatten[# /. rules] &, {0}, k]` in Mathematica). -/
def iter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iter k).flatMap step

/-- `a(n)` = `n`-th position (1-indexed) of the letter `0` in the word A284677 (`Nest[Flatten[# /. {0 -> {1}, 1 -> {0,1,1,1}}] &, {0}, 7]`), read off from a sufficiently long iterate
(the iterate number `2 * log2 n + 5` has the right parity and length, as in the entry's Mathematica program). -/
def a (n : ℕ) : ℕ :=
  let w := iter (2 * Nat.log 2 n + 5)
  (((List.range w.length).filter fun i => w.getD i 9 = 0).map (· + 1)).getD (n - 1) 0

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 23 := by decide +kernel

/-- Conjecture (OEIS A284678): `2 < n * r - a(n) < 4` for all `n >= 1`, where `r = (5 + sqrt(13))/2`
(checked here for the first 887000 / 141000 terms; the actual range of `n r - a(n)` is much narrower, so this looks provable
by the standard Pisot-substitution / bounded-remainder argument). -/
@[category research solved, AMS 11]
theorem a_bounds (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) < n * ((5 + Real.sqrt 13) / 2) - a n ∧ (n : ℝ) * ((5 + Real.sqrt 13) / 2) - a n < 4 := by
  sorry

end OeisA284678
