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
# Conjectures associated with A341239

A341239: a(n) = floor(r*floor(s*n)), where r = 1 + sqrt(2) and s = sqrt(2): 2, 4, 9, 12, 16, 19, 21, 26, 28, 33, ...

*References:*
- [A341239](https://oeis.org/A341239)
-/

@[expose] public section

namespace OeisA341239

/-- A341239: `a(n) = floor(r * floor(s * n))` with `r = 1 + sqrt 2`, `s = sqrt 2`, computed in exact integer arithmetic:
with `m = floor(sqrt 2 * n) = sqrt(2 n^2)` we have `floor((1 + sqrt 2) * m) = m + floor(sqrt 2 * m) = m + sqrt(2 m^2)`. -/
def a (n : ℕ) : ℕ :=
  Nat.sqrt (2 * n ^ 2) + Nat.sqrt (2 * Nat.sqrt (2 * n ^ 2) ^ 2)

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 21 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 28 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 33 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 36 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 38 := by decide +kernel

/-- Conjecture (Clark Kimberling, A341239 %C line): `1 < r*s*n - a(n) < 3` for `n >= 1`, where `r = 1 + sqrt 2` and
`s = sqrt 2` (so `r*s = 2 + sqrt 2`). Checked for `n <= 3000000`: the extreme values of `r*s*n - a(n)` are `1.0000003`
and `2.9999999`, so both bounds are sharp, but strict. -/
@[category research solved, AMS 11]
theorem a_bounds (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) < (2 + Real.sqrt 2) * n - a n ∧ (2 + Real.sqrt 2) * n - a n < 3 := by
  sorry

end OeisA341239
