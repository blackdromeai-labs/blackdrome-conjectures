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
# Conjectures associated with A062205

Number of alignments of n strings of length 4: 1, 1, 321, 699121, 5552351121, ...

*References:*
- [A062205](https://oeis.org/A062205)
-/

@[expose] public section

namespace OeisA062205

/-- Number of alignments of `n` strings of length 4 (A062205), via the formula
`a(n) = Σ_{j=0}^{4n} Σ_{i=0}^{j} (-1)^i C(j,i) C(j-i,4)^n` (Kotesovec's Mathematica line; `a 0 = 1`). -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 1 else
    ∑ j ∈ Finset.range (4 * n + 1), ∑ i ∈ Finset.range (j + 1),
      (-1 : ℤ) ^ i * (j.choose i : ℤ) * ((j - i).choose 4 : ℤ) ^ n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 321 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 699121 := by decide +kernel

/-- Comment of A062205 (Peter Bala, Dec 19 2019): `a(n) == 1 (mod 80)` (conjecture; checked `n ≤ 40`). -/
@[category research solved, AMS 11]
theorem a062205_mod_eighty (n : ℕ) : a n % 80 = 1 := by
  sorry

end OeisA062205
