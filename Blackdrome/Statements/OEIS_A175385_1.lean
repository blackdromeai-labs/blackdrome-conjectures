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
# Conjectures associated with A175385

a(n) = numerator of Sum_{i=1..n} binomial(2n-i-1,i-1)/i.

*References:*
- [A175385](https://oeis.org/A175385)
-/

@[expose] public section

namespace OeisA175385

/-- `s n = ∑_{i=1}^{n} C(2n-i-1, i-1) / i`. -/
def s (n : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 n, ((2 * n - i - 1).choose (i - 1) : ℚ) / (i : ℚ)

/-- A175385: `a(n)` is the numerator of `s n`. -/
def a (n : ℕ) : ℤ := (s n).num

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 17 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 23 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 61 := by decide +kernel

/-- Conjecture (A175385 %C line, V. Shevelev and Zak Seidov, Apr 2010): `∑_{i=1}^{n} C(2n-i-1, i-1)/i` is not an
integer for `n > 1`. Checked exactly for `n < 1500`. -/
@[category research solved, AMS 11]
theorem s_not_int (n : ℕ) (hn : 1 < n) : ¬ ∃ z : ℤ, s n = z := by
  sorry

end OeisA175385
