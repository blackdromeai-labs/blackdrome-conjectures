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
# Conjectures associated with A074882

Number of integers in {1, 2, ..., sigma(n)} that are coprime to n: 1, 2, 3, 4, 5, 4, 7, 8, 9, 7, ...

*References:*
- [A074882](https://oeis.org/A074882)
-/

@[expose] public section

namespace OeisA074882

/-- `sigma n`: the sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- A074882: number of integers in `{1, ..., sigma(n)}` that are coprime to `n` (offset 1). -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 (sigma n)).filter (fun k => Nat.Coprime n k)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 9 := by decide +kernel

/-- Conjecture (Robert Israel, Aug 10 2026), A074882: `a(n) < n` if `n` is not a prime power or `1`
(A000961). (One always has `a(n) <= n`, with equality for prime powers; checked here for
`n <= 2 * 10^7`.) -/
@[category research solved, AMS 11]
theorem a_lt_of_not_primePow (n : ℕ) (hn : 2 ≤ n) (h : ¬ IsPrimePow n) : a n < n := by
  sorry

end OeisA074882
