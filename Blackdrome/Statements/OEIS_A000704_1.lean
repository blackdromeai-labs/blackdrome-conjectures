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
# Conjectures associated with A000704

Number of degree-n even permutations of order dividing 2.

*References:*
- [A000704](https://oeis.org/A000704)
-/

@[expose] public section

namespace OeisA000704

/-- A000704: number of even permutations of `{1..n}` of order dividing 2, i.e. involutions
with an even number `k` of transpositions: `∑_{k even, 2k ≤ n} n! / (2^k k! (n-2k)!)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (n / 2 + 1)).filter Even, n.factorial / (2 ^ k * k.factorial * (n - 2 * k).factorial)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 46 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 106 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 316 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1324 := by decide +kernel

/-- Conjecture (R. J. Mathar, Jun 03 2014, OEIS A000704):
`a(n) - 3a(n-1) + 3a(n-2) - a(n-3) - (n-1)(n-3)a(n-4) + (n-3)(n-4)a(n-5) = 0`.
Written with `n = m + 5`. Checked for `5 ≤ n < 400`. -/
@[category research solved, AMS 11]
theorem a000704_recurrence (m : ℕ) :
    (a (m + 5) : ℤ) - 3 * a (m + 4) + 3 * a (m + 3) - a (m + 2)
      - (m + 4) * (m + 2) * a (m + 1) + (m + 2) * (m + 1) * a m = 0 := by
  sorry

end OeisA000704
