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
# Conjectures associated with A000139

A000139: a(n) = 2*(3*n)! / ((2*n+1)!*(n+1)!): 2, 1, 2, 6, 22, 91, 408, ...

*References:*
- [A000139](https://oeis.org/A000139)
-/

@[expose] public section

namespace OeisA000139

/-- A000139: `a(n) = 2*(3*n)! / ((2*n+1)!*(n+1)!)`. -/
def a (n : ℕ) : ℕ := 2 * (3 * n).factorial / ((2 * n + 1).factorial * (n + 1).factorial)

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 22 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 91 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 408 := by decide +kernel

/-- Conjecture (Peter Bala, A000139 %C line, Jul 24 2025): `a(n)` is odd iff `n` is a term of A022341, i.e. iff
`n = 4k+1` where `k` is a fibbinary number (binary expansion with no two adjacent 1s: `k &&& 2k = 0`).
Checked for `n < 400000` using Legendre's formula for the 2-adic valuation. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : Odd (a n) ↔ n % 4 = 1 ∧ ((n / 4) &&& (n / 2)) = 0 := by
  sorry

end OeisA000139
