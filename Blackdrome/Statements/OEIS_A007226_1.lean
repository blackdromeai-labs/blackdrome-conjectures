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
# Conjectures associated with A007226

A007226: a(n) = 2*binomial(3n,n)/(n+1): 2, 3, 10, 42, 198, 1001, 5304, ...

*References:*
- [A007226](https://oeis.org/A007226)
-/

@[expose] public section

namespace OeisA007226

/-- A007226: `a(n) = 2*binomial(3n, n)/(n+1)`, equivalently `2*(3n)!/(n!(2n+1)!) * ...` (offset 0). -/
def a (n : ℕ) : ℕ := 2 * Nat.choose (3 * n) n / (n + 1)

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 198 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1001 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 5304 := by decide +kernel

/-- Conjecture (Peter Bala, A007226 %C line, Mar 13 2023): `a(n)` is odd iff `n` is a term of A022341, i.e. iff
`n = 4k+1` where `k` is a fibbinary number (`k &&& 2k = 0`). Checked for `n < 400000`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) : Odd (a n) ↔ n % 4 = 1 ∧ ((n / 4) &&& (n / 2)) = 0 := by
  sorry

end OeisA007226
