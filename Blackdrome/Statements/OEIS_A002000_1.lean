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
# Conjectures associated with A002000

A002000: a(n+1) = a(n)*(a(n)^2 - 3) with a(0) = 7: 7, 322, 33385282, ...

*References:*
- [A002000](https://oeis.org/A002000)
-/

@[expose] public section

namespace OeisA002000

/-- A002000: `a(0) = 7`, `a(n+1) = a(n) * (a(n)^2 - 3)`. -/
def a : ℕ → ℤ
  | 0 => 7
  | n + 1 => a n * (a n ^ 2 - 3)

@[category test, AMS 11]
theorem a_0 : a 0 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 322 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 33385282 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A002000): `a(n+1) == a(n) (mod 3^(n+r+2))` for `n >= r`.
(In fact the exact 3-adic valuation of `a(n+1) - a(n)` is `2n + 2` for `n <= 8`, so this holds for every `r`.) -/
@[category research solved, AMS 11]
theorem a_succ_modEq (r n : ℕ) (h : r ≤ n) : a (n + 1) ≡ a n [ZMOD 3 ^ (n + r + 2)] := by
  sorry

end OeisA002000
