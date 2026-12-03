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
# Conjectures associated with A144837

a(n) = Lucas(5^n).

*References:*
- [A144837](https://oeis.org/A144837)
-/

@[expose] public section

namespace OeisA144837

/-- Lucas numbers `L(0) = 2, L(1) = 1, L(k+2) = L(k) + L(k+1)`, as `L k = F(k-1) + F(k+1)` for `k ≥ 1`. -/
def lucas (k : ℕ) : ℕ := if k = 0 then 2 else Nat.fib (k - 1) + Nat.fib (k + 1)

/-- A144837: `a(n) = Lucas(5^n)`. -/
def a (n : ℕ) : ℕ := lucas (5 ^ n)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 167761 := by decide +kernel

/-- Conjecture (A144837 %C line): `a(n+1) ≡ a(n) (mod 5^(n+r+1))` for `n ≥ r`. Computation shows
`v_5(a(n+1) - a(n)) = 2n + 1` exactly (checked for `n ≤ 24`), which is stronger (take `r ≤ n`). -/
@[category research solved, AMS 11]
theorem a_succ_modEq (r n : ℕ) (hrn : r ≤ n) : a (n + 1) ≡ a n [MOD 5 ^ (n + r + 1)] := by
  sorry

end OeisA144837
