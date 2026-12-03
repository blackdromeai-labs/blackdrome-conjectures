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
# Conjectures associated with A293013

A293013: a(n) = n! * [x^n] exp(x/(1 - x)^n): 1, 1, 5, 55, 961, 24101, 818821, ...
(offset 0). For n > 0 the entry gives a(n) = n! * Sum_{k=1..n} binomial((n-1)*(k+1), k*n-1)/k!,
which is used here with exact natural-number division.

*References:*
- [A293013](https://oeis.org/A293013)
-/

@[expose] public section

namespace OeisA293013

/-- A293013(n): `a 0 = 1`, and for `n > 0`, `n! * Sum_{k=1..n} binomial((n-1)(k+1), kn-1)/k!`
(each term `n!/k! * binomial(..)` is a natural number). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    ∑ k ∈ Finset.Icc 1 n, (n.factorial / k.factorial) * ((n - 1) * (k + 1)).choose (k * n - 1)

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 55 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 961 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 24101 := by decide +kernel

/-- Conjecture (Peter Bala, Mar 12 2023, A293013): `a(n+k) == a(n) (mod k)` for all `n` and `k`
(so `a` mod `k` is periodic with period dividing `k`). Checked here for `n < 100`, `2 <= k < 60`. -/
@[category research solved, AMS 11]
theorem a_add_modEq (n k : ℕ) (hk : 2 ≤ k) : a (n + k) ≡ a n [MOD k] := by
  sorry

end OeisA293013
