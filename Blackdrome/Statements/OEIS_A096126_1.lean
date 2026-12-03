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
# Conjectures associated with A096126

a(n) is the least integer of the form (n^2)!/(n!)^k.

*References:*
- [A096126](https://oeis.org/A096126)
-/

@[expose] public section

namespace OeisA096126

/-- The largest `k` with `(n!)^k ∣ (n^2)!` (for `n ≥ 2`, `k < n^2` by comparing 2-adic valuations;
for `n = 1` the search returns `1`). -/
def kk (n : ℕ) : ℕ := Nat.findGreatest (fun k => (n.factorial) ^ k ∣ (n ^ 2).factorial) (n ^ 2)

/-- A096126: `a(n) = (n^2)! / (n!)^k` for the largest such `k` (least integer of this form). -/
def a (n : ℕ) : ℕ := (n ^ 2).factorial / (n.factorial) ^ (kk n)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 280 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2627625 := by decide +kernel

/-- Conjecture (A096126 %C line, Amarnath Murthy): `k = n + 1` only when `n` is a prime or a prime power
(`n ≥ 2`). Computation (`n < 4000`, via Legendre's formula) also shows the converse: `k = n + 1` exactly
when `n` is a prime power. -/
@[category research solved, AMS 11]
theorem kk_eq_succ_iff (n : ℕ) (hn : 2 ≤ n) : kk n = n + 1 ↔ IsPrimePow n := by
  sorry

end OeisA096126
