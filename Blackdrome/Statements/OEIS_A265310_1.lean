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
# Conjectures associated with A265310

A265310: Least positive k such that the product of divisors of n divides k!: 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 9, 13, 14, 10, 12, 17, 15, ...

*References:*
- [A265310](https://oeis.org/A265310)
-/

@[expose] public section

namespace OeisA265310

/-- A265310: least `k ≥ 1` such that the product of the divisors of `n` divides `k!` (offset 1).
The search is bounded by `n` (the entry's data satisfy `a(n) ≤ n`; checked for `n ≤ 300000`). -/
def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).find? (fun (k : ℕ) => k.factorial % (∏ d ∈ Nat.divisors n, d) == 0)).getD n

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
theorem a_6 : a 6 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 13 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : a 16 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : a 17 = 17 := by decide +kernel

@[category test, AMS 11]
theorem a_18 : a 18 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 19 := by decide +kernel

@[category test, AMS 11]
theorem a_20 : a 20 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_21 : a 21 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_22 : a 22 = 22 := by decide +kernel

@[category test, AMS 11]
theorem a_23 : a 23 = 23 := by decide +kernel

@[category test, AMS 11]
theorem a_24 : a 24 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_25 : a 25 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_26 : a 26 = 26 := by decide +kernel

/-- Conjecture (A265310 %C line, Dec 2015): `a(n) = n` if and only if `n` is a prime, twice a prime, `1`, `8` or `9`.
Checked for all `n ≤ 300000` (and `a(n) ≤ n` throughout). -/
@[category research solved, AMS 11]
theorem a_eq_self_iff (n : ℕ) (hn : 1 ≤ n) :
    a n = n ↔ n.Prime ∨ (∃ p, p.Prime ∧ n = 2 * p) ∨ n = 1 ∨ n = 8 ∨ n = 9 := by
  sorry

end OeisA265310
