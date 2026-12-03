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
# Conjectures associated with A214074

A214074: Least m>0 such that 2^n-m and 3^n-m are relatively prime: 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 1, 1, 2, ...

*References:*
- [A214074](https://oeis.org/A214074)
-/

@[expose] public section

namespace OeisA214074

/-- A214074: least `m > 0` with `gcd(2^n - m, 3^n - m) = 1` (offset 1; the search is bounded by `2^n`, which is always enough). -/
def a (n : ℕ) : ℕ :=
  ((List.range' 1 (2 ^ n)).find? (fun (m : ℕ) => Int.gcd ((2 : ℤ) ^ n - (m : ℤ)) ((3 : ℤ) ^ n - (m : ℤ)) == 1)).getD 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : a 16 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : a 17 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_18 : a 18 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_19 : a 19 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_20 : a 20 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_21 : a 21 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_22 : a 22 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_23 : a 23 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_24 : a 24 = 2 := by decide +kernel

/-- Conjecture (A214074 %C line): `a(n) = 3` if and only if `n = 330 * k - 209` for some `k ≥ 1`
(i.e. `n ≡ 121 (mod 330)`). Checked for all `n ≤ 3000` (the values `121, 451, ..., 2761` give `3`, and `a(n) ≤ 3` throughout). -/
@[category research solved, AMS 11]
theorem a_eq_three_iff (n : ℕ) (hn : 1 ≤ n) : a n = 3 ↔ ∃ k ≥ 1, n = 330 * k - 209 := by
  sorry

end OeisA214074
