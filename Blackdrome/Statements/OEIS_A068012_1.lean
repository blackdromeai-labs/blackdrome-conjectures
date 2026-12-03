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
# Conjectures associated with A068012

Number of subsets of `{1, …, n}` whose sum is `0 mod 6`.

*References:*
- [A068012](https://oeis.org/A068012)
-/

@[expose] public section

namespace OeisA068012

/-- `a n` is the number of subsets of `{1, …, n}` with sum divisible by `6` (offset `0`). -/
def a (n : ℕ) : ℕ := ((Finset.Icc 1 n).powerset.filter fun s => 6 ∣ ∑ i ∈ s, i).card

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 12 := by decide +kernel

/-- Conjecture (OEIS A068012 %F): `a(n) = 2 a(n-1)` for `n > 2` with `3 ∤ n - 1`.
Verified for all `n ≤ 59`. -/
@[category research solved, AMS 11]
theorem a068012_double (n : ℕ) (hn : 2 < n) (h3 : ¬ 3 ∣ n - 1) : a n = 2 * a (n - 1) := by
  sorry

end OeisA068012
