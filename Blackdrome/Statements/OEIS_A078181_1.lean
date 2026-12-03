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
# Conjectures associated with A078181

a(n) = Sum_{d|n, d == 1 (mod 3)} d.

*References:*
- [A078181](https://oeis.org/A078181)
-/

@[expose] public section

namespace OeisA078181

/-- A078181: sum of the divisors `d` of `n` with `d ≡ 1 (mod 3)`. -/
def a (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, if d % 3 = 1 then d else 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 11 := by decide +kernel

/-- Conjecture (John W. Layman, Apr 03 2006, OEIS A078181): if `a(n) = n + 1` then `n ≡ 1 (mod 3)`.
The entry itself notes (L. Herrgesell, May 2008) this is false: `a(6800) = 6801` while `6800 ≡ 2 (mod 3)`. -/
@[category research solved, AMS 11]
theorem a078181_conjecture (n : ℕ) (h : a n = n + 1) : n % 3 = 1 := by
  sorry

end OeisA078181
