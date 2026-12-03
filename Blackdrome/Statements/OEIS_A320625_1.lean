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
# Conjectures associated with A320625

`a(n) = A006134((3^n-1)/2)/3^n`, where `A006134(m) = Sum_{k=0..m} binomial(2k,k)`: 1, 1, 11, 520783, ...

*References:*
- [A320625](https://oeis.org/A320625)
-/

@[expose] public section

namespace OeisA320625

/-- A006134: partial sums of central binomial coefficients. -/
def A006134 (m : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), Nat.centralBinom k

/-- A320625: `a(n) = A006134((3^n-1)/2) / 3^n`. -/
def a (n : ℕ) : ℕ := A006134 ((3 ^ n - 1) / 2) / 3 ^ n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 11 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 520783 := by decide +kernel

/-- Conjecture (Jianing Song, Oct 2018), A320625: for `n > 0`, `a(n) ≡ 1 (mod 3)` for odd `n`
and `a(n) ≡ 2 (mod 3)` for even `n` (checked `n ≤ 9`). -/
@[category research solved, AMS 11]
theorem a320625_mod (n : ℕ) (hn : 0 < n) :
    a n % 3 = if n % 2 = 1 then 1 else 2 := by
  sorry

end OeisA320625
