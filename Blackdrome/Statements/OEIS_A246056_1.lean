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
# Conjectures associated with A246056

A246056: G.f. Sum_{n>=0} x^n/(1-2x)^(2n+1) [Sum_k C(n,k)^2 2^k x^k][Sum_k C(n,k)^2 3^k x^k]: 1, 3, 16, 99, 681, 4950, ...

*References:*
- [A246056](https://oeis.org/A246056)
-/

@[expose] public section

namespace OeisA246056

/-- A246056 via the explicit formula in the entry:
`a(n) = Sum_(k=0..n/2) 3^k Sum_(j=0..n-2k) C(n-k,k+j)^2 C(k+j,j)^2 2^j`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), 3 ^ k * ∑ j ∈ Finset.range (n - 2 * k + 1),
    ((n - k).choose (k + j) : ℤ) ^ 2 * ((k + j).choose j : ℤ) ^ 2 * 2 ^ j

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 99 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 681 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4950 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A246056 %C line): `a(n) == 1 (mod 3)` when `n = 2 m` and the base-3 representation of `m` contains no digit `2`
(`m` in A005836), and `a(n) == 0 (mod 3)` otherwise. Checked for `n <= 300` (work/q15.py). -/
@[category research solved, AMS 11]
theorem mod_three (n : ℕ) :
    a n ≡ (if Even n ∧ 2 ∉ Nat.digits 3 (n / 2) then 1 else 0) [ZMOD 3] := by
  sorry

end OeisA246056
