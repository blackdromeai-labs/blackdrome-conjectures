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
# Conjectures associated with A212334

A212334 (offset 0): number of words with each letter of a 4-letter alphabet n times, first letter 'a' (or empty), neighbours equal or adjacent in the alphabet; a(n) = Sum_{k=0..n-1} binomial(n,k) binomial(n-1,k) binomial(n+k-1,k)^2 for n >= 1: 1, 1, 9, 163, 3593, ...

*References:*
- [A212334](https://oeis.org/A212334)
-/

@[expose] public section

namespace OeisA212334

/-- A212334 (offset 0): `a(0) = 1` and `a(n) = Sum_(k=0..n-1) binomial(n,k) * binomial(n-1,k) * binomial(n+k-1,k)^2` for `n >= 1`
(Peter Bala's formula in the entry). -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ k ∈ Finset.range n, n.choose k * (n - 1).choose k * (n + k - 1).choose k ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 9 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 163 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3593 := by decide +kernel

/-- Conjecture 1 (Peter Bala, OEIS A212334): `a(p) == 1 (mod p^5)` for all primes `p >= 5` (checked for `p <= 200`). -/
@[category research solved, AMS 11]
theorem a_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) : a p ≡ 1 [MOD p ^ 5] := by
  sorry

/-- Conjecture 2 (Peter Bala, Oct 13 2022): for `r >= 2` and all primes `p >= 5`, `a(p^r) == a(p^(r-1)) (mod p^(3r+3))`
(checked for `p^r <= 125`). -/
@[category research open, AMS 11]
theorem a_pow (p r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 ≤ r) :
    a (p ^ r) ≡ a (p ^ (r - 1)) [MOD p ^ (3 * r + 3)] := by
  sorry

end OeisA212334
