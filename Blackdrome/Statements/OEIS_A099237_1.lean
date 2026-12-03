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
# Conjectures associated with A099237

A099237 (offset 0): a(n) = Sum_{k=0..n} binomial(n(n-k),k): 1, 1, 3, 10, 45, 251, ...

*References:*
- [A099237](https://oeis.org/A099237)
-/

@[expose] public section

namespace OeisA099237

/-- A099237 (offset 0): `a(n) = Sum_(k=0..n) binomial(n*(n-k), k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (n * (n - k)).choose k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 45 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 251 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS %F, A099237): `a(2^k) == 1 (mod 2^k)`, `a(3^k) == 1 (mod 3^(k+1))`, and
`a(p^k) == 1 (mod p^(k+1))` for all primes `p >= 5`. Here for `p = 2` we state the congruence mod `2^k`,
and for odd primes mod `p^(k+1)` (checked for `p^k <= 130`). -/
@[category research solved, AMS 11]
theorem a_two_pow (k : ℕ) : a (2 ^ k) ≡ 1 [MOD 2 ^ k] := by
  sorry

/-- Odd prime part of the conjecture: `a(p^k) == 1 (mod p^(k+1))` for odd primes `p`. -/
@[category research open, AMS 11]
theorem a_odd_prime_pow (p k : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) : a (p ^ k) ≡ 1 [MOD p ^ (k + 1)] := by
  sorry

end OeisA099237
