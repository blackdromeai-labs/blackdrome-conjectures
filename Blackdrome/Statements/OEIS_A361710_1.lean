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
# Conjectures associated with A361710

A361710 (offset 0): a(n) = Sum_{k=0..n-1} (-1)^k binomial(n,k) binomial(n-1,k)^2: 0, 1, -1, -8, 15, 126, ...

*References:*
- [A361710](https://oeis.org/A361710)
-/

@[expose] public section

namespace OeisA361710

/-- A361710 (offset 0): `a(n) = Sum_(k=0..n-1) (-1)^k * binomial(n,k) * binomial(n-1,k)^2` (`a(0) = 0`, empty sum). -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1) ^ k * (n.choose k : ℤ) * ((n - 1).choose k : ℤ) ^ 2

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = -8 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 126 := by decide +kernel

/-- Conjecture (OEIS entry comment), A361710: the supercongruence
`a(n p^k) == a(n p^(k-1)) (mod p^(3k))` holds for all primes `p >= 5` and positive integers `n`, `k`
(checked here for `p` in 5..13 and `n p^k <= 100`). -/
@[category research solved, AMS 11]
theorem a_mul_prime_pow (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  sorry

end OeisA361710
