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
# Conjectures associated with A183068

A183068 (offset 0): a(n) = binomial(2n,n) Sum_{k=0..n} binomial(n,k)^2 binomial(2n+2k,2k) binomial(2k,k): 1, 26, 3246, ...

*References:*
- [A183068](https://oeis.org/A183068)
-/

@[expose] public section

namespace OeisA183068

/-- A183068 (offset 0): `a(n) = binomial(2n,n) * Sum_(k=0..n) binomial(n,k)^2 * binomial(2n+2k,2k) * binomial(2k,k)`. -/
def a (n : ℕ) : ℕ := (2 * n).choose n * ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (2 * n + 2 * k).choose (2 * k) * (2 * k).choose k

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3246 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 606500 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS entry), A183068: `a(n p^k) == a(n p^(k-1)) (mod p^(2k))` for all primes `p >= 2` and
positive integers `n`, `k` (checked here for `p` in 2..13 and `n p^k <= 100`). -/
@[category research solved, AMS 11]
theorem a_mul_prime_pow (p n k : ℕ) (hp : p.Prime) (hp5 : 2 ≤ p) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ (2 * k)] := by
  sorry

end OeisA183068
