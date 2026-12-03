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
# Conjectures associated with A359842

A359842 (offset 0): a(n) = Sum_{k=0..n} binomial(n k, n+k): 1, 0, 1, 90, 13690, ...

*References:*
- [A359842](https://oeis.org/A359842)
-/

@[expose] public section

namespace OeisA359842

/-- A359842 (offset 0): `a(n) = Sum_(k=0..n) binomial(n*k, n+k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), (n * k).choose (n + k)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 90 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 13690 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS %F, A359842), part 1: `a(2^k) == 0 (mod 2^(k-1))` for `k >= 2`
(checked for `2^k <= 128`). -/
@[category research solved, AMS 11]
theorem a_two_pow (k : ℕ) (hk : 2 ≤ k) : a (2 ^ k) ≡ 0 [MOD 2 ^ (k - 1)] := by
  sorry

/-- Part 2: `a(3^k) == 0 (mod 3^(k+2))` for `k >= 2` (checked for `3^k <= 81`). -/
@[category research open, AMS 11]
theorem a_three_pow (k : ℕ) (hk : 2 ≤ k) : a (3 ^ k) ≡ 0 [MOD 3 ^ (k + 2)] := by
  sorry

/-- Part 3: `a(p^k) == 0 (mod p^(k+1))` for all primes `p >= 5` and `k >= 1` (checked for `p^k <= 130`). -/
@[category research open, AMS 11]
theorem a_prime_pow (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hk : 1 ≤ k) : a (p ^ k) ≡ 0 [MOD p ^ (k + 1)] := by
  sorry

end OeisA359842
