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
# Conjectures associated with A375179

a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(2*n, k)^3.

*References:*
- [A375179](https://oeis.org/A375179)
-/

@[expose] public section

namespace OeisA375179

/-- `A375179` generalised: `b m n = Σ_{k=0}^{n-1} (-1)^(n+k+1) C(2n, k)^(2m+1)`. The OEIS sequence is `b 1`. -/
def b (m n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1) ^ (n + k + 1) * (Nat.choose (2 * n) k : ℤ) ^ (2 * m + 1)

/-- The sequence A375179: `a(n) = Σ_{k=0}^{n-1} (-1)^(n+k+1) C(2n,k)^3`. -/
def a (n : ℕ) : ℤ := b 1 n

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 63 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3160 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 154175 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A375179 comments): for a positive integer `m` and primes `p ≥ 2m+5`,
`b_m(p) ≡ 1 (mod p^(2m+3))` (for `m = 1`: `a(p) ≡ 1 (mod p^5)` for `p ≥ 7`), and for `r ≥ 2`,
`b_m(p^r) ≡ b_m(p^(r-1)) (mod p^(3r+2m+1))`.
Checked for `m ≤ 3`, `p < 400` (`r = 1`) and `p < 40`, `p^r ≤ 700` (`r = 2, 3`). -/
@[category research solved, AMS 11]
theorem b_prime_supercongruence (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (h : 2 * m + 5 ≤ p) :
    b m p ≡ 1 [ZMOD (p : ℤ) ^ (2 * m + 3)] := by
  sorry

/-- The prime-power part of the same conjecture. -/
@[category research open, AMS 11]
theorem b_prime_power_supercongruence (m p r : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (h : 2 * m + 5 ≤ p)
    (hr : 2 ≤ r) :
    b m (p ^ r) ≡ b m (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 2 * m + 1)] := by
  sorry

end OeisA375179
