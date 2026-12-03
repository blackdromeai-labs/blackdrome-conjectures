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
# Conjectures associated with A375180

a(n) = Sum_{k = 0..n-1} (-1)^(n+k+1)*binomial(3*n, k)^3.

*References:*
- [A375180](https://oeis.org/A375180)
-/

@[expose] public section

namespace OeisA375180

/-- A375180 (general form): `b m n = ∑_{k=0}^{n-1} (-1)^(n+k+1) C(3n, k)^(2m+1)`; `a = b 1`. -/
def b (m n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (n + k + 1) * ((3 * n).choose k : ℤ) ^ (2 * m + 1)

/-- A375180: `a(n) = ∑_{k=0}^{n-1} (-1)^(n+k+1) C(3n, k)^3`. -/
def a (n : ℕ) : ℤ := b 1 n

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 215 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 45928 := by decide +kernel

/-- Conjecture (A375180 %C line, supercongruence): `a(p) ≡ 1 (mod p^5)` for all primes `p ≥ 7`.
Checked for primes `7 ≤ p < 400`. -/
@[category research solved, AMS 11]
theorem a_prime (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) : a p ≡ 1 [ZMOD (p : ℤ) ^ 5] := by
  sorry

/-- Conjecture (A375180 %C line): for `r ≥ 2` and primes `p ≥ 5`, `a(p^r) ≡ a(p^(r-1)) (mod p^(3r+3))`.
Checked for `p^r < 400`. -/
@[category research open, AMS 11]
theorem a_prime_pow (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 2 ≤ r) :
    a (p ^ r) ≡ a (p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r + 3)] := by
  sorry

/-- Conjecture (A375180 %C line, generalization): for a positive integer `m` and primes `p ≥ 2m + 5`,
`b_m(p) ≡ 1 (mod p^(2m+3))`. Checked for `m ≤ 3` and `p < 200`. -/
@[category research solved, AMS 11]
theorem b_prime (m p : ℕ) (hm : 0 < m) (hp : p.Prime) (h : 2 * m + 5 ≤ p) :
    b m p ≡ 1 [ZMOD (p : ℤ) ^ (2 * m + 3)] := by
  sorry

end OeisA375180
