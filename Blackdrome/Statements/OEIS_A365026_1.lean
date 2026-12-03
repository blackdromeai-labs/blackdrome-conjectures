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
# Conjectures associated with A365026

a(n) = (5n)!(9n/2)!(n/2)!/((2n)!^2 (5n/2)!^2 n!) = Sum_{j=0..2n} binomial(5n, 2n-j)^2 binomial(n+j-1, j).

*References:*
- [A365026](https://oeis.org/A365026)
-/

@[expose] public section

namespace OeisA365026

/-- A365026, via the binomial-sum formula in the OEIS entry. -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (5 * n) (2 * n - j)) ^ 2 * Nat.choose (n + j - 1) j

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 126 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 79380 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A365026 comments): the supercongruences
`a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r))` hold for all primes `p ≥ 5` and all positive integers `n`, `r`.
Checked for all `n p^r ≤ 150`, primes `5 ≤ p < 60`. -/
@[category research solved, AMS 11]
theorem a_supercongruence (p n r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OeisA365026
