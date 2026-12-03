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
# Conjectures associated with A357509

a(n) = 2*binomial(3n,n) - 9*binomial(2n,n).

*References:*
- [A357509](https://oeis.org/A357509)
-/

@[expose] public section

namespace OeisA357509

/-- `A357509`: `a(n) = 2 * binomial(3n, n) - 9 * binomial(2n, n)`. -/
def a (n : ℕ) : ℤ := 2 * (Nat.choose (3 * n) n : ℤ) - 9 * (Nat.choose (2 * n) n : ℤ)

@[category test, AMS 11]
theorem a_0 : a 0 = -7 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = -12 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -24 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = -12 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 360 := by decide +kernel

/-- Conjecture (OEIS A357509 comments): the stronger supercongruence `a(p) ≡ a(1) (mod p^5)` holds for
all primes `p ≥ 7`. Checked for all primes `7 ≤ p < 3000`. -/
@[category research solved, AMS 11]
theorem a_prime_supercongruence (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    a p ≡ a 1 [ZMOD (p : ℤ) ^ 5] := by
  sorry

end OeisA357509
