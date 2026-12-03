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
# Conjectures associated with A246437

A246437: expansion of (1/2)(1/(x+1)+1/sqrt(-3x^2-2x+1)): 1, 0, 2, 3, 10, 25, ...

*References:*
- [A246437](https://oeis.org/A246437)
-/

@[expose] public section

namespace OeisA246437

/-- Central trinomial coefficient `A002426(n) = Sum_(k=0..n/2) C(n,2k) C(2k,k)`. -/
def tri (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n / 2 + 1), (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

/-- A246437: `a n = ((-1)^n + A002426(n)) / 2`, the expansion of `(1/(x+1) + 1/sqrt(1-2x-3x^2))/2`. -/
def a (n : ℕ) : ℤ := ((-1) ^ n + tri n) / 2

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 25 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 71 := by decide +kernel

/-- Conjecture (Peter Bala, A246437 %C line): the supercongruence `a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k))` holds for all
primes `p >= 5` and all positive integers `n`, `k`. Checked for primes 5 <= p < 70 whenever n*p^k <= 150 (work/z3.py). -/
@[category research solved, AMS 11]
theorem supercongruence (p : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (2 * k)] := by
  sorry

end OeisA246437
