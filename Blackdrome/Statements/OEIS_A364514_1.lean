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
# Conjectures associated with A364514

A364514: a(n) = Sum_{k=0..n} (-1)^k C(n-1,n-k)^2 C(n+1,k) for n >= 1, a(0) = 1: 1, -2, 0, 16, 0, -252, 0, 4800, ...

*References:*
- [A364514](https://oeis.org/A364514)
-/

@[expose] public section

namespace OeisA364514

/-- A364514: a(n) = Sum_{k=0..n} (-1)^k C(n-1,n-k)^2 C(n+1,k) for n >= 1, a(0) = 1. -/
def a (n : ℕ) : ℤ := if n = 0 then 1 else ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n - 1).choose (n - k) : ℤ) ^ 2 * ((n + 1).choose k : ℤ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = -2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = -252 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 0 := by decide +kernel

/-- Conjecture (Peter Bala, A364514 %F line): the supercongruence `a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r))` holds for all
primes `p >= 5` and all positive integers `n`, `r`. Checked for primes 5 <= p < 60 whenever n*p^r <= 400 (a(n)=0 for even n >= 2, so only odd n p^r matter) (work/y1.py). -/
@[category research solved, AMS 11]
theorem supercongruence (p : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OeisA364514
