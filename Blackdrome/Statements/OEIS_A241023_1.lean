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
# Conjectures associated with A241023

A241023: a(n) = Sum_{k=0..n} (-1)^(n-k) 2^k C(2k,k) C(n+k-1,n-k) (a(0)=1; central terms of A102413): 1, 4, 16, 76, 384, 2004, 10672, 57628, ...

*References:*
- [A241023](https://oeis.org/A241023)
-/

@[expose] public section

namespace OeisA241023

/-- A241023: a(n) = Sum_{k=0..n} (-1)^(n-k) 2^k C(2k,k) C(n+k-1,n-k) (a(0)=1; central terms of A102413). -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k) * 2 ^ k * ((2 * k).choose k : ℤ) * ((n + k - 1).choose (n - k) : ℤ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 76 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 384 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2004 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 10672 := by decide +kernel

/-- Conjecture (Peter Bala, Apr 16 2024 / Sep 18 2024 %F line): the supercongruence `a(n*p^r) == a(n*p^(r-1)) (mod p^(3*r))` holds for all
primes `p >= 5` and all positive integers `n`, `r`. Checked for primes 5 <= p < 60 whenever n*p^r <= 400 (work/y1.py). -/
@[category research solved, AMS 11]
theorem supercongruence (p : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OeisA241023
