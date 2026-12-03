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
# Conjectures associated with A255672

A255672: a(n) = [x^n] Prod_{k>=1} 1/(1-x^k)^(k*n): 1, 1, 7, 37, 215, 1251, 7459, 44885, ...

*References:*
- [A255672](https://oeis.org/A255672)
-/

@[expose] public section

namespace OeisA255672

/-- `sigma_2(k)`. -/
def sig2 (k : ℕ) : ℤ := ∑ d ∈ Nat.divisors k, (d : ℤ) ^ 2

/-- Exponent coefficients `c k = sigma_2(k)`. -/
def c (k : ℕ) : ℤ := sig2 k

/-- Append the next coefficient `f j` of `exp(m * Sum_(k>=1) c(k) x^k / k)` to `[f 0, ..., f (j-1)]` using
`j * f(j) = m * Sum_(k=1..j) c(k) f(j-k)` (exact integer division). -/
def step (m : ℕ) (l : List ℤ) : List ℤ :=
  let j := l.length
  l ++ [((m : ℤ) * ∑ k ∈ Finset.Icc 1 j, c k * l.getD (j - k) 0) / j]

/-- `a n = [x^n] exp(n * Sum_(k>=1) c(k) x^k / k)`. -/
def a (n : ℕ) : ℤ := ((List.range n).foldl (fun l _ => step n l) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 37 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 215 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1251 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 7459 := by decide +kernel

/-- Conjecture (Peter Bala, A255672 %C line): the supercongruence `a(n*p^k) == a(n*p^(k-1)) (mod p^(2*k))` holds for all
primes `p >= 3` and all positive integers `n`, `k`. Here a(n) = [x^n] Prod_{k>=1} 1/(1-x^k)^(k*n), i.e. Prod_{k>=1} (1-x^k)^(-k n) = exp(n Sum_(m>=1) sigma_2(m) x^m/m). The OEIS entry states this as a conjecture (stronger than the proved mod p^k version). Checked for primes 3 <= p < 70 whenever n*p^k <= 150 (work/z3.py). -/
@[category research solved, AMS 11]
theorem supercongruence (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (2 * k)] := by
  sorry

end OeisA255672
