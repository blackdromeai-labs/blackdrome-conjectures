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
# Conjectures associated with A339946

A339946: a(n) = [x^n] 1/Legendre_P(n,(1 - x)/(1 + x)): 2, 24, 812, 52920, 5635002, ...

*References:*
- [A339946](https://oeis.org/A339946)
-/

@[expose] public section

namespace OeisA339946

/-- `pc n i = [x^i] P_n((1-x)/(1+x))`, where `P_n` is the Legendre polynomial
(`P_n((1-x)/(1+x)) = Sum_(k=0..n) C(n,k) C(n+k,k) (-x/(1+x))^k`). -/
def pc (n i : ℕ) : ℤ :=
  if i = 0 then 1 else ∑ k ∈ Finset.Icc 1 (min n i), (-1) ^ i * (n.choose k : ℤ) * ((n + k).choose k : ℤ) * ((i - 1).choose (i - k) : ℤ)

/-- Append the next coefficient of `1 / P_n((1-x)/(1+x))` to the list of the coefficients found so far. -/
def invStep (n : ℕ) (l : List ℤ) : List ℤ :=
  let m := l.length
  l ++ [-∑ i ∈ Finset.Icc 1 m, pc n i * l.getD (m - i) 0]

/-- `am m n = [x^(m*n)] 1 / P_n((1-x)/(1+x))`. -/
def am (m n : ℕ) : ℤ := ((List.range (m * n)).foldl (fun l _ => invStep n l) [1]).getD (m * n) 0

/-- A339946: `a n = [x^n] 1 / P_n((1-x)/(1+x))` (OEIS offset 1). -/
def a (n : ℕ) : ℤ := am 1 n

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 812 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 52920 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5635002 := by decide +kernel

/-- Conjecture (Peter Bala, A339946 %C line): the supercongruence `a(n*p^k) == a(n*p^(k-1)) (mod p^(3*k))` holds for all
primes `p >= 5` and all positive integers `n`, `k`. Checked for primes 5 <= p < 60 whenever n*p^k <= 130 (work/z1.py). -/
@[category research solved, AMS 11]
theorem supercongruence (p : ℕ) (hp : p.Prime) (hp3 : 5 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (3 * k)] := by
  sorry

end OeisA339946
