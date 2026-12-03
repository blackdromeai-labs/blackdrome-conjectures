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
# Conjectures associated with A333473

A333473: a(n) = [x^n] (S(x/(1+x)))^n, S = large Schroeder g.f.: 1, 2, 12, 92, 752, 6352, ...

*References:*
- [A333473](https://oeis.org/A333473)
-/

@[expose] public section

namespace OeisA333473

/-- `cf M j = [t^j] ((1+t)/(1-t))^M = Sum_(i=0..j) binomial(M,i) * binomial(M+j-i-1, j-i)` (for `M >= 1`). -/
def cf (M j : ℕ) : ℕ := ∑ i ∈ Finset.range (j + 1), M.choose i * (M + j - i - 1).choose (j - i)

/-- `u s m n = [x^m] S(x)^n` for the large Schroeder o.g.f. `S` (`n >= 1`), by Lagrange inversion:
`[x^m] S(x)^N = N/(m+N) * [t^m] ((1+t)/(1-t))^(m+N)`. -/
def u (m N : ℕ) : ℕ := N * cf (m + N) m / (m + N)

/-- A333473: `a(n) = [x^n] (S(x/(1+x)))^n`, `S` the large Schroeder o.g.f.
`a(n) = Sum_(j=1..n) (-1)^(n-j) binomial(n-1, n-j) [y^j] S(y)^n` for `n >= 1`, `a(0) = 1`. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 1 else
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - j) * ((n - 1).choose (n - j) : ℤ) * (u j n : ℤ)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 92 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 752 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6352 := by decide +kernel

/-- Conjecture (OEIS A333473): the supercongruences `a(n p^k) == a(n p^(k-1)) (mod p^(2k))` hold for all primes `p >= 5` and
all positive integers `n`, `k` (checked here for `n p^k <= 130`, `p <= 60`). -/
@[category research solved, AMS 11]
theorem a_super (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD p ^ (2 * k)] := by
  sorry

end OeisA333473
