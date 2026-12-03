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
# Conjectures associated with A000033

a(n) = A058087(n,n-2).

*References:*
- [A000033](https://oeis.org/A000033)
-/

@[expose] public section

namespace OeisA000033

/-- A000033: `a(n) = n ∑_{k=0}^{n-2} (-1)^k (2n-3-2k) (n-k-2)! C(2n-k-3, k)` (offset 1; `a 1 = 0`;
equal to `A058087(n, n-2)`; formula from the entry's SageMath line, checked against the listed data). -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * ∑ k ∈ Finset.range (n - 1), (-1) ^ k * ((2 * n : ℤ) - 3 - 2 * k) *
    ((n - k - 2).factorial : ℤ) * (Nat.choose (2 * n - k - 3) k : ℤ)

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 40 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 210 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1477 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 11672 := by decide +kernel

/-- Conjecture (A000033 %F line, Mark van Hoeij, Jun 10 2019): `a(n) + 2 a(n+p) + a(n+2p)` is divisible by `p`
for any prime `p`. Checked for `n ≥ 1`, primes `p < 200`, `n + 2p < 420`. -/
@[category research solved, AMS 11]
theorem a_dvd_prime (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (p : ℤ) ∣ a n + 2 * a (n + p) + a (n + 2 * p) := by
  sorry

end OeisA000033
