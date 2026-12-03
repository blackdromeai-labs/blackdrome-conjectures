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
# Conjectures associated with A034171

A034171 (offset 0): a(n) = 3^n (3n+1)!!!/(n+1)!: 1, 6, 42, 315, 2457, 19656, ...

*References:*
- [A034171](https://oeis.org/A034171)
-/

@[expose] public section

namespace OeisA034171

/-- A034171 (offset 0): `a(n) = 9^n / (n+1) * binomial(n+1/3, n)`, i.e. `a(n) = prod_{j=1..n} 3(3j+1) / (n+1)!`
(from the recurrence `(n+1) a(n) = 3 (3n+1) a(n-1)`, `a(0) = 1`). -/
def a (n : ℕ) : ℕ := (∏ j ∈ Finset.range n, 3 * (3 * (j + 1) + 1)) / (n + 1).factorial

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 42 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 315 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2457 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 19656 := by decide +kernel

/-- Conjecture (Peter Bala, OEIS A034171): "working with an offset of 1" (`c(m) = a(m-1)`),
`c(p m) == c(m) (mod p^2)` for primes `p == 1 (mod 3)` and all `m >= 1` except those of the form
`m = j p + k` with `0 <= j <= (p-1)/3`, `1 <= k <= (p-1)/3`.
This is FALSE as stated: `p = 7`, `m = 50 = 7*7 + 1` is not an exception but
`c(350) - c(50) == 14 (mod 49)` (also `m = 51`, `57`). -/
@[category research solved, AMS 11]
theorem a_mul_prime (p m : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) (hm : 0 < m)
    (hexc : ¬ ∃ j k : ℕ, j ≤ (p - 1) / 3 ∧ 1 ≤ k ∧ k ≤ (p - 1) / 3 ∧ m = j * p + k) :
    a (p * m - 1) ≡ a (m - 1) [MOD p ^ 2] := by
  sorry

end OeisA034171
