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
# Conjectures associated with A335024

A335024 (offset 1): ratios of consecutive terms of A056612, A056612(n) = gcd(n!, n!*H_n): 1, 1, 2, 1, 18, 1, 4, 1, 10, 1, 12, 1, 14, 15, ...

*References:*
- [A335024](https://oeis.org/A335024)
-/

@[expose] public section

namespace OeisA335024

/-- `A056612(n) = gcd(n!, n! * (1 + 1/2 + ... + 1/n))`; the integer `n! * H_n` is `Sum_(k=1..n) n!/k`. -/
def g (n : ℕ) : ℕ := Nat.gcd n.factorial (∑ k ∈ Finset.Icc 1 n, n.factorial / k)

/-- A335024 (offset 1): `a(n) = A056612(n+1) / A056612(n)`. -/
def a (n : ℕ) : ℕ := g (n + 1) / g n

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 10 := by decide +kernel

/-- Conjecture 1 (OEIS A335024): `a(n) = 1` if and only if `n + 1 = p^k` for some prime `p` and some positive integer `k < p`.
This is FALSE as stated: `n = 624` (`n + 1 = 5^4`, `4 < 5`) has `a(624) = 5`, and `n = 2400` (`n + 1 = 7^4`) has `a(2400) = 7`. -/
@[category research solved, AMS 11]
theorem a_eq_one_iff (n : ℕ) (hn : 1 ≤ n) :
    a n = 1 ↔ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ k < p ∧ n + 1 = p ^ k := by
  sorry

end OeisA335024
