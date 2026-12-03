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
# Conjectures associated with A121860

A121860: a(n) = Sum_{d|n} n!/(d!*(n/d)!): 1, 2, 2, 8, 2, 122, 2, 1682, ...

*References:*
- [A121860](https://oeis.org/A121860)
-/

@[expose] public section

namespace OeisA121860

/-- A121860: `a(n) = Sum_(d | n) n! / (d! * (n/d)!)` for `n >= 1`. -/
def a (n : ℕ) : ℕ := ∑ d ∈ Nat.divisors n, Nat.factorial n / (Nat.factorial d * Nat.factorial (n / d))

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 122 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1682 := by decide +kernel

/-- Conjecture (Peter Bala, A121860 %C line, Aug 08 2025): for every integer `k >= 3` the sequence `a(n)` taken modulo `k`
eventually becomes constant equal to `2`. (Checked: for `3 <= k < 80` the last `n < 1200` with `a(n) != 2 (mod k)` is `< k`;
the d = 1 and d = n terms contribute `1 + 1`, so the claim is that all other divisor terms are eventually `== 0 (mod k)`.) -/
@[category research solved, AMS 11]
theorem eventually_two_mod (k : ℕ) (hk : 3 ≤ k) : ∃ N : ℕ, ∀ n ≥ N, a n ≡ 2 [MOD k] := by
  sorry

end OeisA121860
