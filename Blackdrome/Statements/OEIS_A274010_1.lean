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
# Conjectures associated with A274010

Boris Stechkin function: `a(n)` is the number of `m` with `2 ≤ m ≤ n` and
`⌊n(m-1)/m⌋` divisible by `m-1`.

*References:*
- [A274010](https://oeis.org/A274010)
-/

@[expose] public section

namespace OeisA274010

/-- `a n` is the number of `m` with `2 ≤ m ≤ n` such that `m - 1` divides `⌊n (m-1) / m⌋`.
(OEIS offset 0; the empty count gives `a 0 = a 1 = 0`.) -/
def a (n : ℕ) : ℕ := ((Finset.Icc 2 n).filter fun m => (m - 1) ∣ n * (m - 1) / m).card

@[category test, AMS 11]
theorem a_two : a 2 = 1 := by decide

@[category test, AMS 11]
theorem a_three : a 3 = 2 := by decide

@[category test, AMS 11]
theorem a_six : a 6 = 4 := by decide

@[category test, AMS 11]
theorem a_ten : a 10 = 5 := by decide

/-- Conjecture (Ridouane Oudra, Feb 28 2020, OEIS A274010 %F):
`a(n) = tau(n) + tau(n-1) - 2` for `n ≥ 2`, where `tau` is the number of divisors.
Verified computationally for `2 ≤ n < 3000`; a standard divisor-counting argument
(`⌊n(m-1)/m⌋ = n - ⌈n/m⌉`) should prove it. -/
@[category research solved, AMS 11]
theorem a274010_tau (n : ℕ) (hn : 2 ≤ n) :
    a n = n.divisors.card + (n - 1).divisors.card - 2 := by
  sorry

end OeisA274010
