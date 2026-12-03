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
# Conjectures associated with A032312

"EGJ" (unordered, element, labeled) transform of 2,2,2,2...

*References:*
- [A032312](https://oeis.org/A032312)
-/

@[expose] public section

namespace OeisA032312

/-- Auxiliary: `b n i` is the weighted count of ways to choose a set of distinct parts `≤ i` summing to `n`,
each choice weighted by the multinomial `n! / ∏ k!`; so `∑ b n n x^n / n! = ∏ (1 + x^k/k!)`. -/
def b : ℕ → ℕ → ℕ
  | n, 0 => if n = 0 then 1 else 0
  | n, i + 1 => b n i + (if i + 1 ≤ n then b (n - (i + 1)) i * n.choose (i + 1) else 0)

/-- A032312: `a(n) = n! [x^n] ∏_{k ≥ 1} (1 + x^k/k!)^2` (the "EGJ" transform of `2, 2, 2, …`). -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), b j j * b (n - j) (n - j) * n.choose j

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 48 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 162 := by decide +kernel

/-- Conjecture (A032312 %C line): the Gauss congruences `a(n p^k) ≡ a(n p^(k-1)) (mod p^k)` hold for all primes `p`
and positive integers `n`, `k`. Checked exactly for `n p^k ≤ 400`. -/
@[category research solved, AMS 11]
theorem a_gauss (p n k : ℕ) (hp : p.Prime) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ k] := by
  sorry

end OeisA032312
