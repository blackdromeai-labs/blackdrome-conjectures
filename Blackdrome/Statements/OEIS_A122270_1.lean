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
# Conjectures associated with A122270

Numbers m such that the numerator of the Bernoulli number B(m) is divisible by a cube: 2*5^3=250, ...

*References:*
- [A122270](https://oeis.org/A122270)
-/

@[expose] public section

namespace OeisA122270

/-- The ten-digit-style predicate is not needed here: we use Mathlib's Bernoulli numbers
`bernoulli n : ℚ` (with `B 1 = -1/2`). `Regular p` is Kummer's criterion for a regular prime:
`p` divides none of the numerators of `B_j` for even `2 ≤ j ≤ p - 3`. -/
def Regular (p : ℕ) : Prop :=
  p.Prime ∧ ∀ j, Even j → 2 ≤ j → j ≤ p - 3 → ¬ (p : ℤ) ∣ (bernoulli j).num

@[category test, AMS 11]
theorem num_B10 : (bernoulli 10).num = 5 := by decide +kernel

@[category test, AMS 11]
theorem num_B12 : (bernoulli 12).num = -691 := by decide +kernel

@[category test, AMS 11]
theorem num_B14 : (bernoulli 14).num = 7 := by decide +kernel

/-- Conjecture (A122270 %C line): for every regular prime `p > 3` and `k ≥ 1`, `p^k` divides the
numerator of the Bernoulli number `B(2 p^k)`. (Checked for `p ≤ 47`, `2 p^k ≤ 900`.) -/
@[category research solved, AMS 11]
theorem pow_dvd_num_bernoulli (p k : ℕ) (hp : Regular p) (h3 : 3 < p) (hk : 1 ≤ k) :
    ((p : ℤ) ^ k) ∣ (bernoulli (2 * p ^ k)).num := by
  sorry

/-- Conjecture (A122270 %C line): for a regular prime `p > 3` and `k ≥ 1`, if `m ≥ 2` is even and
`p^k` divides the numerator of `B(m)` then `2 p^k ∣ m`; together with the previous statement, `2 p^k`
is the least index with `p^k ∣ num B(m)`. Fails for irregular primes (e.g. `p = 37`, `m = 32`). -/
@[category research open, AMS 11]
theorem two_mul_pow_dvd_of_dvd_num (p k m : ℕ) (hp : Regular p) (h3 : 3 < p) (hk : 1 ≤ k)
    (hm : Even m) (hm2 : 2 ≤ m) (h : ((p : ℤ) ^ k) ∣ (bernoulli m).num) : 2 * p ^ k ∣ m := by
  sorry

end OeisA122270
