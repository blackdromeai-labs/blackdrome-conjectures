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
# Conjectures associated with A400454

Numbers k such that (2^k-1)*2^(k+3)+1 is a prime.

*References:*
- [A400454](https://oeis.org/A400454)
-/

@[expose] public section

namespace OeisA400454

/-- `N k = (2^k - 1) · 2^(k+3) + 1` (A400454 lists the `k` for which `N k` is prime). -/
def N (k : ℕ) : ℕ := (2 ^ k - 1) * 2 ^ (k + 3) + 1

@[category test, AMS 11]
theorem N_one : N 1 = 17 := by decide +kernel
@[category test, AMS 11]
theorem prime_N_one : (N 1).Prime ∧ (2 : ℤ) ^ ((N 1 - 1) / 4) ≡ -1 [ZMOD (N 1)] := by
  unfold N; norm_num [Int.ModEq]

/-- Conjecture (A400454 %C line): if `2^((N-1)/4) ≡ -1 (mod N)` for `N = N(k)`, then `N` is prime.
Verified for `1 ≤ k ≤ 1500`: the congruence holds exactly for the `k` with `N(k)` prime. -/
@[category research solved, AMS 11]
theorem prime_of_modEq (k : ℕ) (hk : 1 ≤ k) (h : (2 : ℤ) ^ ((N k - 1) / 4) ≡ -1 [ZMOD (N k)]) :
    (N k).Prime := by
  sorry

end OeisA400454
