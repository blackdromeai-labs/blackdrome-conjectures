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
# Conjectures associated with A057015

Numbers k such that k^2+1, k^2+3, k^2+7 and k^2+9 are all primes: 2, 10, 1420, ...

*References:*
- [A057015](https://oeis.org/A057015)
-/

@[expose] public section

namespace OeisA057015

/-- The set of `k` such that `k^2+1`, `k^2+3`, `k^2+7`, `k^2+9` are all prime (A057015). -/
def S : Set ℕ := {k | (k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime ∧ (k ^ 2 + 7).Prime ∧ (k ^ 2 + 9).Prime}

@[category test, AMS 11]
theorem two_mem : 2 ∈ S := by
  unfold S; decide +kernel

@[category test, AMS 11]
theorem ten_mem : 10 ∈ S := by
  unfold S; decide +kernel

@[category test, AMS 11]
theorem fourteen_twenty_not_mem : 20 ∉ S := by
  unfold S; decide +kernel

/-- Conjecture (A057015 %C line): all terms after the first (`k = 2`) are divisible by 10
(terms: 2, 10, 1420, ...). -/
@[category research solved, AMS 11]
theorem dvd_ten (k : ℕ) (hk : k ∈ S) (h2 : 2 < k) : 10 ∣ k := by
  sorry

end OeisA057015
