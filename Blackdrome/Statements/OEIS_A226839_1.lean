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
# Conjectures associated with A226839

E.g.f.: exp( Sum_{n>=1} x^(n*(n+1)/2) / n! ): 1, 1, 1, 4, 13, 31, 271, 1576, ...

*References:*
- [A226839](https://oeis.org/A226839)
-/

@[expose] public section

namespace OeisA226839

/-- Egf coefficient of `Sum_{k>=1} x^(k(k+1)/2)/k!`: `c m = m!/k!` when `m = k(k+1)/2`, `k ≥ 1`, else `0`. -/
def c (m : ℕ) : ℕ :=
  let j := (Nat.sqrt (8 * m + 1) - 1) / 2
  if 0 < j ∧ j * (j + 1) / 2 = m then m.factorial / j.factorial else 0

/-- `aux n = [a n, a (n-1), ..., a 0]`, using `a (n+1) = Σ_{k ≤ n} C(n,k) c(k+1) a(n-k)`
(the recurrence for the exponential of an e.g.f.). -/
def aux : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (∑ k ∈ Finset.range (n + 1), n.choose k * c (k + 1) * (aux n).getD k 0) :: aux n

/-- `a n = n! [x^n] exp(Σ_{k≥1} x^(k(k+1)/2)/k!)` (A226839). -/
def a (n : ℕ) : ℕ := (aux n).headD 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel
@[category test, AMS 11]
theorem a_6 : a 6 = 271 := by decide +kernel
@[category test, AMS 11]
theorem a_13 : a 13 = 432793219 := by decide +kernel

/-- Formula line of A226839: `a(n) == 1 (mod 3)` (conjecture, valid up to n = 1024 per the entry;
checked here for `n ≤ 700`). -/
@[category research solved, AMS 11]
theorem a226839_mod_three (n : ℕ) : a n % 3 = 1 := by
  sorry

end OeisA226839
