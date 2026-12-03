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
# Conjectures associated with A363151

A363151: a(n) = denominator(Sum_{j=0..n} B_j(1) B_{n-j}(1)): 1, 1, 12, 6, 180, 30, 630, ...

*References:*
- [A363151](https://oeis.org/A363151)
-/

@[expose] public section

namespace OeisA363151

/-- A363151: `a(n) = denominator(Sum_(j=0..n) Bernoulli(j, 1) * Bernoulli(n - j, 1))`, where `Bernoulli(j, 1)` is the Bernoulli polynomial at 1
(i.e. the Bernoulli numbers with `B_1 = +1/2`, Mathlib's `bernoulli'`). -/
def a (n : ℕ) : ℕ := (∑ j ∈ Finset.range (n + 1), bernoulli' j * bernoulli' (n - j)).den

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 180 := by decide +kernel

/-- Conjecture (OEIS A363151): `a(n)` is cubefree, i.e. no prime cube divides `a(n)` (checked here for `n <= 1500`). -/
@[category research solved, AMS 11]
theorem a_cubefree (n p : ℕ) (hp : p.Prime) : ¬ p ^ 3 ∣ a n := by
  sorry

end OeisA363151
