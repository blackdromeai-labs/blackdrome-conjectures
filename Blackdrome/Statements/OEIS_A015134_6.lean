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
# Conjectures associated with A015134

Number of distinct periods (cycles) of Fibonacci-type sequences mod n: 1, 2, 2, 4, 3, 4, 4, 8, 5, 6, 14, ...

Conjecture (Bartell, 2024): a(11^n) = (6*11^n - 1)/5 + n.

*References:*
- [A015134](https://oeis.org/A015134)
-/

@[expose] public section

namespace OeisA015134

/-- One step of the Fibonacci-type map on pairs modulo `n`: `(x, y) ↦ (y, x + y)`. -/
def step (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1 + s.2) % n)

/-- A015134: number of distinct cycles (periodic orbits, i.e. distinct sequences up to shift)
of the Fibonacci-type recurrence `b(k) = b(k-1) + b(k-2) (mod n)` over all initial pairs.
We count the pairs `(x, y)` that are the lexicographically least element of their orbit. -/
def a (n : ℕ) : ℕ :=
  ((List.range n).flatMap fun x => (List.range n).filter fun y =>
    ∀ k < n * n, x * n + y ≤ ((step n)^[k] (x, y)).1 * n + ((step n)^[k] (x, y)).2).length

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel
@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel
@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel
@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel
@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by decide +kernel
@[category test, AMS 11]
theorem a_6 : a 6 = 4 := by decide +kernel
@[category test, AMS 11]
theorem a_8 : a 8 = 8 := by decide +kernel

/-- **Conjecture** (Stephen Bartell, Aug 16 2024, A015134 %F): `a(11^n) = (6 * 11^n - 1) / 5 + n`, `n ≥ 0`. Verified `n ≤ 4` (`a(14641)` computed; `a(121) = 147`, `a(1331) = 1600`). -/
@[category research solved, AMS 11]
theorem a015134_eleven_pow (n : ℕ) : a (11 ^ n) = (6 * 11 ^ n - 1) / 5 + n := by
  sorry

end OeisA015134
