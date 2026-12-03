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
# Conjectures associated with A007820

Stirling numbers of second kind S(2n,n): 1, 1, 7, 90, 1701, 42525, ...

*References:*
- [A007820](https://oeis.org/A007820)
-/

@[expose] public section

namespace OeisA007820

/-- Stirling numbers of the second kind via `S(n+1, k+1) = (k+1) S(n, k+1) + S(n, k)`. -/
def S : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * S n (k + 1) + S n k

/-- A007820: `a(n) = S(2n, n)`. -/
def a (n : ℕ) : ℕ := S (2 * n) n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 90 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1701 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 42525 := by decide +kernel

/-- Conjecture (Peter Bala, Mar 2025), A007820: `a(2n+1)` is divisible by `(2n+1)^2`
(checked `n < 60`). -/
@[category research solved, AMS 11]
theorem a007820_dvd (n : ℕ) : (2 * n + 1) ^ 2 ∣ a (2 * n + 1) := by
  sorry

end OeisA007820
