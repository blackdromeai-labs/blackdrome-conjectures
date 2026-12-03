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
# Conjectures associated with A083451

(n concatenated n times) - n^n: 0, 18, 306, 4188, 52430, ...

*References:*
- [A083451](https://oeis.org/A083451)
-/

@[expose] public section

namespace OeisA083451

/-- `cat n k` is the decimal concatenation of `k` copies of `n`. -/
def cat (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cat n k * 10 ^ (Nat.digits 10 n).length + n

/-- A083451: `a(n) = (n concatenated n times) - n^n` (offset 1), as an integer. -/
def a (n : ℕ) : ℤ := (cat n n : ℤ) - (n : ℤ) ^ n

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 306 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4188 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 52430 := by decide +kernel

/-- Conjecture (Amarnath Murthy, A083451 %C line): all terms are positive for `n > 1`. -/
@[category research solved, AMS 11]
theorem a_pos (n : ℕ) (hn : 2 ≤ n) : 0 < a n := by
  sorry

end OeisA083451
