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
# Conjectures associated with A097602

`a(1) = 1`, `a(n+1) = a(n) +` (number of squares among `a(1), …, a(n)`).

*References:*
- [A097602](https://oeis.org/A097602)
-/

@[expose] public section

namespace OeisA097602

/-- Auxiliary: `aux n = (a (n+1), number of squares among a 1, …, a (n+1))`. -/
def aux : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let v := (aux n).1 + (aux n).2
    (v, (aux n).2 + if Nat.sqrt v * Nat.sqrt v = v then 1 else 0)

/-- `a n`: `a 1 = 1`, `a (n+1) = a n + #{squares among a 1, …, a n}` (OEIS offset 1). -/
def a (n : ℕ) : ℕ := (aux (n - 1)).1

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 19 := by decide +kernel

/-- Conjecture (OEIS A097602 comment): `a(n) = m^2` for some `n` iff `m mod 3 > 0`.
Checked for the first 300000 terms. -/
@[category research solved, AMS 11]
theorem a097602_squares (m : ℕ) : (∃ n, 1 ≤ n ∧ a n = m ^ 2) ↔ m % 3 ≠ 0 := by
  sorry

end OeisA097602
