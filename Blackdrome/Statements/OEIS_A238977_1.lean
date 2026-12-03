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
# Conjectures associated with A238977

Number of ballot sequences of length n with exactly 2 fixed points (offset 0); a(n) = (A000085(n) - A000085(n-3))/3 for n >= 3.

*References:*
- [A238977](https://oeis.org/A238977)
-/

@[expose] public section

namespace OeisA238977

/-- Pairs `(I(n), I(n+1))` of involution numbers (A000085): `I(0) = I(1) = 1`,
`I(n+2) = I(n+1) + (n+1) I(n)`. -/
def invPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => ((invPair n).2, (invPair n).2 + (n + 1) * (invPair n).1)

/-- The involution numbers `I(n)` (A000085). -/
def inv (n : ℕ) : ℕ := (invPair n).1

/-- A238977 (offset 0, `a(n)` = number of ballot sequences of length `n` with exactly 2 fixed points),
via Peter Bala's formula `a(n) = (I(n) - I(n-3)) / 3` valid for `n ≥ 3`. -/
def a (n : ℕ) : ℕ := (inv n - inv (n - 3)) / 3

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 8 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 24 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 74 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 246 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 848 := by decide +kernel

/-- Conjecture (Peter Bala, A238977 %F line): for `n ≥ 1`, `a(n+3) ≡ 1 (mod n)` if and only if `n`
is coprime to `6`. Verified for `1 ≤ n < 6000`. -/
@[category research solved, AMS 5 11]
theorem a_mod (n : ℕ) (hn : 1 ≤ n) : a (n + 3) ≡ 1 [MOD n] ↔ Nat.Coprime n 6 := by
  sorry

end OeisA238977
