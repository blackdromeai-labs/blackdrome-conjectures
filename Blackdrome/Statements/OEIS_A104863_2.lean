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
# Conjectures associated with A104863

a(n) = floor(sqrt(a(n-1)^2 + a(n-2)^2)), a(1)=10, a(2)=30: 10, 30, 31, 43, 53, 68, ...

*References:*
- [A104863](https://oeis.org/A104863)
-/

@[expose] public section

namespace OeisA104863

/-- A104863: `a(1) = 10`, `a(2) = 30`, `a(n) = floor(sqrt(a(n-1)^2 + a(n-2)^2))` (offset 1;
`a 0` is a junk value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 10
  | 2 => 30
  | (n + 3) => Nat.sqrt (a (n + 2) ^ 2 + a (n + 1) ^ 2)

@[category test, AMS 11]
theorem a_1 : a 1 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 30 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 31 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 43 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 53 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 68 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 86 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 109 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 138 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 175 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 222 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 282 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 358 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : a 14 = 455 := by decide +kernel

@[category test, AMS 11]
theorem a_15 : a 15 = 578 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : a 16 = 735 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : a 17 = 935 := by decide +kernel

@[category test, AMS 11]
theorem a_18 : a 18 = 1189 := by decide +kernel

/-- Conjecture (A104863 %F line, Ralf Stephan): for `m > 5`,
`a(2m+1) = 4 F(m) + 25 F(m+1) + 1` and `a(2m+2) = 8 F(m) + 30 F(m+1) + 1`,
where `F` is the Fibonacci sequence. Both hold for `6 ≤ m ≤ 15`, but the first fails at `m = 16`
and the second at `m = 19`. -/
@[category research solved, AMS 11]
theorem a_closed (m : ℕ) (hm : 5 < m) :
    a (2 * m + 1) = 4 * Nat.fib m + 25 * Nat.fib (m + 1) + 1 ∧
    a (2 * m + 2) = 8 * Nat.fib m + 30 * Nat.fib (m + 1) + 1 := by
  sorry

end OeisA104863
