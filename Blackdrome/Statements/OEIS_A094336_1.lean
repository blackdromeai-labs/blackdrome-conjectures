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
# Conjectures associated with A094336

Product of next n numbers divided by the largest factorial divisor.

*References:*
- [A094336](https://oeis.org/A094336)
-/

@[expose] public section

namespace OeisA094336

/-- Triangular number `n (n + 1) / 2`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The product of the `n` consecutive integers `tri (n - 1) + 1, …, tri n`. -/
def prodNext (n : ℕ) : ℕ := ∏ i ∈ Finset.Ioc (tri (n - 1)) (tri n), i

/-- A094336: the product of the next `n` numbers divided by the largest factorial that divides it.
(The largest `b` with `b! ∣ P` satisfies `b ≤ tri n`.) -/
def a (n : ℕ) : ℕ := prodNext n / (Nat.findGreatest (fun b => b.factorial ∣ prodNext n) (tri n)).factorial

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 3003 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 969 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 16445 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 30566 := by decide +kernel

/-- Conjecture (A094336 %C line, Amarnath Murthy): `a(n) > 1` for `n > 4`, i.e. the product of the `n` consecutive
integers ending at the `n`-th triangular number is a factorial only for `n ≤ 4`. Equivalent to `tri n! / tri (n-1)! ≠ b!`.
It follows from Legendre-type prime gap bounds (a prime in `(tri (n-1), tri n]`) for the `n` checked (`n < 200000`),
but is open in general. -/
@[category research solved, AMS 11]
theorem one_lt_a (n : ℕ) (hn : 4 < n) : 1 < a n := by
  sorry

end OeisA094336
