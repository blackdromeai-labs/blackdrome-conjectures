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
# Conjectures associated with A055210

Sum of totients of square divisors of `n`.

*References:*
- [A055210](https://oeis.org/A055210)
-/

@[expose] public section

namespace OeisA055210

/-- `a n = ∑_{d | n, d square} φ(d)` (OEIS offset 1). -/
def a (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => Nat.sqrt d * Nat.sqrt d = d), Nat.totient d

/-- The largest square divisor of `n` (A008833). -/
def lsq (n : ℕ) : ℕ := (n.divisors.filter (fun d => Nat.sqrt d * Nat.sqrt d = d)).sup id

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 3 := by decide +kernel

/-- Conjecture (OEIS A055210, V. Yanev): `a(n) = σ_2(m)/σ_1(m)` where `m = A008833(n)` is the
largest square dividing `n`. Verified for `n ≤ 20000`. -/
@[category research solved, AMS 11]
theorem a055210_formula (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (∑ d ∈ (lsq n).divisors, (d : ℚ) ^ 2) / (∑ d ∈ (lsq n).divisors, (d : ℚ)) := by
  sorry

end OeisA055210
