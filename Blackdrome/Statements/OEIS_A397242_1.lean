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
# Conjectures associated with A397242

A397242: O.g.f. A(x) = exp(x + Sum_{n>=2} (n^2-1) a(n) x^n/n^2): 1, 1, 2, 15, 244, 6420, 242388, ...

*References:*
- [A397242](https://oeis.org/A397242)
-/

@[expose] public section

namespace OeisA397242

/-- The list `[a 0, ..., a N]` for A397242, from the recurrence (6) of the entry: `a(0) = a(1) = 1` and
`a(n) = n a(n-1) + n Sum_(k=1..n-2) k (k+2)/(k+1) a(k+1) a(n-k-1)` for `n > 1`. The terms are computed over `ℚ`
(the intermediate summands need not be integers). -/
def aList (N : ℕ) : List ℚ :=
  (List.range (N - 1)).foldl (fun (l : List ℚ) (i : ℕ) =>
    l ++ [((i + 2 : ℕ) : ℚ) * l[i + 1]! +
      ((i + 2 : ℕ) : ℚ) * ∑ k ∈ Finset.Icc 1 i, ((k : ℚ) * ((k : ℚ) + 2) / ((k : ℚ) + 1)) * l[k + 1]! * l[i - k + 1]!]) [1, 1]

/-- A397242: `A(x) = exp(x + Sum_(n>=2) (n^2-1) a(n) x^n / n^2) = Sum_n a(n) x^n` (offset 0). -/
def a (n : ℕ) : ℤ := (aList n)[n]!.num

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 244 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 6420 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 242388 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 12324865 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A397242 %C lines), checked for `n <= 250`: for `n > 0`, `a(n) == 1 (mod 3)` iff `n + 2` is of the form `3^k` or `2 * 3^k`. -/
@[category research open, AMS 11]
theorem mod_three_one (n : ℕ) (hn : 0 < n) :
    a n ≡ 1 [ZMOD 3] ↔ (∃ k : ℕ, n + 2 = 3 ^ k) ∨ (∃ k : ℕ, n + 2 = 2 * 3 ^ k) := by
  sorry

/-- Conjecture (Paul D. Hanna, A397242 %C lines), checked for `n <= 250`: for `n > 0`, `a(n) == 2 (mod 3)` iff `n + 2` is a sum of two distinct
powers of `3` (A038464). -/
@[category research open, AMS 11]
theorem mod_three_two (n : ℕ) (hn : 0 < n) :
    a n ≡ 2 [ZMOD 3] ↔ ∃ i j : ℕ, i < j ∧ n + 2 = 3 ^ i + 3 ^ j := by
  sorry

/-- Conjecture (Paul D. Hanna, A397242 %C line), checked for `n <= 250`: `a(n)` is odd if and only if `n + 1` is a power of `2`. -/
@[category research solved, AMS 11]
theorem odd_iff (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

end OeisA397242
