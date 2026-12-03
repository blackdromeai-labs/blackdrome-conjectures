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
# Conjectures associated with A103528

A103528: a(n) = Sum_{k=1..n-1, n == k (mod 2^k)} 2^(k-1): 0, 0, 1, 0, 1, 2, 1, 0, 1, 2, 5, ...

*References:*
- [A103528](https://oeis.org/A103528)
-/

@[expose] public section

namespace OeisA103528

/-- A103528: `a n = Sum_(k=1..n-1 such that n == k (mod 2^k)) 2^(k-1)` (offset 1). -/
def a (n : ℕ) : ℕ := ∑ k ∈ (Finset.Ico 1 n).filter (fun k => 2 ^ k ∣ n - k), 2 ^ (k - 1)

/-- `c n m = n - (n mod 2^m)`. -/
def c (n m : ℕ) : ℕ := n - n % 2 ^ m

/-- `b n = Sum_(k=0..floor(log_2 n)) c(n-k, k)`. -/
def b (n : ℕ) : ℕ := ∑ k ∈ Finset.range (Nat.log 2 n + 1), c (n - k) k

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 0 := by decide +kernel

/-- Conjecture (Mikhail Kurkov, A103528 %F line, Jun 01 2022): `a(n) = (b(n) - b(n-1) - 1)/2` for `n > 1`, where
`b(n) = Sum_(k=0..A000523(n)) c(n-k, k)` and `c(n, m) = n - (n mod 2^m)`. Checked for `n < 3000`. -/
@[category research solved, AMS 11]
theorem kurkov_formula (n : ℕ) (hn : 1 < n) :
    2 * (a n : ℤ) + 1 = (b n : ℤ) - (b (n - 1) : ℤ) := by
  sorry

end OeisA103528
