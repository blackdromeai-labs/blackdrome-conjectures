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
# Conjectures associated with A090049

Length of longest contiguous block of 0's in binary expansion of n^3: 1, 0, 3, 1, 6, 1, 3, 1, 9, 2, ...

*References:*
- [A090049](https://oeis.org/A090049)
-/

@[expose] public section

namespace OeisA090049

/-- Longest run of `0`s in a digit list: `zeroRun l c m` scans `l` with current run length `c`
and best run length so far `m`. -/
def zeroRun : List ℕ → ℕ → ℕ → ℕ
  | [], c, m => max c m
  | (d :: l), c, m => if d = 0 then zeroRun l (c + 1) m else zeroRun l 0 (max c m)

/-- Number of zeros in the longest run of `0`s in the binary expansion of `n ^ 3`
(A090049, offset 0; the binary expansion of `0` is `"0"`, so `a 0 = 1`). -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else zeroRun (Nat.digits 2 (n ^ 3)) 0 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_7 : a 7 = 1 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_8 : a 8 = 9 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_9 : a 9 = 2 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_10 : a 10 = 3 := by simp [a, zeroRun]

@[category test, AMS 11]
theorem a_11 : a 11 = 2 := by simp [a, zeroRun]

/-- Conjecture (A090049 %F line, Robert Israel, Mar 10 2020): if `0 < n < 2^k` then `a(n) < 3 k`.
Verified for all `n < 300000`. -/
@[category research solved, AMS 11]
theorem a_lt (n k : ℕ) (hn : 0 < n) (hk : n < 2 ^ k) : a n < 3 * k := by
  sorry

end OeisA090049
