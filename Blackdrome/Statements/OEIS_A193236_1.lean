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
# Conjectures associated with A193236

A193236: expansion of ( Sum_{n>=0} (-3)^n (2n+1) x^(n(n+1)/2) )^(-1/3): 1, 3, 18, 111, 765, 5481, ...

*References:*
- [A193236](https://oeis.org/A193236)
-/

@[expose] public section

namespace OeisA193236

/-- Coefficient `t_k` of `Sum_(m>=0) c^m (2m+1) x^(m(m+1)/2)` (`c = -3`). -/
def tc (k : ℕ) : ℤ :=
  let m := (Nat.sqrt (8 * k + 1) - 1) / 2
  if m * (m + 1) / 2 = k then (-3 : ℤ) ^ m * (2 * m + 1) else 0

/-- Coefficients of `T^(-1/3)` for `T = Sum_m tc`, computed by the standard power recurrence
`3 n b_n = Sum_(k=1..n) (-1 k - 3 (n-k)) t_k b_(n-k)`. -/
def coeffs (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun (acc : List ℤ) (i : ℕ) =>
    let n : ℕ := i + 1
    acc ++ [(∑ k ∈ Finset.Icc (1 : ℕ) n, (-1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ))) * tc k * acc.getD (n - k) 0) / ((3 * n : ℕ) : ℤ)]) [1]

/-- A193236 (offset 0). -/
def a (n : ℕ) : ℤ := (coeffs n).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 111 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 765 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5481 := by decide +kernel

/-- Conjecture (Peter Bala, Feb 26 2021), A193236: `a(5n+4) == 0 (mod 5)` (checked here for `5n+4 < 1500`). -/
@[category research solved, AMS 11]
theorem a_mod_five (n : ℕ) : a (5 * n + 4) ≡ 0 [ZMOD 5] := by
  sorry

/-- Conjecture (Peter Bala, Feb 26 2021), A193236: `a(7n+5) == 0 (mod 7)` (checked here for `7n+5 < 1500`). -/
@[category research open, AMS 11]
theorem a_mod_seven (n : ℕ) : a (7 * n + 5) ≡ 0 [ZMOD 7] := by
  sorry

end OeisA193236
