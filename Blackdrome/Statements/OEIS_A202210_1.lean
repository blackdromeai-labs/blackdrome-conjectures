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
# Conjectures associated with A202210

A202210: g.f. ( Sum_{n>=0} 3^n (2n+1) x^(n(n+1)/2) )^(1/3): 1, 3, -9, 60, -360, 2457, ...

*References:*
- [A202210](https://oeis.org/A202210)
-/

@[expose] public section

namespace OeisA202210

/-- Coefficient `t_k` of `Sum_(m>=0) c^m (2m+1) x^(m(m+1)/2)` (`c = 3`). -/
def tc (k : ℕ) : ℤ :=
  let m := (Nat.sqrt (8 * k + 1) - 1) / 2
  if m * (m + 1) / 2 = k then (3 : ℤ) ^ m * (2 * m + 1) else 0

/-- Coefficients of `T^(1/3)` for `T = Sum_m tc`, computed by the standard power recurrence
`3 n b_n = Sum_(k=1..n) (1 k - 3 (n-k)) t_k b_(n-k)`. -/
def coeffs (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun (acc : List ℤ) (i : ℕ) =>
    let n : ℕ := i + 1
    acc ++ [(∑ k ∈ Finset.Icc (1 : ℕ) n, (1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ))) * tc k * acc.getD (n - k) 0) / ((3 * n : ℕ) : ℤ)]) [1]

/-- A202210 (offset 0). -/
def a (n : ℕ) : ℤ := (coeffs n).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -9 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 60 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -360 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2457 := by decide +kernel

/-- Conjecture (Peter Bala, Feb 26 2021), A202210: `a(5n+4) == 0 (mod 5)` (checked here for `5n+4 < 1500`). -/
@[category research solved, AMS 11]
theorem a_mod_five (n : ℕ) : a (5 * n + 4) ≡ 0 [ZMOD 5] := by
  sorry

end OeisA202210
