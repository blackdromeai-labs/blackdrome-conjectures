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
# Conjectures associated with A193237

A193237: Expansion of ( Sum_{n>=0} (2n+1) 3^n (-x)^(n(n+1)/2) )^(-1/3): 1, 3, 18, 141, 1125, 9261, 78255, ...

*References:*
- [A193237](https://oeis.org/A193237)
-/

@[expose] public section

namespace OeisA193237

/-- Coefficient of `x^k` in `Sum_(m>=0) c^m (2m+1) (-x)^(m(m+1)/2)`. -/
def bco (c : ℤ) (k : ℕ) : ℤ :=
  let m := (Nat.sqrt (8 * k + 1) - 1) / 2
  if m * (m + 1) / 2 = k then c ^ m * (2 * m + 1) * (-1) ^ k else 0

/-- One step of the recurrence for `A = B^(-1/3)`, `B = Sum_m c^m (2m+1) (-x)^(m(m+1)/2)`:
`n a(n) = Sum_(k=1..n) ((2k - 3n)/3) b(k) a(n-k)`. Given the list `[a 0, ..., a (n-1)]`, append `a n`. -/
def step (c : ℤ) (l : List ℤ) : List ℤ :=
  let n := l.length
  l ++ [(∑ k ∈ Finset.Icc 1 n, ((2 * (k : ℤ)) - 3 * n) * bco c k * l.getD (n - k) 0) / (3 * n)]

/-- Coefficient of `x^n` in `(Sum_(m>=0) c^m (2m+1) (-x)^(m(m+1)/2))^(-1/3)`. -/
def coef (c : ℤ) (n : ℕ) : ℤ := ((List.range n).foldl (fun l _ => step c l) [1]).getD n 0

/-- A193237. -/
def a (n : ℕ) : ℤ := coef 3 n

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 18 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 141 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1125 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 9261 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 78255 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 673137 := by decide +kernel

/-- Conjecture (Peter Bala, A193237 %F line, Feb 26 2021): `a(5n+4) == 0 (mod 5)` and `a(7n+5) == 0 (mod 7)`
(Bala checked `n <= 200`; here checked for all indices `<= 3500`). -/
@[category research solved, AMS 11]
theorem a_dvd (n : ℕ) : (5 : ℤ) ∣ a (5 * n + 4) ∧ (7 : ℤ) ∣ a (7 * n + 5) := by
  sorry

end OeisA193237
