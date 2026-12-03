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
# Conjectures associated with A226838

A226838: E.g.f. exp(Sum_{n>=1} x^(n^2)/n^n): 1, 1, 1, 1, 7, 31, 91, 211, 1681, ...

*References:*
- [A226838](https://oeis.org/A226838)
-/

@[expose] public section

namespace OeisA226838

/-- `egfList g N`: the list `[a 0, ..., a N]` of the coefficients `a(n) = n! [x^n] exp(Sum_(k>=1) g(k) x^k / k!)`, from
`a(n) = Sum_(k=1..n) C(n-1,k-1) g(k) a(n-k)`. -/
def egfList (g : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).foldl (fun (l : List ℕ) (n : ℕ) =>
    l ++ [∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) * l[n - k]!]) [1]

/-- `g k = k! / j^j` if `k = j^2` with `j >= 1`, and `0` otherwise: `exp(Sum_(n>=1) x^(n^2)/n^n) = exp(Sum_k g(k) x^k/k!)`. -/
def g (k : ℕ) : ℕ := if 0 < k ∧ Nat.sqrt k * Nat.sqrt k = k then k.factorial / Nat.sqrt k ^ Nat.sqrt k else 0

/-- A226838: `a(n) = n! [x^n] exp(Sum_(m>=1) x^(m^2)/m^m)`. -/
def a (n : ℕ) : ℕ := (egfList g n)[n]!

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 31 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 91 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 211 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 1681 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A226838 %F line): `a(n) == 1 (mod 6)` for all `n >= 0` (valid up to `n = 1024`). Checked here for `n <= 400`
(work/q12.py). -/
@[category research solved, AMS 11]
theorem mod_six (n : ℕ) : a n ≡ 1 [MOD 6] := by
  sorry

end OeisA226838
