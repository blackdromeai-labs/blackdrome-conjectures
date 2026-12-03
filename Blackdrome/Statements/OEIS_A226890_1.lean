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
# Conjectures associated with A226890

A226890: E.g.f. exp(Sum_{n>=1} sigma(n,n) x^(n^2)/n^n): 1, 1, 1, 1, 31, 151, 451, 1051, 33601, ...

*References:*
- [A226890](https://oeis.org/A226890)
-/

@[expose] public section

namespace OeisA226890

/-- `egfList g N`: the list `[a 0, ..., a N]` of the coefficients `a(n) = n! [x^n] exp(Sum_(k>=1) g(k) x^k / k!)`, from
`a(n) = Sum_(k=1..n) C(n-1,k-1) g(k) a(n-k)`. -/
def egfList (g : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).foldl (fun (l : List ℕ) (n : ℕ) =>
    l ++ [∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) * l[n - k]!]) [1]

/-- `g k = sigma_j(j) k! / j^j` if `k = j^2` with `j >= 1`, and `0` otherwise, where `sigma_j(j) = Sum_(d|j) d^j`. -/
def g (k : ℕ) : ℕ :=
  if 0 < k ∧ Nat.sqrt k * Nat.sqrt k = k then
    (∑ d ∈ Nat.divisors (Nat.sqrt k), d ^ Nat.sqrt k) * k.factorial / Nat.sqrt k ^ Nat.sqrt k
  else 0

/-- A226890: `a(n) = n! [x^n] exp(Sum_(m>=1) sigma(m,m) x^(m^2)/m^m)`. -/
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
theorem a_4 : a 4 = 31 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 151 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 451 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 1051 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 33601 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A226890 %F line): `a(n) == 1 (mod 30)` for all `n >= 0` (valid up to `n = 4000`). Checked here
for `n <= 400` (work/q12.py). -/
@[category research solved, AMS 11]
theorem mod_thirty (n : ℕ) : a n ≡ 1 [MOD 30] := by
  sorry

end OeisA226890
