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
# Conjectures associated with A244432

A244432: E.g.f. exp(Sum_{n>=1} Pell(n) x^n/n): 1, 1, 3, 17, 137, 1437, 18547, 284221, ...

*References:*
- [A244432](https://oeis.org/A244432)
-/

@[expose] public section

namespace OeisA244432

/-- `egfList g N`: the list `[a 0, ..., a N]` of the coefficients `a(n) = n! [x^n] exp(Sum_(k>=1) g(k) x^k / k!)`, from
`a(n) = Sum_(k=1..n) C(n-1,k-1) g(k) a(n-k)`. -/
def egfList (g : ℕ → ℕ) (N : ℕ) : List ℕ :=
  (List.range N).foldl (fun (l : List ℕ) (n : ℕ) =>
    l ++ [∑ k ∈ Finset.range (n + 1), n.choose k * g (k + 1) * l[n - k]!]) [1]

/-- Pell numbers `A000129`: `0, 1, 2, 5, 12, ...`. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => 2 * pell (n + 1) + pell n

/-- `g k = Pell(k) (k-1)!`, so that `Sum_(k>=1) Pell(k) x^k/k = Sum_k g(k) x^k/k!`. -/
def g (k : ℕ) : ℕ := pell k * (k - 1).factorial

/-- A244432: `a(n) = n! [x^n] exp(Sum_(k>=1) Pell(k) x^k/k)`. -/
def a (n : ℕ) : ℕ := (egfList g n)[n]!

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 17 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 137 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 1437 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 18547 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 284221 := by decide +kernel

/-- Conjecture (Paul D. Hanna, A244432 %F line): `a(n) == 0 (mod 7^k)` for `n >= 7k`, `k >= 1`. Checked here for `n <= 400`
(work/q12.py). -/
@[category research solved, AMS 11]
theorem dvd_pow_seven (k n : ℕ) (hk : 1 ≤ k) (hn : 7 * k ≤ n) : 7 ^ k ∣ a n := by
  sorry

end OeisA244432
