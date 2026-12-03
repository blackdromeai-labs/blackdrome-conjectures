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
# Conjectures associated with A378258

G.f. satisfies A(x) = B(x) + 5*A(x)^2 where B(A(x) - A(x)^2) = x.

*References:*
- [A378258](https://oeis.org/A378258)
-/

@[expose] public section

namespace OeisA378258

/-- Coefficient `n` of the product of two power series given by coefficient lists. -/
def cv (x y : List ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), x.getD i 0 * y.getD (n - i) 0

/-- Truncated power series (as coefficient lists of length `N+1`) `x^k`-th power of `bt`. -/
def powK (bt : List ℤ) (N : ℕ) : ℕ → List ℤ
  | 0 => (List.range (N + 1)).map fun i => if i = 0 then 1 else 0
  | k + 1 => (List.range (N + 1)).map fun n => cv (powK bt N k) bt n

/-- One step of the compositional square root `B` of `5x - 4C(x)` (`C = x + C²`, Catalan):
`B ∘ B = 5x - 4C(x)` and `B = x + ⋯`. Given `b = [b₀, …, b_{n-1}]` we append `b_n`, since
`[x^n] B∘B = 2 b_n + ∑_{k=1}^{n-1} b_k [x^n] B^k`. -/
def stepB (b : List ℤ) : List ℤ :=
  let n := b.length
  let bt := b ++ [0]
  let tot : ℤ := ∑ k ∈ Finset.Icc 1 (n - 1), bt.getD k 0 * (powK bt n k).getD n 0
  let target : ℤ := -4 * (Nat.centralBinom (n - 1) / n : ℕ)
  b ++ [(target - tot) / 2]

/-- The series `B` (so that `B(A(x) - A(x)²) = x` where `A = B + 5A²`), computed to index `n`. -/
def Bser (n : ℕ) : List ℤ := (stepB^[n - 1]) [0, 1]

/-- A378258 (offset 1): `A(x) = B(x) + 5 A(x)²` where `B(A(x) - A(x)²) = x`; equivalently
`A = C(5B)/5 = ∑_{k≥1} Cat(k-1) 5^(k-1) B^k`, where `B∘B = 5x - 4C(x)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, ((Nat.centralBinom (k - 1) / k : ℕ) : ℤ) * 5 ^ (k - 1) *
    (powK (Bser n) n k).getD n 0

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 22 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 219 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 2530 := by decide +kernel

/-- Conjecture (A378258 %C line): `a(n)` is not congruent to `1` nor `5` modulo `6` for `n > 1`.
Checked for `n ≤ 110`. -/
@[category research solved, AMS 11]
theorem a_mod_six (n : ℕ) (hn : 1 < n) : a n % 6 ≠ 1 ∧ a n % 6 ≠ 5 := by
  sorry

end OeisA378258
