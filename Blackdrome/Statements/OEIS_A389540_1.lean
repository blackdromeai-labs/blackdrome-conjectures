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
# Conjectures associated with A389540

G.f. A(x) satisfies A(x)^2 = A(2*x - 2*A(x)) / 2; A(x) = reversion of Sum_{k>=0} 2^(2^k-k-1) x^(2^k).

*References:*
- [A389540](https://oeis.org/A389540)
-/

@[expose] public section

namespace OeisA389540

/-- Coefficient of `x^m` in `F(x) = ∑_{k ≥ 0} 2^(2^k - k - 1) x^(2^k)`. -/
def fc (m : ℕ) : ℤ := if m ≠ 0 ∧ m &&& (m - 1) = 0 then 2 ^ (m - Nat.log 2 m - 1) else 0

/-- Truncated product of coefficient lists, keeping degrees `0..d`. -/
def mulT (d : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (d + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Coefficients `0..d` of `x / F(x) = 1 / (F(x)/x)`. -/
def invT : ℕ → List ℤ
  | 0 => [1]
  | d + 1 =>
    let I := invT d
    I ++ [-∑ i ∈ Finset.Icc 1 (d + 1), fc (i + 1) * I.getD (d + 1 - i) 0]

/-- A389540: `A(x)` is the compositional inverse of `F(x) = ∑_{k ≥ 0} 2^(2^k - k - 1) x^(2^k)`; by Lagrange
inversion `a(n) = (1/n) [x^(n-1)] (x / F(x))^n` (`a 0 = 0`). -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else (((List.range n).foldl (fun P _ => mulT (n - 1) P (invT (n - 1))) [1]).getD (n - 1) 0) / n

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = -1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = -7 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 26 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = -98 := by decide +kernel

/-- Conjecture (A389540 %C line): `a(n)` is odd iff `n = 2^k` for some `k ≥ 0`. Checked exactly for `n ≤ 400`.
(Since `F ≡ x + x² (mod 2)`, a mod 2 reversion argument looks promising.) -/
@[category research solved, AMS 11]
theorem a_odd_iff (n : ℕ) (hn : 0 < n) : a n % 2 = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OeisA389540
