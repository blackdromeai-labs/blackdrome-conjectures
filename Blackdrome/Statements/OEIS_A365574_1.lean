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
# Conjectures associated with A365574

G.f. A(x) satisfies [x^(n-1)] (1 + (n+1)*x*A(x))^n / A(x)^n = n*(n+2)^(n-2) for n > 1.

*References:*
- [A365574](https://oeis.org/A365574)
-/

@[expose] public section

namespace OeisA365574

/-- Coefficients `0..d` of `1/A` for `A` given by the coefficient list `L` with `L[0] = 1`. -/
def invT : ℕ → List ℤ → List ℤ
  | 0, _ => [1]
  | d + 1, L =>
    let I := invT d L
    I ++ [-∑ i ∈ Finset.Icc 1 (d + 1), L.getD i 0 * I.getD (d + 1 - i) 0]

/-- `[x^d] B(x)^e` for the coefficient list `B` with `B[0] = 1` (Miller recurrence, exact in `ℤ`). -/
def powCoeff (B : List ℤ) (e d : ℕ) : ℤ :=
  ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
    P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
      / ((k + 1 : ℕ) : ℤ)]) [1]).getD d 0

/-- Given `L = [a(0), …, a(m-1)]` append `a(m)`. With `n = m + 1`, the coefficient of `x^(n-1)` in
`(1 + (n+1) x A(x))^n / A(x)^n = (1/A(x) + (n+1) x)^n` equals `c0 - n * a(m)`, where `c0` is its value
with `a(m)` replaced by `0`; the defining equation sets it to `n (n+2)^(n-2)`. -/
def step (L : List ℤ) : List ℤ :=
  let m := L.length
  let n : ℕ := m + 1
  let I := invT m (L ++ [0])
  let B : List ℤ := (List.range (m + 1)).map fun i => I.getD i 0 + (if i = 1 then ((n + 1 : ℕ) : ℤ) else 0)
  let c0 := powCoeff B n m
  L ++ [(c0 - (n : ℤ) * ((n + 2 : ℕ) : ℤ) ^ (n - 2)) / (n : ℤ)]

/-- A365574: `a(0) = 1`, and for `n > 1` the coefficient of `x^(n-1)` in
`(1 + (n+1) x A(x))^n / A(x)^n` is `n (n+2)^(n-2)`. -/
def a (n : ℕ) : ℤ := ((step^[n]) [1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 16 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 104 := by decide +kernel

/-- Conjecture 1 (A365574 %C line): `a(k)` is odd iff `k = 2^n - 2` for some `n ≥ 1`.
Checked exactly for `k ≤ 260`. -/
@[category research solved, AMS 11]
theorem a_odd_iff (k : ℕ) : a k % 2 = 1 ↔ ∃ n : ℕ, 1 ≤ n ∧ k = 2 ^ n - 2 := by
  sorry

/-- Conjecture 2 (A365574 %C line): `a(2^n - 2) ≡ 3 (mod 16)` for `n > 1`. -/
@[category research open, AMS 11]
theorem a_pow_two_sub_two (n : ℕ) (hn : 1 < n) : a (2 ^ n - 2) % 16 = 3 := by
  sorry

end OeisA365574
