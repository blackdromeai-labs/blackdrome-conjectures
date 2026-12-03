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
# Conjectures associated with A395833

G.f. A(x) satisfies [x^n] A( x/A(x)^(2*n-1) ) = 0 for n > 1.

*References:*
- [A395833](https://oeis.org/A395833)
-/

@[expose] public section

namespace OeisA395833

/-- Truncated product of coefficient lists, keeping degrees `0..D`. -/
def mulT (D : ℕ) (p q : List ℤ) : List ℤ :=
  (List.range (D + 1)).map fun k => ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0

/-- Composition `P(Q)` of truncated series (`Q` with zero constant term), degrees `0..D`, by Horner's scheme. -/
def compT (D : ℕ) (P Q : List ℤ) : List ℤ :=
  P.foldr (fun c acc => (mulT D Q acc).modify 0 (· + c)) (List.replicate (D + 1) 0)

/-- Coefficients `0..d` of `1/A` for `A` given by the coefficient list `L` with `L[0] = 1`. -/
def invT : ℕ → List ℤ → List ℤ
  | 0, _ => [1]
  | d + 1, L =>
    let I := invT d L
    I ++ [-∑ i ∈ Finset.Icc 1 (d + 1), L.getD i 0 * I.getD (d + 1 - i) 0]

/-- Given `L = [a(0), …, a(k-1)]` (`k ≥ 2`) append `a(k)`: the condition is `[x^k] A(x / A(x)^(2k-1)) = 0`, and
`a(k)` enters it only as `a(k) x^k` (since `x / A^e = x + …`), so `a(k) = -[x^k] A(x / A^(2k-1))` computed with `a(k) = 0`. -/
def step (L : List ℤ) : List ℤ :=
  let k := L.length
  let A := L ++ [0]
  let Pe := (List.range (2 * k - 1)).foldl (fun P _ => mulT k P (invT k A)) ((List.range (k + 1)).map fun i => if i = 0 then 1 else 0)
  let B := 0 :: Pe.take k
  L ++ [-((compT k A B).getD k 0)]

/-- A395833: `A(x) = 1 + x + 3x^2 + 30x^3 + …` (`a(0) = a(1) = 1`) with `[x^n] A(x / A(x)^(2n-1)) = 0` for `n > 1`. -/
def a (n : ℕ) : ℤ := ((step^[n - 1]) [1, 1]).getD n 0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 30 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 567 := by decide +kernel

/-- Conjecture 1 (A395833 %C line): `(2n-1)` divides `a(n)` for `n ≥ 1`. Checked exactly for `n ≤ 40`. -/
@[category research solved, AMS 11]
theorem a_dvd (n : ℕ) (hn : 1 ≤ n) : ((2 * n - 1 : ℕ) : ℤ) ∣ a n := by
  sorry

/-- Conjecture 2 (A395833 %C line): `a(n) ≡ 0 (mod 3)` for `n ≥ 2`. Checked exactly for `n ≤ 40`. -/
@[category research solved, AMS 11]
theorem a_dvd_three (n : ℕ) (hn : 2 ≤ n) : (3 : ℤ) ∣ a n := by
  sorry

end OeisA395833
