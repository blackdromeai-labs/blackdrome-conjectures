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
# Conjectures associated with A225611

Determinant of the (p_n-1) X (p_n-1) matrix with (i,j)-entry equal to the Legendre symbol ((i^2+6*i*j+j^2)/p_n).

*References:*
- [A225611](https://oeis.org/A225611)
-/

@[expose] public section

namespace OeisA225611

/-- The Legendre symbol `(a / p)` for a prime `p` (computed by brute force): `0` if `p ∣ a`, `1` if `a` is a
nonzero square mod `p`, and `-1` otherwise. -/
def leg (p : ℕ) (a : ℤ) : ℤ :=
  if a % (p : ℤ) = 0 then 0
  else if ∃ x ∈ Finset.range p, ((x : ℤ) ^ 2 - a) % (p : ℤ) = 0 then 1 else -1

@[category test, AMS 11]
theorem leg_values : leg 7 2 = 1 ∧ leg 7 3 = -1 ∧ leg 7 14 = 0 := by decide +kernel

/-- Sun's matrix `((i² + c i j + d j²) / p)` for `i, j = 1, …, p-1` (size `p - 1`). -/
def M1 (p : ℕ) (c d : ℤ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
  Matrix.of fun i j => leg p (((i : ℕ) + 1 : ℤ) ^ 2 + c * ((i : ℕ) + 1) * ((j : ℕ) + 1) + d * ((j : ℕ) + 1) ^ 2)

/-- `a(n)` of A225611 for the prime `p`: the determinant of `M1 p 6 1`. -/
def det6 (p : ℕ) : ℤ := (M1 p 6 1).det

@[category test, AMS 11]
theorem M1_entries : M1 5 6 1 0 0 = -1 ∧ M1 5 6 1 0 1 = -1 ∧ M1 5 6 1 1 1 = -1 := by decide +kernel

@[category test, AMS 11]
theorem det6_three : det6 3 = 0 := by
  have h := Matrix.det_fin_two (M1 3 6 1)
  unfold det6
  rw [h]
  decide +kernel

/-- Conjecture (OEIS A225611 %C line): the determinant vanishes for every prime `p ≡ 3 (mod 4)`.
Checked for all primes `p < 70`. -/
@[category research solved, AMS 11]
theorem det6_eq_zero (p : ℕ) (hp : p.Prime) (h : p % 4 = 3) : det6 p = 0 := by
  sorry

/-- Conjecture (Zhi-Wei Sun, Aug 12 2013, quoted in OEIS A225611): for an odd prime `p` and integers
`c`, `d` with `p ∤ d`, if `det M1 p c d ≠ 0` then its `p`-adic valuation is even.
Checked for all primes `p < 24` and `-6 ≤ c ≤ 6`, `0 < |d| ≤ 6`. -/
@[category research solved, AMS 11]
theorem padic_val_even (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (hne : (M1 p c d).det ≠ 0) : Even (padicValInt p (M1 p c d).det) := by
  sorry

end OeisA225611
