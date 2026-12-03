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
# Conjectures associated with A228095

Determinant of the p_n X p_n matrix with (i,j)-entry equal to the Legendre symbol ((i^2 + 3*i*j + 3*j^2)/p_n), i,j = 0..p_n-1.

*References:*
- [A228095](https://oeis.org/A228095)
-/

@[expose] public section

namespace OeisA228095

/-- The Legendre symbol `(a / p)` for a prime `p` (computed by brute force): `0` if `p ∣ a`, `1` if `a` is a
nonzero square mod `p`, and `-1` otherwise. -/
def leg (p : ℕ) (a : ℤ) : ℤ :=
  if a % (p : ℤ) = 0 then 0
  else if ∃ x ∈ Finset.range p, ((x : ℤ) ^ 2 - a) % (p : ℤ) = 0 then 1 else -1

@[category test, AMS 11]
theorem leg_values : leg 7 2 = 1 ∧ leg 7 3 = -1 ∧ leg 7 14 = 0 := by decide +kernel

/-- Sun's `p × p` matrix `((i² + c i j + d j²) / p)` for `i, j = 0, …, p-1`. -/
def M0 (p : ℕ) (c d : ℤ) : Matrix (Fin p) (Fin p) ℤ :=
  Matrix.of fun i j => leg p (((i : ℕ) : ℤ) ^ 2 + c * (i : ℕ) * (j : ℕ) + d * ((j : ℕ) : ℤ) ^ 2)

/-- `a(n)` of A228095 for the prime `p`: the determinant of `M0 p 3 3`. -/
def det33 (p : ℕ) : ℤ := (M0 p 3 3).det

@[category test, AMS 11]
theorem M0_entries : M0 7 3 3 0 0 = 0 ∧ M0 7 3 3 1 1 = leg 7 7 ∧ M0 7 3 3 1 2 = leg 7 19 := by decide +kernel

@[category test, AMS 11]
theorem det33_three : det33 3 = 0 := by
  have h := Matrix.det_fin_three (M0 3 3 3)
  unfold det33
  rw [h]
  decide +kernel

/-- Conjecture (OEIS A228095 %C line): the determinant vanishes for every prime `p ≡ 5 (mod 6)`.
Checked for all primes `p < 70`. -/
@[category research solved, AMS 11]
theorem det33_eq_zero (p : ℕ) (hp : p.Prime) (h : p % 6 = 5) : det33 p = 0 := by
  sorry

/-- Conjecture (Zhi-Wei Sun, Aug 12 2013, quoted in OEIS A228095): for an odd prime `p` and integers `c`, `d`
with `p ∤ d`, if `det M0 p c d ≠ 0` then its `p`-adic valuation is even. -/
@[category research open, AMS 11]
theorem padic_val_even (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (hne : (M0 p c d).det ≠ 0) : Even (padicValInt p (M0 p c d).det) := by
  sorry

end OeisA228095
