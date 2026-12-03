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
# Conjectures associated with A337868

A337868: Number of distinct residues of x^r (mod n), x=0..n-1, r=2, ..., n: 0, 2, 3, 3, 5, 6, 7, 6, 7, 10, 11, 9, ...

*References:*
- [A337868](https://oeis.org/A337868)
-/

@[expose] public section

namespace OeisA337868

/-- A337868: the number of distinct residues `x^r % n` for `0 <= x < n`, `2 <= r <= n` (offset 1). -/
def a (n : ℕ) : ℕ :=
  (((Finset.range n) ×ˢ (Finset.Icc 2 n)).image (fun xr : ℕ × ℕ => xr.1 ^ xr.2 % n)).card

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 5 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 7 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 6 := by decide +kernel

/-- Conjecture (Charles R Greathouse IV, A337868 %C line, Dec 23 2022): for `n > 1`, `a(n) >= phi(n) + 1` (clear: the units and `0` are powers),
and equality holds exactly when `n` is a prime or the square of a prime (A000430). Checked for all `n < 1500`. -/
@[category research solved, AMS 11]
theorem eq_totient_succ_iff (n : ℕ) (hn : 1 < n) :
    a n = Nat.totient n + 1 ↔ n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 := by
  sorry

end OeisA337868
