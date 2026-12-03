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
# Conjectures associated with A293484

A293484: The number of 7th powers in the multiplicative group modulo n: 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, ...

*References:*
- [A293484](https://oeis.org/A293484)
-/

@[expose] public section

namespace OeisA293484

/-- A293484: the number of 7th powers in the multiplicative group modulo `n`, i.e. the number of distinct values `x^7 % n`
with `0 <= x < n` and `gcd(x, n) = 1` (offset 1). -/
def a (n : ℕ) : ℕ := (((Finset.range n).filter (fun x => Nat.Coprime x n)).image (fun x => x ^ 7 % n)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : a 7 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_8 : a 8 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 10 := by decide +kernel

@[category test, AMS 11]
theorem a_12 : a 12 = 4 := by decide +kernel

@[category test, AMS 11]
theorem a_13 : a 13 = 12 := by decide +kernel

/-- Conjecture (Mathar Oct 13 2017, A293484 %C line): `a(2^e) = 1 for e <= 1; a(2^e) = 2^(e-1) for e >= 1; a(7^e) = 6 for e=1; a(7^e) = 6*7^(e-2) for e >= 2; a(p^e) = (p-1)*p^(e-1) for p == 2,3,4,5,6 (mod 7); a(p^e) = (p-1)*p^(e-1)/7 for p == 1 (mod 7)`.
Checked for all prime powers `< 3000`. -/
@[category research solved, AMS 11]
theorem prime_power_values :
  (∀ e : ℕ, 1 ≤ e → a (2 ^ e) = 2 ^ (e - 1)) ∧ a 7 = 6 ∧ (∀ e : ℕ, 2 ≤ e → a (7 ^ e) = 6 * 7 ^ (e - 2)) ∧
  (∀ p e : ℕ, p.Prime → p % 7 ∈ ({2, 3, 4, 5, 6} : Set ℕ) → 1 ≤ e → a (p ^ e) = (p - 1) * p ^ (e - 1)) ∧
  (∀ p e : ℕ, p.Prime → p % 7 = 1 → 1 ≤ e → a (p ^ e) = (p - 1) * p ^ (e - 1) / 7) := by
  sorry

end OeisA293484
