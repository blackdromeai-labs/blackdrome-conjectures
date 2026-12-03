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
# Conjectures associated with A072872

a(n) is the smallest positive number k such that n divides 2^k - k.

*References:*
- [A072872](https://oeis.org/A072872)
-/

@[expose] public section

namespace OeisA072872

/-- `a n` is the smallest positive `k` with `n ∣ 2^k - k` (A072872), written as the predicate "`k` is a witness". -/
def IsWitness (n k : ℕ) : Prop := 0 < k ∧ (n : ℤ) ∣ 2 ^ k - k

instance (n k : ℕ) : Decidable (IsWitness n k) := by unfold IsWitness; infer_instance

/-- The `n`-th prime, `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

@[category test, AMS 11]
theorem witness_7 : IsWitness 7 11 ∧ ∀ k < 11, ¬ IsWitness 7 k := by decide +kernel

@[category test, AMS 11]
theorem witness_10 : IsWitness 10 14 ∧ ∀ k < 14, ¬ IsWitness 10 k := by decide +kernel

@[category test, AMS 11]
theorem witness_8 : IsWitness 8 8 ∧ ∀ k < 8, ¬ IsWitness 8 k := by decide +kernel

/-- Conjecture (A072872 %C line): if `n > 47` then `a(n) < prime(n)`, i.e. there is a
positive `k < prime n` with `n ∣ 2^k - k`. Checked for `47 < n ≤ 3000`. -/
@[category research solved, AMS 11]
theorem exists_witness_lt_prime (n : ℕ) (hn : 47 < n) : ∃ k, k < prime n ∧ IsWitness n k := by
  sorry

end OeisA072872
