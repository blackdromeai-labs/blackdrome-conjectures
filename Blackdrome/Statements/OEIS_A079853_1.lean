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
# Conjectures associated with A079853

A079853: Primes p for which (p-2)! == 1 (mod p^2): 3, 11, 107, ...

*References:*
- [A079853](https://oeis.org/A079853)
-/

@[expose] public section

namespace OeisA079853

/-- `W p` says `(p - 2)! ≡ 1 (mod p^2)` (the defining condition of A079853, for `p` prime). -/
def W (p : ℕ) : Prop := Nat.factorial (p - 2) ≡ 1 [MOD p ^ 2]

instance (p : ℕ) : Decidable (W p) := by unfold W; infer_instance

@[category test, AMS 11]
theorem W_3 : W 3 := by decide

@[category test, AMS 11]
theorem W_11 : W 11 := by decide

@[category test, AMS 11]
theorem not_W_5 : ¬ W 5 := by decide

@[category test, AMS 11]
theorem not_W_7 : ¬ W 7 := by decide

/-- Conjecture (Thomas Ordowski, A079853 %C line, Jul 02 2020): the primes `p` with `Sum_(k=1..p-1) k^(1-p) == -1 (mod p^2)` are the odd terms
of A079853, i.e. for an odd prime `p`, `(p-2)! ≡ 1 (mod p^2)` iff `Sum_(k=1..p-1) k^(1-p) ≡ -1 (mod p^2)` (inverses taken in `ZMod (p^2)`).
Checked for all odd primes `p < 6000`. -/
@[category research solved, AMS 11]
theorem iff_sum_inv_pow (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    W p ↔ (∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 2))⁻¹) ^ (p - 1)) = -1 := by
  sorry

end OeisA079853
