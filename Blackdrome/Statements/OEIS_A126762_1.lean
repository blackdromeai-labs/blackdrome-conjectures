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
# Conjectures associated with A126762

a(n) is the least k > n such that the remainder when n^k is divided by k is n: 2, 3, 5, 5, 7, 7, 11, 9, ...

*References:*
- [A126762](https://oeis.org/A126762)
-/

@[expose] public section

namespace OeisA126762

/-- A126762: `a(n)` is the least `k > n` such that the remainder when `n^k` is divided by `k` is `n`
(offset 1). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | n < k ∧ n ^ k % k = n}

/-- Helper: `a n = m` once `m` satisfies the condition and no smaller `k > n` does. -/
theorem a_eq_of (n m : ℕ) (h1 : n < m) (h2 : n ^ m % m = n)
    (h3 : ∀ k < m, n < k → n ^ k % k ≠ n) : a n = m := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, h2⟩
  · have hne : {k : ℕ | n < k ∧ n ^ k % k = n}.Nonempty := ⟨m, h1, h2⟩
    have hm := Nat.sInf_mem hne
    by_contra hlt
    exact h3 _ (not_le.mp hlt) hm.1 hm.2

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := a_eq_of 1 2 (by decide) (by decide) (by decide)

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := a_eq_of 3 5 (by decide) (by decide) (by decide)

@[category test, AMS 11]
theorem a_8 : a 8 = 9 := a_eq_of 8 9 (by decide) (by decide) (by decide)

/-- Data at `n = 363`: `a(363) = 366`, although `gcd(363, 366) = 3`. -/
@[category test, AMS 11]
theorem a_363 : a 363 = 366 :=
  a_eq_of 363 366 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Conjecture (Thomas Ordowski, Aug 03 2018), A126762: `a(n)` is the smallest number `k > n` such
that `n^(k-1) == 1 (mod k)`. (This is false at `n = 363`: `a(363) = 366` is not coprime to `363`,
while the least `k > 363` with `363^(k-1) == 1 (mod k)` is `367`; other small counterexamples
`n = 801, 2115, 3145, 4535, ...`.) -/
@[category research solved, AMS 11]
theorem a_eq_sInf_pow_pred (n : ℕ) (hn : 1 ≤ n) :
    a n = sInf {k : ℕ | n < k ∧ n ^ (k - 1) ≡ 1 [MOD k]} := by
  sorry

end OeisA126762
