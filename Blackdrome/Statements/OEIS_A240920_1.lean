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
# Conjectures associated with A240920

Prime numbers that occur as divisors of numbers of the form m^2 + 5: 2, 3, 5, 7, 23, 29, 41, 43, 47, 61, 67, 83, ...

*References:*
- [A240920](https://oeis.org/A240920)
-/

@[expose] public section

namespace OeisA240920

/-- A240920: `p` is a prime dividing some number of the form `m^2 + 5`. -/
def InA240920 (p : ℕ) : Prop := p.Prime ∧ ∃ m : ℕ, p ∣ m ^ 2 + 5

@[category test, AMS 11]
theorem in_7 : InA240920 7 := ⟨by norm_num, 3, by norm_num⟩

@[category test, AMS 11]
theorem in_29 : InA240920 29 := ⟨by norm_num, 13, by norm_num⟩

@[category test, AMS 11]
theorem not_in_11 : ∀ m < 11, ¬ 11 ∣ m ^ 2 + 5 := by decide +kernel

/-- Conjecture (A240920 %C line): a prime is a divisor of some `m^2 + 5` if and only if its
next-to-last decimal digit is even (the sequence is `2, 3, 5, 7, 23, 29, 41, 43, 47, 61, 67, 83, ...`).
Verified for all primes `p < 20000`; this should follow from quadratic reciprocity
(`-5` is a square mod `p` iff `p ≡ 1, 3, 7, 9 (mod 20)` or `p ∈ {2, 5}`). -/
@[category research solved, AMS 11]
theorem iff_even_tens_digit (p : ℕ) (hp : p.Prime) :
    (∃ m : ℕ, p ∣ m ^ 2 + 5) ↔ Even (p / 10 % 10) := by
  sorry

end OeisA240920
