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
# Conjectures associated with A256370

Positive integers n such that n^4 + (n+1)^4 + (n+2)^4 + (n+3)^4 + (n+4)^4 is prime: 7, 25, 97, 115, 145, 169, ...

*References:*
- [A256370](https://oeis.org/A256370)
-/

@[expose] public section

namespace OeisA256370

/-- A256370: `n ≥ 1` such that `n^4 + (n+1)^4 + (n+2)^4 + (n+3)^4 + (n+4)^4` is prime. -/
def InA256370 (n : ℕ) : Prop :=
  0 < n ∧ (n ^ 4 + (n + 1) ^ 4 + (n + 2) ^ 4 + (n + 3) ^ 4 + (n + 4) ^ 4).Prime

@[category test, AMS 11]
theorem in_7 : InA256370 7 := ⟨by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem in_25 : InA256370 25 := ⟨by norm_num, by norm_num⟩

@[category test, AMS 11]
theorem not_in_1 : ¬ InA256370 1 := by
  rintro ⟨_, h⟩; norm_num at h

/-- Conjecture (A256370 %C line, "NK(n,k) conjecture"): all terms are `≡ 1 (mod 6)`.
The terms start `7, 25, 97, 115, 145, 169, 223, 247, 343, 379, 385, ...`.
(A short proof exists: with `m = n + 2` the sum is `5m^4 + 60m^2 + 34`, which is `≡ m (mod 2)` and
`≡ 2m^4 + 1 (mod 3)`, so a prime value needs `m` odd and `3 ∣ m`.) -/
@[category research solved, AMS 11]
theorem mod_six (n : ℕ) (hn : InA256370 n) : n % 6 = 1 := by
  sorry

end OeisA256370
