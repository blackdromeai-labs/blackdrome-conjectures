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
import Blackdrome.Statements.OEIS_A126762_1

theorem solution : ¬ (type_of% @_root_.OeisA126762.a_eq_sInf_pow_pred) := by
  intro h
  have h1 := h 363 (by norm_num)
  rw [OeisA126762.a_363] at h1
  have hne : {k : ℕ | 363 < k ∧ 363 ^ (k - 1) ≡ 1 [MOD k]}.Nonempty := by
    refine ⟨367, ?_⟩
    show 363 < 367 ∧ 363 ^ (367 - 1) ≡ 1 [MOD 367]
    exact ⟨by norm_num, by decide +kernel⟩
  have hm := Nat.sInf_mem hne
  rw [← h1] at hm
  have h2 : 363 ^ (366 - 1) ≡ 1 [MOD 366] := hm.2
  revert h2
  decide +kernel
