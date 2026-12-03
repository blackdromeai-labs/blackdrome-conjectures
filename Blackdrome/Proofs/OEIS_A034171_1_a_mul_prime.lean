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
import Blackdrome.Statements.OEIS_A034171_1

theorem a349 : OeisA034171.a 349 % 49 = 31 := by decide +kernel

theorem a49 : OeisA034171.a 49 % 49 = 17 := by decide +kernel

theorem solution : ¬ (type_of% @_root_.OeisA034171.a_mul_prime) := by
  intro h
  have h7 : Nat.Prime 7 := by norm_num
  have hc := h 7 50 h7 (by norm_num) (by norm_num) (by
    rintro ⟨j, k, hj, hk1, hk2, he⟩
    norm_num at hj hk2
    interval_cases j <;> omega)
  norm_num at hc
  unfold Nat.ModEq at hc
  rw [a349, a49] at hc
  exact absurd hc (by norm_num)
