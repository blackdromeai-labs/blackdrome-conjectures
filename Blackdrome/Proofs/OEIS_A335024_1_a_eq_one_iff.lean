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
import Blackdrome.Statements.OEIS_A335024_1

theorem a_624 : OeisA335024.a 624 = 5 := by decide +kernel

theorem solution : ¬ (type_of% @_root_.OeisA335024.a_eq_one_iff) := by
  intro h
  have h1 := (h 624 (by norm_num)).2 ⟨5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [a_624] at h1
  exact absurd h1 (by norm_num)
