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
import Blackdrome.Statements.OEIS_A104863_1

theorem solution : ¬ (type_of% @_root_.OeisA104863.a_rec) := by
  intro h
  have h17 := h 17 (le_refl _)
  rw [show (17 : ℕ) - 2 = 15 from rfl, show (17 : ℕ) - 4 = 13 from rfl,
    OeisA104863.a_17, OeisA104863.a_15, OeisA104863.a_13] at h17
  omega
