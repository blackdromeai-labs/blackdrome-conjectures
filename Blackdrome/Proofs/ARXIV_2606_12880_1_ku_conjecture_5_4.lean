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
import Blackdrome.Statements.ARXIV_2606_12880_1

def bdA6 : Finset (ZMod 6 × ZMod 6) :=
  {(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (1, 4), (2, 0), (2, 3), (3, 2), (3, 5),
    (4, 0), (4, 2), (5, 4), (5, 5)}

theorem bd_key6 : ∀ p : ZMod 6 × ZMod 6,
    ∀ d ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)] :
      List (ZMod 6 × ZMod 6)),
    2 ≤ ((Finset.range 6).image (fun i : ℕ => p + i • d) ∩ bdA6).card := by
  decide +kernel

theorem solution : ¬ (type_of% @_root_.Arxiv.«2606.12880».ku_conjecture_5_4) := by
  intro h
  refine h 6 (by norm_num) (by norm_num) ⟨bdA6, by decide, ?_⟩
  rintro L ⟨p, d, ⟨a, b, ha1, ha2, hb1, hb2, hab, rfl⟩, rfl⟩
  refine bd_key6 p _ ?_
  interval_cases a <;> interval_cases b <;> revert hab <;> decide
