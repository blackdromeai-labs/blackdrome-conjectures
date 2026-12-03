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
import Blackdrome.Statements.OEIS_A068012_1

open OeisA068012

def gg (n r : ℕ) : ℕ :=
  ∑ s ∈ (Finset.Icc 1 n).powerset, if (∑ i ∈ s, i) % 6 = r then 1 else 0

lemma a_eq_gg (n : ℕ) : a n = gg n 0 := by
  unfold a gg
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Nat.dvd_iff_mod_eq_zero]

lemma gg_rec (n r : ℕ) (hr : r < 6) :
    gg (n + 1) r = gg n r + gg n ((r + 6 - (n + 1) % 6) % 6) := by
  unfold gg
  have hn : (n + 1) ∉ Finset.Icc 1 n := by simp
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x; simp; omega]
  rw [Finset.sum_powerset_insert hn]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : (n + 1) ∉ s := fun h => hn (Finset.mem_powerset.mp hs h)
  rw [Finset.sum_insert hs']
  refine if_congr ?_ rfl rfl
  omega

lemma step1 (n a b : ℕ) (hn : n % 3 = 0)
    (H : ∀ r < 6, gg n r = if r % 3 = 0 then a else b) :
    ∀ r < 6, gg (n + 1) r = if r % 3 = 2 then 2 * b else a + b := by
  intro r hr
  rw [gg_rec n r hr, H r hr, H _ (by omega)]
  split_ifs <;> omega

lemma step2 (n a b : ℕ) (hn : n % 3 = 1)
    (H : ∀ r < 6, gg n r = if r % 3 = 2 then 2 * b else a + b) :
    ∀ r < 6, gg (n + 1) r = if r % 3 = 0 then 2 * a + 2 * b else a + 3 * b := by
  intro r hr
  rw [gg_rec n r hr, H r hr, H _ (by omega)]
  split_ifs <;> omega

lemma step3 (n a b : ℕ) (hn : n % 3 = 2)
    (H : ∀ r < 6, gg n r = if r % 3 = 0 then 2 * a + 2 * b else a + 3 * b) :
    ∀ r < 6, gg (n + 1) r = if r % 3 = 0 then 4 * a + 4 * b else 2 * a + 6 * b := by
  intro r hr
  rw [gg_rec n r hr, H r hr, H _ (by omega)]
  split_ifs <;> omega

lemma state (k : ℕ) : ∃ a b, ∀ r < 6, gg (3 * k + 3) r = if r % 3 = 0 then a else b := by
  induction k with
  | zero =>
    refine ⟨2, 1, ?_⟩
    decide +kernel
  | succ k ih =>
    obtain ⟨a, b, H⟩ := ih
    have h1 := step1 _ a b (by omega) H
    have h2 := step2 _ a b (by omega) h1
    have h3 := step3 _ a b (by omega) h2
    exact ⟨4 * a + 4 * b, 2 * a + 6 * b, by
      intro r hr
      have := h3 r hr
      rw [show 3 * (k + 1) + 3 = 3 * k + 3 + 1 + 1 + 1 by ring]
      exact this⟩

theorem solution : type_of% @_root_.OeisA068012.a068012_double := by
  intro n hn h3
  rw [a_eq_gg, a_eq_gg]
  by_cases h : n = 3
  · subst h; decide +kernel
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 6 ∨ n = 3 * k + 5 := ⟨(n - 5) / 3, by omega⟩
  obtain ⟨a, b, H⟩ := state k
  have h1 := step1 _ a b (by omega) H
  have h2 := step2 _ a b (by omega) h1
  have h3' := step3 _ a b (by omega) h2
  have x1 := h1 0 (by omega)
  have x2 := h2 0 (by omega)
  have x3 := h3' 0 (by omega)
  simp at x1 x2 x3
  rcases hk with rfl | rfl
  · rw [show 3 * k + 6 - 1 = 3 * k + 3 + 1 + 1 by omega, show 3 * k + 6 = 3 * k + 3 + 1 + 1 + 1 by ring]
    omega
  · rw [show 3 * k + 5 - 1 = 3 * k + 3 + 1 by omega, show 3 * k + 5 = 3 * k + 3 + 1 + 1 by ring]
    omega
