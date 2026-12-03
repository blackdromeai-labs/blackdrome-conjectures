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
import Blackdrome.Statements.OEIS_A380056_1

namespace OeisA380056Sol
open OeisA380056

def Q (L : List ℤ) : Prop := L.getD 0 0 = 1 ∧ ∀ i, 1 ≤ i → 4 ∣ L.getD i 0

lemma step_new_dvd (L : List ℤ) :
    (4 : ℤ) ∣ (if L.length % 2 = 1 then 0 else
      -∑ i ∈ Finset.range (L.length / 2), (Nat.choose L.length (2 * (i + 1)) : ℤ) * (-1) ^ (i + 1)
        * 2 ^ (2 * (i + 1)) * L.getD (L.length - 2 * (i + 1)) 0) := by
  split_ifs
  · exact dvd_zero _
  · refine (Dvd.dvd.neg_right (Finset.dvd_sum fun i _ => ?_))
    refine Dvd.dvd.mul_right (Dvd.dvd.mul_left ?_ _) _
    rw [pow_mul, pow_succ]
    exact Dvd.intro_left _ rfl

lemma Q_step (L : List ℤ) (hL : L ≠ []) (h : Q L) : Q (step L) ∧ step L ≠ [] := by
  obtain ⟨h0, h1⟩ := h
  have hlen : 0 < L.length := List.length_pos_iff.mpr hL
  refine ⟨⟨?_, fun i hi => ?_⟩, by simp [step]⟩
  · simp only [step, List.getD_eq_getElem?_getD] at h0 ⊢
    rw [List.getElem?_append_left hlen]; exact h0
  · have hd := step_new_dvd L
    simp only [step]
    generalize (if L.length % 2 = 1 then (0:ℤ) else _) = x at hd ⊢
    simp only [List.getD_eq_getElem?_getD] at h1 ⊢
    rcases lt_trichotomy i L.length with hlt | heq | hgt
    · rw [List.getElem?_append_left hlt]; exact h1 i hi
    · subst heq; simp [hd]
    · rw [List.getElem?_append_right hgt.le]
      rw [List.getElem?_eq_none (by simp; omega)]; simp

lemma Q_iter (n : ℕ) : Q (step^[n] [1]) ∧ step^[n] [1] ≠ [] := by
  induction n with
  | zero =>
    refine ⟨⟨rfl, fun i hi => ?_⟩, by simp⟩
    rcases i with _ | i
    · omega
    · simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Q_step _ ih.2 ih.1

lemma u_zero : u 0 = 1 := rfl

lemma u_dvd (n : ℕ) (hn : 1 ≤ n) : 4 ∣ u n := (Q_iter n).1.2 n hn

end OeisA380056Sol

open OeisA380056 OeisA380056Sol in
theorem solution : type_of% @_root_.OeisA380056.a_mod_four := by
  intro n hn
  have hS : (4 : ℤ) ∣ ∑ k ∈ Finset.Ico 1 n, (Nat.choose n k : ℤ) * u (n - k) :=
    Finset.dvd_sum fun k hk => by
      rw [Finset.mem_Ico] at hk
      exact Dvd.dvd.mul_left (u_dvd _ (by omega)) _
  have ha : a n = ∑ k ∈ Finset.Ico 1 n, (Nat.choose n k : ℤ) * u (n - k) + 1 := by
    unfold a
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp, Finset.sum_Ico_succ_top hn]
    simp [u_zero]
  omega
