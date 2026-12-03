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
import Blackdrome.Statements.OEIS_A097602_1

namespace OeisA097602

def M (k : ℕ) : ℕ := (3 * k - 1) / 2
def J (k : ℕ) : ℕ := if k % 2 = 0 then 6 else 3

lemma Jev (j : ℕ) : J (2 * j) = 6 := by unfold J; rw [if_pos (by omega)]
lemma Jod (j : ℕ) : J (2 * j + 1) = 3 := by unfold J; rw [if_neg (by omega)]

lemma nsq (m v : ℕ) (h1 : m * m < v) (h2 : v < (m + 1) * (m + 1)) (s : ℕ) : s * s ≠ v := by
  intro h
  have a : m < s := Nat.mul_self_lt_mul_self_iff.mp (h ▸ h1)
  have b : s < m + 1 := Nat.mul_self_lt_mul_self_iff.mp (h ▸ h2)
  omega

lemma Mstep (k : ℕ) (hk : 1 ≤ k) : M (k + 1) ^ 2 = M k ^ 2 + J k * k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : M (2 * (j + 1)) = 3 * j + 2 := by unfold M; omega
    have h2 : M (2 * (j + 1) + 1) = 3 * j + 4 := by unfold M; omega
    have h3 : J (2 * (j + 1)) = 6 := Jev _
    rw [h1, h2, h3]; ring
  · have h1 : M (2 * j + 1) = 3 * j + 1 := by unfold M; omega
    have h2 : M (2 * j + 1 + 1) = 3 * j + 2 := by unfold M; omega
    have h3 : J (2 * j + 1) = 3 := Jod _
    rw [h1, h2, h3]; ring

lemma nsq' (k i : ℕ) (hk : 1 ≤ k) (hi : 0 < i) (hJ : i < J k) (s : ℕ) :
    s * s ≠ M k ^ 2 + i * k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : M (2 * (j + 1)) = 3 * j + 2 := by unfold M; omega
    have h3 : J (2 * (j + 1)) = 6 := Jev _
    rw [h1]; rw [h3] at hJ
    interval_cases i
    · exact nsq (3*j+2) _ (by nlinarith) (by nlinarith) s
    · exact nsq (3*j+2) _ (by nlinarith) (by nlinarith) s
    · exact nsq (3*j+3) _ (by nlinarith) (by nlinarith) s
    · exact nsq (3*j+3) _ (by nlinarith) (by nlinarith) s
    · exact nsq (3*j+3) _ (by nlinarith) (by nlinarith) s
  · have h1 : M (2 * j + 1) = 3 * j + 1 := by unfold M; omega
    have h3 : J (2 * j + 1) = 3 := Jod _
    rw [h1]; rw [h3] at hJ
    interval_cases i
    · exact nsq (3*j+1) _ (by nlinarith) (by nlinarith) s
    · exact nsq (3*j+1) _ (by nlinarith) (by nlinarith) s

lemma Jle (k : ℕ) : 3 ≤ J k := by unfold J; split_ifs <;> omega

lemma step (n k i : ℕ) (hk : 1 ≤ k) (hi : i < J k) (h : aux n = (M k ^ 2 + i * k, k)) :
    aux (n + 1) = if i + 1 < J k then (M k ^ 2 + (i + 1) * k, k) else (M (k + 1) ^ 2, k + 1) := by
  have e : aux (n + 1) = (M k ^ 2 + i * k + k, k + if Nat.sqrt (M k ^ 2 + i * k + k) * Nat.sqrt (M k ^ 2 + i * k + k) = M k ^ 2 + i * k + k then 1 else 0) := by
    simp [aux, h]
  rw [e]
  by_cases h1 : i + 1 < J k
  · rw [if_pos h1]
    have hv : M k ^ 2 + i * k + k = M k ^ 2 + (i + 1) * k := by ring
    rw [hv, if_neg (nsq' k (i+1) hk (by omega) h1 _)]; rfl
  · rw [if_neg h1]
    have : i + 1 = J k := by omega
    have hv : M k ^ 2 + i * k + k = M (k + 1) ^ 2 := by rw [Mstep k hk, ← this]; ring
    rw [hv, if_pos (by rw [pow_two, Nat.sqrt_eq])]

lemma inv (n : ℕ) : ∃ k i, 1 ≤ k ∧ i < J k ∧ aux n = (M k ^ 2 + i * k, k) := by
  induction n with
  | zero => exact ⟨1, 0, le_rfl, by have := Jle 1; omega, by simp [aux, M]⟩
  | succ n ih =>
    obtain ⟨k, i, hk, hi, h⟩ := ih
    rw [step n k i hk hi h]
    split_ifs with h1
    · exact ⟨k, i + 1, hk, h1, rfl⟩
    · exact ⟨k + 1, 0, by omega, by have := Jle (k+1); omega, by simp⟩

lemma reach (k : ℕ) (hk : 1 ≤ k) : ∃ n, aux n = (M k ^ 2, k) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0, by simp [aux, M]⟩
  | succ k hk ih =>
    obtain ⟨n, hn⟩ := ih
    have : ∀ i, i < J k → aux (n + i) = (M k ^ 2 + i * k, k) := by
      intro i
      induction i with
      | zero => intro _; simpa using hn
      | succ i ihi =>
        intro hi
        have := step (n + i) k i hk (by omega) (ihi (by omega))
        rw [if_pos hi] at this
        rw [← add_assoc]; exact this
    have h := step (n + (J k - 1)) k (J k - 1) hk (by have := Jle k; omega)
      (by simpa using this (J k - 1) (by have := Jle k; omega))
    rw [if_neg (by have := Jle k; omega)] at h
    exact ⟨_, h⟩

theorem a097602_squares' (m : ℕ) : (∃ n, 1 ≤ n ∧ a n = m ^ 2) ↔ m % 3 ≠ 0 := by
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨k, i, hk, hi, h2⟩ := inv (n - 1)
    have h3 : M k ^ 2 + i * k = m ^ 2 := by
      have : a n = (aux (n - 1)).1 := rfl
      rw [h2] at this; simp at this; omega
    have hi0 : i = 0 := by
      by_contra hne
      exact nsq' k i hk (by omega) hi m (by rw [h3]; ring)
    subst hi0
    have : M k = m := by
      have : M k ^ 2 = m ^ 2 := by simpa using h3
      exact (Nat.pow_left_injective (by norm_num)) this
    subst this
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k <;> unfold M <;> omega
  · intro hm
    have : ∃ k, 1 ≤ k ∧ M k = m := by
      have : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h
      · exact ⟨2 * (m / 3) + 1, by omega, by unfold M; omega⟩
      · exact ⟨2 * (m / 3) + 2, by omega, by unfold M; omega⟩
    obtain ⟨k, hk, rfl⟩ := this
    obtain ⟨n, hn⟩ := reach k hk
    exact ⟨n + 1, by omega, by show (aux (n + 1 - 1)).1 = _; simp [hn]⟩

end OeisA097602

theorem solution : type_of% @_root_.OeisA097602.a097602_squares := by
  exact OeisA097602.a097602_squares'
