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
import Blackdrome.Statements.OEIS_A000704_1

open OeisA000704 in

noncomputable def Fq (n k : ℕ) : ℚ :=
  if 2 * k ≤ n then (n.factorial : ℚ) / (2 ^ k * k.factorial * (n - 2 * k).factorial) else 0

lemma Fq_zero (n : ℕ) : Fq n 0 = 1 := by
  simp [Fq, Nat.factorial_ne_zero]

lemma Fq_big (n k : ℕ) (h : n < k) : Fq n k = 0 := by
  unfold Fq; rw [if_neg (by omega)]

lemma Fq_rec (n k : ℕ) : Fq (n + 2) (k + 1) = Fq (n + 1) (k + 1) + (n + 1) * Fq n k := by
  rcases lt_trichotomy n (2 * k) with h | h | h
  · unfold Fq
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  · subst h
    unfold Fq
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    have e1 : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
    rw [e1]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one]
    have := Nat.factorial_pos k
    have h2 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (k.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * k + 1 + j := ⟨n - (2 * k + 1), by omega⟩
    unfold Fq
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    have e1 : 2 * k + 1 + j + 2 - 2 * (k + 1) = j + 1 := by omega
    have e2 : 2 * k + 1 + j + 1 - 2 * (k + 1) = j := by omega
    have e3 : 2 * k + 1 + j - 2 * k = j + 1 := by omega
    rw [e1, e2, e3]
    have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h2 : (j.factorial : ℚ) ≠ 0 := by positivity
    have e4 : (2 * k + 1 + j + 2).factorial = (2 * k + 1 + j + 2) * (2 * k + 1 + j + 1) * (2 * k + 1 + j).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have e5 : (2 * k + 1 + j + 1).factorial = (2 * k + 1 + j + 1) * (2 * k + 1 + j).factorial := Nat.factorial_succ _
    rw [e4, e5, Nat.factorial_succ j, Nat.factorial_succ k]
    have h3 : ((2 * k + 1 + j).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

noncomputable def S (c : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), c ^ k * Fq n k

lemma S_big (c : ℚ) (n N : ℕ) (h : n + 1 ≤ N) :
    ∑ k ∈ Finset.range N, c ^ k * Fq n k = S c n := by
  unfold S
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro k _ hk
  simp only [Finset.mem_range] at hk
  rw [Fq_big n k (by omega)]; simp

lemma S_rec (c : ℚ) (n : ℕ) : S c (n + 2) = S c (n + 1) + c * (n + 1) * S c n := by
  have h1 := S_big c (n + 2) (n + 3) (by omega)
  have h2 := S_big c (n + 1) (n + 3) (by omega)
  have h3 := S_big c n (n + 2) (by omega)
  rw [← h1, ← h2, ← h3, Finset.sum_range_succ' _ (n + 2), Finset.sum_range_succ' _ (n + 2)]
  simp only [Fq_rec, Fq_zero, pow_zero, mul_one]
  have : ∀ k ∈ Finset.range (n + 2), c ^ (k + 1) * (Fq (n + 1) (k + 1) + (n + 1) * Fq n k)
      = c ^ (k + 1) * Fq (n + 1) (k + 1) + c * (n + 1) * (c ^ k * Fq n k) := by
    intros; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma five (c : ℚ) (hc : c = 1 ∨ c = -1) (s : ℕ → ℚ)
    (h : ∀ n, s (n + 2) = s (n + 1) + c * (n + 1) * s n) (m : ℕ) :
    s (m + 5) - 3 * s (m + 4) + 3 * s (m + 3) - s (m + 2)
      - (m + 4) * (m + 2) * s (m + 1) + (m + 2) * (m + 1) * s m = 0 := by
  have a3 : s (m + 3) = _ := h (m + 1)
  have a4 : s (m + 4) = _ := h (m + 2)
  have a5 : s (m + 5) = _ := h (m + 3)
  have a2 := h m
  push_cast at a3 a4 a5 a2
  rw [a5, a4, a3, a2]
  rw [a3, a2] at a4
  rcases hc with rfl | rfl <;> ring_nf <;> simp

lemma dvd2 (k : ℕ) : 2 ^ k * k.factorial ∣ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [this, pow_succ, Nat.factorial_succ]
    have h : 2 ^ k * 2 * ((k + 1) * k.factorial) = (2 * k + 2) * (2 ^ k * k.factorial) := by ring
    rw [h]
    rw [mul_assoc]
    exact mul_dvd_mul_left _ (ih.mul_left _)

lemma dvd_aux (n k : ℕ) (h : 2 * k ≤ n) :
    2 ^ k * k.factorial * (n - 2 * k).factorial ∣ n.factorial := by
  obtain ⟨q, hq⟩ := dvd2 k
  refine ⟨n.choose (2 * k) * q, ?_⟩
  have := Nat.choose_mul_factorial_mul_factorial h
  rw [← this, hq]; ring

lemma Fq_cast (n k : ℕ) (h : 2 * k ≤ n) :
    ((n.factorial / (2 ^ k * k.factorial * (n - 2 * k).factorial) : ℕ) : ℚ) = Fq n k := by
  rw [Nat.cast_div (dvd_aux n k h) (by positivity)]
  simp [Fq, h]

lemma a_eq (n : ℕ) : (OeisA000704.a n : ℚ) = (S 1 n + S (-1) n) / 2 := by
  unfold OeisA000704.a S
  push_cast
  have h1 : ∀ k ∈ (Finset.range (n / 2 + 1)).filter Even,
      ((n.factorial / (2 ^ k * k.factorial * (n - 2 * k).factorial) : ℕ) : ℚ) = Fq n k := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Fq_cast n k (by omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_filter]
  have h2 : ∑ k ∈ Finset.range (n / 2 + 1), (if Even k then Fq n k else 0)
      = ∑ k ∈ Finset.range (n + 1), (if Even k then Fq n k else 0) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    simp only [Finset.mem_range] at hk
    have : Fq n k = 0 := by unfold Fq; rw [if_neg (by omega)]
    simp [this]
  rw [h2, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rcases Nat.even_or_odd k with he | ho
  · simp [he, he.neg_pow]
  · simp [ho, ho.neg_pow, Nat.not_even_iff_odd.mpr ho]

theorem solution : type_of% @_root_.OeisA000704.a000704_recurrence := by
  intro m
  have h1 := five 1 (Or.inl rfl) (S 1) (S_rec 1) m
  have h2 := five (-1) (Or.inr rfl) (S (-1)) (S_rec (-1)) m
  have : ((OeisA000704.a (m + 5) : ℤ) - 3 * OeisA000704.a (m + 4) + 3 * OeisA000704.a (m + 3) - OeisA000704.a (m + 2)
      - (m + 4) * (m + 2) * OeisA000704.a (m + 1) + (m + 2) * (m + 1) * OeisA000704.a m : ℤ) = 0 := by
    have key : (((OeisA000704.a (m + 5) : ℤ) - 3 * OeisA000704.a (m + 4) + 3 * OeisA000704.a (m + 3) - OeisA000704.a (m + 2)
      - (m + 4) * (m + 2) * OeisA000704.a (m + 1) + (m + 2) * (m + 1) * OeisA000704.a m : ℤ) : ℚ) = 0 := by
      push_cast
      rw [a_eq, a_eq, a_eq, a_eq, a_eq, a_eq]
      linear_combination (1 / 2 : ℚ) * h1 + (1 / 2 : ℚ) * h2
    exact_mod_cast key
  exact this
