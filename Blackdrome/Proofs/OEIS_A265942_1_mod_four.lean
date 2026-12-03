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
import Blackdrome.Statements.OEIS_A265942_1

namespace OeisA265942Sol
open OeisA265942

def step (l : List ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k + 2) * ((n - k + 2 : ℕ) : ℤ) ^ k * l[k]!

lemma seq_succ (N : ℕ) : seq (N + 1) = seq N ++ [step (seq N) N] := by
  unfold seq
  rw [List.range_succ, List.foldl_append]
  rfl

lemma seq_len (N : ℕ) : (seq N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => rw [seq_succ, List.length_append, ih]; rfl

lemma seq_get (N k : ℕ) (hk : k ≤ N) : (seq N)[k]! = a k := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with h | h
    · rw [seq_succ, getElem!_pos (seq N ++ _) k (by simp [seq_len]; omega),
        List.getElem_append_left (by simp [seq_len]; omega), ← getElem!_pos, ih (by omega)]
    · obtain rfl : k = N + 1 := by omega
      rfl

lemma a_succ (n : ℕ) : a (n + 1) =
    ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k + 2) * ((n - k + 2 : ℕ) : ℤ) ^ k * a k := by
  have : a (n + 1) = step (seq n) n := by
    unfold a
    rw [seq_succ, getElem!_pos (seq n ++ _) (n + 1) (by simp [seq_len]),
      List.getElem_append_right (by simp [seq_len])]
    simp [seq_len]
  rw [this, step]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [seq_get n k (by simp at hk; omega)]

lemma term_mod (n k : ℕ) (hk3 : 3 ≤ k) (hkn : k ≤ n) (t : ℤ) :
    (4 : ℤ) ∣ 2 * ((n : ℤ) + k) - (-1) ^ (n - k + 2) * ((n - k + 2 : ℕ) : ℤ) ^ k * (2 + 4 * t) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hx : ((n - (j + 1) + 2 : ℕ) : ℤ) = n + 2 - (j + 1 : ℕ) := by push_cast; omega
  generalize hX : n - (j + 1) + 2 = x at hx ⊢
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
  · have hm : ((2 * m : ℕ) : ℤ) = 2 * m := by push_cast; ring
    rw [hm] at hx ⊢
    rw [pow_mul, pow_succ]
    norm_num
    exact Dvd.intro (m + (j + 1 : ℕ) - 1 - m * (2 * m) ^ j * (1 + 2 * t)) (by push_cast at hx ⊢; linear_combination 2 * hx)
  · obtain ⟨i, hi⟩ := (odd_two_mul_add_one (m : ℤ)).pow (n := j + 1)
    have hm : ((2 * m + 1 : ℕ) : ℤ) = 2 * m + 1 := by push_cast; ring
    rw [hm] at hx ⊢
    rw [hi, pow_succ, pow_mul]
    norm_num
    exact Dvd.intro (m + (j + 1 : ℕ) - 1 + i + 1 + t * (2 * i + 1)) (by push_cast at hx ⊢; linear_combination 2 * hx)

lemma gauss (m : ℕ) (hm : 2 ≤ m) : 2 * ∑ k ∈ Finset.Ico 3 (m + 1), (k : ℤ) = m * (m + 1) - 6 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    push_cast; ring

lemma main (n : ℕ) (hn : 3 ≤ n) : a n ≡ 2 [ZMOD 4] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    rw [a_3]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Int.modEq_iff_dvd, a_succ, ← Finset.sum_range_add_sum_Ico _ (show 3 ≤ m + 1 by omega)]
  have hD : (4 : ℤ) ∣ ∑ k ∈ Finset.Ico 3 (m + 1), (2 * ((m : ℤ) + k) -
      (-1) ^ (m - k + 2) * ((m - k + 2 : ℕ) : ℤ) ^ k * a k) := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    obtain ⟨t, ht⟩ := (ih k (by omega) hk.1).symm.dvd
    have : a k = 2 + 4 * t := by linarith
    rw [this]
    exact term_mod m k hk.1 (by omega) t
  rw [Finset.sum_sub_distrib] at hD
  have hQ : ∑ k ∈ Finset.Ico 3 (m + 1), 2 * ((m : ℤ) + k) = 2 * m * (m - 2) + m * (m + 1) - 6 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add, gauss m (by omega)]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hQ] at hD
  obtain ⟨c, hc⟩ := hD
  generalize ∑ k ∈ Finset.Ico 3 (m + 1), (-1) ^ (m - k + 2) * ((m - k + 2 : ℕ) : ℤ) ^ k * a k = S at hc ⊢
  have h0 : m - 0 + 2 = m + 2 := by omega
  have h1 : m - 1 + 2 = m + 1 := by omega
  have h2 : m - 2 + 2 = m := by omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, a_0, a_1, a_2] at hc ⊢
  push_cast at hc ⊢
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
  · simp only [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_one, neg_mul, mul_neg, neg_neg] at ⊢
    push_cast at hc ⊢
    exact ⟨2 - 4 * r ^ 2 + 2 * r + c, by linear_combination hc⟩
  · simp only [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_one, neg_mul, mul_neg, neg_neg] at ⊢
    push_cast at hc ⊢
    exact ⟨2 - 2 * r ^ 2 - r + c, by linear_combination hc⟩

end OeisA265942Sol

theorem solution : type_of% @_root_.OeisA265942.mod_four := by
  intro n hn
  exact OeisA265942Sol.main n hn
