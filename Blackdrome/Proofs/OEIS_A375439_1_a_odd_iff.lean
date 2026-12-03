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
import Blackdrome.Statements.OEIS_A375439_1

open Polynomial

namespace BdrA375439

open OeisA375439

def P (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if 1 ≤ i ∧ 1 ≤ j ∧ i + j < n then f i * f j * f (n - i - j) else 0

def N (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (if n = 2 then 3 else 0) + 2 * P f n + (if n % 3 = 0 then f (n / 3) else 0)

lemma step_eq (L : List ℕ) : step L = L ++ [N (fun i => L.getD i 0) L.length / 3] := rfl

lemma s_len (m : ℕ) : (step^[m] [0, 1]).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', step_eq, List.length_append, ih]; rfl

lemma getD_step (L : List ℕ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  rw [step_eq, List.getD_append _ _ _ _ h]

lemma s_mono (m k i : ℕ) (h : i < m + 2) :
    (step^[m + k] [0, 1]).getD i 0 = (step^[m] [0, 1]).getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', getD_step _ _ (by rw [s_len]; omega), ih]

lemma s_get (m i : ℕ) (h : i ≤ m + 1) : (step^[m] [0, 1]).getD i 0 = a i := by
  unfold a
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have := s_mono 0 m 0 (by omega)
    simp only [Nat.zero_add] at this
    rw [this]
  · have := s_mono (i - 1) (m - (i - 1)) i (by omega)
    rw [show i - 1 + (m - (i - 1)) = m by omega] at this
    exact this

lemma P_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → f i = g i) : P f n = P g n := by
  unfold P
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  split_ifs with hc
  · rw [h i hi, h j hj, h (n - i - j) (by omega)]
  · rfl

lemma N_congr (f g : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) (h : ∀ i, i < n → f i = g i) :
    N f n = N g n := by
  unfold N
  rw [P_congr f g n h, h (n / 3) (by omega)]

lemma a_rec (n : ℕ) (hn : 2 ≤ n) : a n = N a n / 3 := by
  have e : a n = (step (step^[n - 2] [0, 1])).getD n 0 := by
    unfold a
    rw [show n - 1 = (n - 2) + 1 by omega, Function.iterate_succ_apply']
  rw [e, step_eq, s_len, show n - 2 + 2 = n by omega]
  rw [List.getD_append_right _ _ _ _ (by rw [s_len]; omega)]
  rw [s_len, show n - (n - 2 + 2) = 0 by omega]
  simp only [List.getD_cons_zero]
  congr 1
  apply N_congr _ _ _ hn
  intro i hi
  exact s_get _ _ (by omega)

lemma P_mod3 (f : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) :
    ((P f n : ℕ) : ZMod 3) = if n % 3 = 0 then ((f (n / 3) : ℕ) : ZMod 3) else 0 := by
  set g : ℕ → ZMod 3 := fun i => if 1 ≤ i then (f i : ZMod 3) else 0 with hg
  set p : (ZMod 3)[X] := ∑ i ∈ Finset.range n, C (g i) * X ^ i with hp
  have coeff_p : ∀ m, p.coeff m = if m < n then g m else 0 := by
    intro m
    simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have hB : (p ^ 3).coeff n = if n % 3 = 0 then ((f (n / 3) : ℕ) : ZMod 3) else 0 := by
    rw [← ZMod.expand_card, coeff_expand (by norm_num), coeff_p]
    by_cases h : n % 3 = 0
    · rw [if_pos (by omega), if_pos h, if_pos (by omega), hg]
      simp only
      rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg h]
  have hA : (p ^ 3).coeff n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ∑ k ∈ Finset.range n, (if n = i + j + k then g i * g j * g k else 0) := by
    rw [pow_three]
    simp only [hp, Finset.sum_mul, Finset.mul_sum, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [show C (g k) * X ^ k * (C (g j) * X ^ j * (C (g i) * X ^ i)) =
      C (g i * g j * g k) * X ^ (i + j + k) by simp only [C_mul, pow_add]; ring]
    rw [coeff_C_mul_X_pow]
  rw [← hB, hA]
  unfold P
  push_cast
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [Finset.sum_eq_single (n - i - j)]
  · by_cases hc : 1 ≤ i ∧ 1 ≤ j ∧ i + j < n
    · rw [if_pos hc, if_pos (by omega)]
      simp only [hg]
      rw [if_pos hc.1, if_pos hc.2.1, if_pos (by omega)]
    · rw [if_neg hc]
      split_ifs with h1
      · simp only [hg]
        by_cases h2 : 1 ≤ i
        · by_cases h3 : 1 ≤ j
          · rw [show n - i - j = 0 by omega]
            simp
          · simp [h3]
        · simp [h2]
      · rfl
  · intro k _ hk
    rw [if_neg (by omega)]
  · intro hk
    simp only [Finset.mem_range] at hk
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [hg]

lemma N_dvd (f : ℕ → ℕ) (n : ℕ) (hn : 2 ≤ n) : 3 ∣ N f n := by
  rw [← ZMod.natCast_eq_zero_iff]
  unfold N
  push_cast
  rw [P_mod3 f n hn]
  have h3 : (3 : ZMod 3) = 0 := rfl
  split_ifs <;> simp [h3] <;> ring_nf <;> simp [h3]

lemma a_par (n : ℕ) (hn : 2 ≤ n) :
    a n % 2 = ((if n = 2 then 1 else 0) + (if n % 3 = 0 then a (n / 3) else 0)) % 2 := by
  obtain ⟨c, hc⟩ := N_dvd a n hn
  have h1 : a n = c := by rw [a_rec n hn, hc]; omega
  have h2 := hc
  unfold N at h2
  split_ifs at h2 ⊢ <;> omega

def Q (n : ℕ) : Prop := ∃ k : ℕ, n = 3 ^ k ∨ n = 2 * 3 ^ k

lemma Q_three (m : ℕ) (hm : 1 ≤ m) : Q (3 * m) ↔ Q m := by
  constructor
  · rintro ⟨k, hk | hk⟩
    · rcases k with _ | k
      · simp only [pow_zero] at hk; omega
      · exact ⟨k, Or.inl (by rw [pow_succ] at hk; omega)⟩
    · rcases k with _ | k
      · simp only [pow_zero] at hk; omega
      · exact ⟨k, Or.inr (by rw [pow_succ] at hk; omega)⟩
  · rintro ⟨k, hk | hk⟩
    · exact ⟨k + 1, Or.inl (by rw [pow_succ]; omega)⟩
    · exact ⟨k + 1, Or.inr (by rw [pow_succ]; omega)⟩

lemma Q_not (n : ℕ) (hn : 3 ≤ n) (h3 : n % 3 ≠ 0) : ¬ Q n := by
  rintro ⟨k, hk | hk⟩
  · rcases k with _ | k
    · simp only [pow_zero] at hk; omega
    · rw [pow_succ] at hk; omega
  · rcases k with _ | k
    · simp only [pow_zero] at hk; omega
    · rw [pow_succ] at hk; omega

lemma a_one : a 1 = 1 := by decide +kernel

theorem main (n : ℕ) (hn : 1 ≤ n) : a n % 2 = 1 ↔ Q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · rw [a_one]; exact ⟨fun _ => ⟨0, Or.inl rfl⟩, fun _ => rfl⟩
    · rw [a_par 2 le_rfl]; exact ⟨fun _ => ⟨0, Or.inr rfl⟩, fun _ => rfl⟩
    · rw [a_par n (by omega)]
      by_cases hd : n % 3 = 0
      · have hm : n = 3 * (n / 3) := by omega
        rw [if_neg (by omega), if_pos hd, Nat.zero_add, ih (n / 3) (by omega) (by omega),
          hm, Q_three _ (by omega), ← hm]
      · rw [if_neg (by omega), if_neg hd]
        simp only [Nat.add_zero, Nat.zero_mod, zero_ne_one, false_iff]
        exact Q_not n h3 hd

end BdrA375439

theorem solution : type_of% @_root_.OeisA375439.a_odd_iff := by
  intro n hn
  exact BdrA375439.main n hn
