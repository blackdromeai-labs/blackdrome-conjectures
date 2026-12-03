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
import Blackdrome.Statements.OEIS_A001008_1

open Finset Polynomial

namespace BdrHBala

lemma sum_Icc_one (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma key (n b : ℕ) :
    ∑ k ∈ Finset.range (n + 2), ((-1 : ℚ) ^ k * (Nat.choose (n + 1) k : ℚ)) *
      (Nat.choose (n + b * k) n : ℚ) = 0 := by
  set P : ℚ[X] := C (1 / (n.factorial : ℚ)) *
    (descPochhammer ℚ n).comp (C (n : ℚ) + C (b : ℚ) * X) with hP
  have hdeg : P.natDegree < n + 1 := by
    have h1 : ((descPochhammer ℚ n).comp (C (n : ℚ) + C (b : ℚ) * X)).natDegree ≤ n := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      rw [descPochhammer_natDegree]
      have : (C (n : ℚ) + C (b : ℚ) * X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp only [natDegree_C, zero_le, max_le_iff, true_and]
        exact (natDegree_C_mul_le _ _).trans (by simp)
      calc n * (C (n : ℚ) + C (b : ℚ) * X).natDegree ≤ n * 1 := Nat.mul_le_mul_left _ this
        _ = n := by ring
    have h2 := Polynomial.natDegree_C_mul_le (1 / (n.factorial : ℚ))
      ((descPochhammer ℚ n).comp (C (n : ℚ) + C (b : ℚ) * X))
    rw [hP]
    omega
  have hev : ∀ k : ℕ, P.eval (k : ℚ) = (Nat.choose (n + b * k) n : ℚ) := by
    intro k
    rw [hP, eval_mul, eval_C, eval_comp]
    have : eval (k : ℚ) (C (n : ℚ) + C (b : ℚ) * X) = ((n + b * k : ℕ) : ℚ) := by
      simp
    rw [this, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have h := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one] at h
  have h' : ∑ k ∈ Finset.range (n + 2), ((-1 : ℚ) ^ (n + 1) * ((-1 : ℚ) ^ k *
      (Nat.choose (n + 1) k : ℚ) * (Nat.choose (n + b * k) n : ℚ))) = 0 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [zsmul_eq_mul, hev]
    push_cast
    have : ((-1 : ℚ) ^ (n + 1)) = (-1) ^ (n + 1 - k) * (-1) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    have : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℚ) ^ (n + 1 - k) * (Nat.choose (n + 1) k : ℚ) *
      (Nat.choose (n + b * k) n : ℚ)) * this
  rw [← Finset.mul_sum] at h'
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact absurd h0 (pow_ne_zero _ (by norm_num))
  · exact h0

lemma key1 (n b : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ j * (Nat.choose (n + 1) (j + 1) : ℚ)) *
      (Nat.choose (n + b * (j + 1)) n : ℚ) = 1 := by
  have h := key n b
  rw [Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero, add_zero,
    Nat.choose_self, mul_one] at h
  have : ∑ j ∈ Finset.range (n + 1), ((-1 : ℚ) ^ (j + 1) * (Nat.choose (n + 1) (j + 1) : ℚ)) *
      (Nat.choose (n + b * (j + 1)) n : ℚ) = - ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ j * (Nat.choose (n + 1) (j + 1) : ℚ)) *
      (Nat.choose (n + b * (j + 1)) n : ℚ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith

lemma multi (b j r : ℕ) :
    Nat.choose ((b + 1) * (j + 1)) (j + 1) * Nat.choose (j + r + b * (j + 1)) r * (j + r + 1)
      = (b + 1) * (j + 1) * Nat.choose (j + r + 1) (j + 1) *
        Nat.choose (j + r + b * (j + 1)) (j + r) := by
  set B := b * (j + 1) with hB
  have hm : (b + 1) * (j + 1) = B + j + 1 := by rw [hB]; ring
  have A1 := Nat.add_one_mul_choose_eq (B + j) j
  have A2 := Nat.add_one_mul_choose_eq (j + r) j
  have A3 : Nat.choose (j + r + B) r * Nat.choose (B + j) j =
      Nat.choose (j + r + B) (j + r) * Nat.choose (j + r) j := by
    have c1 := Nat.choose_mul (n := j + r + B) (k := j + r) (s := j) (by omega)
    have c2 := Nat.choose_mul (n := j + r + B) (k := B + j) (s := j) (by omega)
    have e1 : Nat.choose (j + r + B) r = Nat.choose (j + r + B) (B + j) := by
      rw [Nat.choose_symm_of_eq_add]; omega
    have e2 : j + r + B - j = r + B := by omega
    have e3 : j + r - j = r := by omega
    have e4 : B + j - j = B := by omega
    rw [e2, e3] at c1
    rw [e2, e4] at c2
    rw [e1, c1, c2, Nat.choose_symm_add]
  rw [hm]
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < j + 1)
  calc (B + j + 1).choose (j + 1) * (j + r + B).choose r * (j + r + 1) * (j + 1)
      = ((B + j + 1).choose (j + 1) * (j + 1)) * (j + r + B).choose r * (j + r + 1) := by ring
    _ = ((B + j + 1) * (B + j).choose j) * (j + r + B).choose r * (j + r + 1) := by
        rw [A1]
    _ = (B + j + 1) * ((j + r + B).choose r * (B + j).choose j) * (j + r + 1) := by ring
    _ = (B + j + 1) * ((j + r + B).choose (j + r) * (j + r).choose j) * (j + r + 1) := by
        rw [A3]
    _ = (B + j + 1) * (j + r + B).choose (j + r) * ((j + r + 1) * (j + r).choose j) := by ring
    _ = (B + j + 1) * (j + r + B).choose (j + r) * ((j + r + 1).choose (j + 1) * (j + 1)) := by
        rw [A2]
    _ = (B + j + 1) * (j + r + 1).choose (j + 1) * (j + r + B).choose (j + r) * (j + 1)
        := by ring

lemma Eterm (b n j : ℕ) (hj : j ≤ n) :
    (-1 : ℚ) ^ j / ((j + 1 : ℕ) : ℚ) * (Nat.choose ((b + 1) * (j + 1)) (j + 1) : ℚ) *
      (Nat.choose (n + b * (j + 1)) (n - j) : ℚ) =
    ((b + 1 : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) * (((-1 : ℚ) ^ j * (Nat.choose (n + 1) (j + 1) : ℚ)) *
      (Nat.choose (n + b * (j + 1)) n : ℚ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hm : ((Nat.choose ((b + 1) * (j + 1)) (j + 1) * Nat.choose (j + r + b * (j + 1)) r *
      (j + r + 1) : ℕ) : ℚ) = (((b + 1) * (j + 1) * Nat.choose (j + r + 1) (j + 1) *
        Nat.choose (j + r + b * (j + 1)) (j + r) : ℕ) : ℚ) := by
    exact_mod_cast multi b j r
  have e1 : j + r - j = r := by omega
  rw [e1]
  have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn1 : ((j + r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast at hm ⊢
  linear_combination hm

theorem main (b n : ℕ) :
    ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ (i + 1 + 1) / ((i + 1 : ℕ) : ℚ)) *
      (Nat.choose ((b + 1) * (i + 1)) (i + 1) : ℚ) *
      (Nat.choose (n + b * (i + 1)) (n - (i + 1)) : ℚ) = ((b + 1 : ℕ) : ℚ) * OeisA001008.H n := by
  induction n with
  | zero => simp [OeisA001008.H]
  | succ n ih =>
    have hH : OeisA001008.H (n + 1) = OeisA001008.H n + 1 / ((n + 1 : ℕ) : ℚ) := by
      unfold OeisA001008.H
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hH, mul_add, ← ih, Finset.sum_range_succ]
    have hsplit : ∀ i ∈ Finset.range n,
        ((-1 : ℚ) ^ (i + 1 + 1) / ((i + 1 : ℕ) : ℚ)) *
          (Nat.choose ((b + 1) * (i + 1)) (i + 1) : ℚ) *
          (Nat.choose (n + 1 + b * (i + 1)) (n + 1 - (i + 1)) : ℚ) =
        ((-1 : ℚ) ^ (i + 1 + 1) / ((i + 1 : ℕ) : ℚ)) *
          (Nat.choose ((b + 1) * (i + 1)) (i + 1) : ℚ) *
          (Nat.choose (n + b * (i + 1)) (n - (i + 1)) : ℚ) +
        ((-1 : ℚ) ^ i / ((i + 1 : ℕ) : ℚ)) *
          (Nat.choose ((b + 1) * (i + 1)) (i + 1) : ℚ) *
          (Nat.choose (n + b * (i + 1)) (n - i) : ℚ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e1 : n + 1 + b * (i + 1) = (n + b * (i + 1)) + 1 := by ring
      have e2 : n + 1 - (i + 1) = (n - (i + 1)) + 1 := by omega
      have e3 : n - i = (n - (i + 1)) + 1 := by omega
      rw [e1, e2, Nat.choose_succ_succ, e3]
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hlast : ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) *
        (Nat.choose ((b + 1) * (n + 1)) (n + 1) : ℚ) *
        (Nat.choose (n + 1 + b * (n + 1)) (n + 1 - (n + 1)) : ℚ) =
        ((-1 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ)) *
          (Nat.choose ((b + 1) * (n + 1)) (n + 1) : ℚ) *
          (Nat.choose (n + b * (n + 1)) (n - n) : ℚ) := by
      simp only [Nat.sub_self, Nat.choose_zero_right, pow_succ]
      ring
    rw [hlast, add_assoc, ← Finset.sum_range_succ (fun i => ((-1 : ℚ) ^ i / ((i + 1 : ℕ) : ℚ)) *
          (Nat.choose ((b + 1) * (i + 1)) (i + 1) : ℚ) *
          (Nat.choose (n + b * (i + 1)) (n - i) : ℚ))]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi => Eterm b n i (by
      rw [Finset.mem_range] at hi; omega)), ← Finset.mul_sum, key1]
    ring

end BdrHBala

theorem solution : type_of% @_root_.OeisA001008.H_bala := by
  intro m hm n
  obtain ⟨b, rfl⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
  have h := BdrHBala.main b n
  rw [BdrHBala.sum_Icc_one]
  simp only [Nat.add_sub_cancel]
  have hb : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [h]
  field_simp
