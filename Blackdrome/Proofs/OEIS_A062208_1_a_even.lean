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
module

import Blackdrome.Statements.OEIS_A062208_1
public import Blackdrome.Statements.OEIS_A062208_1

open OeisA062208 Finset
open scoped fwdDiff

namespace BdrAeven

lemma hasSum_choose (k : ℕ) : HasSum (fun m : ℕ => (m.choose k : ℝ) / 2 ^ (m + 1)) 1 := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h1 := (summable_choose_mul_geometric_of_norm_lt_one k h).hasSum
  rw [tsum_choose_mul_geometric_of_norm_lt_one k h] at h1
  have h2 := h1.mul_right ((1/2 : ℝ) ^ (k + 1))
  have e : 1 / (1 - (1/2 : ℝ)) ^ (k + 1) * (1/2) ^ (k + 1) = 1 := by
    rw [one_div, ← inv_pow, ← mul_pow]; norm_num
  rw [e] at h2
  have h3 : HasSum (fun n : ℕ => ((n + k).choose k : ℝ) / 2 ^ (n + k + 1)) 1 := by
    refine h2.congr_fun fun n => ?_
    rw [mul_assoc, ← pow_add, div_pow, one_pow, mul_one_div]
    congr 2
  have h4 := (hasSum_nat_add_iff (f := fun m : ℕ => (m.choose k : ℝ) / 2 ^ (m + 1)) k).1 h3
  have z : ∑ i ∈ range k, (i.choose k : ℝ) / 2 ^ (i + 1) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  rwa [z, add_zero] at h4

def A (N : ℕ) (g : ℕ → ℤ) : ℤ := ∑ k ∈ range N, (fwdDiff 1)^[k] g 0

lemma vanish {N k : ℕ} {g : ℕ → ℤ} (h : (fwdDiff 1)^[N] g = 0) (hk : N ≤ k) :
    (fwdDiff 1)^[k] g = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, h]
  clear h hk
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have : fwdDiff 1 (0 : ℕ → ℤ) = 0 := by
      funext x; simp [fwdDiff]
    rw [this, ih]

lemma hasSum_A {N : ℕ} {g : ℕ → ℤ} (h : (fwdDiff 1)^[N] g = 0) :
    HasSum (fun m : ℕ => (g m : ℝ) / 2 ^ (m + 1)) (A N g : ℝ) := by
  have key : ∀ m, g m = ∑ k ∈ range N, (m.choose k : ℤ) * (fwdDiff 1)^[k] g 0 := by
    intro m
    have e := shift_eq_sum_fwdDiff_iter 1 g m 0
    simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at e
    rw [e]
    have s1 : ∑ k ∈ range (m + 1), (m.choose k : ℤ) * (fwdDiff 1)^[k] g 0
        = ∑ k ∈ range (m + 1 + N), (m.choose k : ℤ) * (fwdDiff 1)^[k] g 0 := by
      refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
      rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega)]; simp
    have s2 : ∑ k ∈ range N, (m.choose k : ℤ) * (fwdDiff 1)^[k] g 0
        = ∑ k ∈ range (m + 1 + N), (m.choose k : ℤ) * (fwdDiff 1)^[k] g 0 := by
      refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
      rw [vanish h (by simpa using hk)]; simp
    rw [s2, ← s1]
  have H := hasSum_sum (s := range N) fun k (_ : k ∈ range N) =>
    (hasSum_choose k).mul_right (((fwdDiff 1)^[k] g 0 : ℤ) : ℝ)
  have e : (A N g : ℝ) = ∑ k ∈ range N, 1 * (((fwdDiff 1)^[k] g 0 : ℤ) : ℝ) := by
    simp [A]
  rw [e]
  refine H.congr_fun fun m => ?_
  conv_lhs => rw [key m]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun k _ => by ring

lemma main {N T d : ℕ} (hd : d ≠ 0) {g : ℕ → ℤ} (h : (fwdDiff 1)^[N] g = 0)
    (hp : ∀ m, (g (m + T) : ZMod d) = g m) :
    (2 ^ T - 1 : ZMod d) * (A N g : ZMod d)
      = ∑ j ∈ range T, (g j : ZMod d) * 2 ^ (T - 1 - j) := by
  have hdiv : ∀ m, (d : ℤ) ∣ g (m + T) - g m := fun m =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hp m).symm
  choose q hq using hdiv
  set g' : ℕ → ℤ := fun m => g (m + T) with hg'
  have h' : (fwdDiff 1)^[N] g' = 0 := by
    funext x
    rw [hg', fwdDiff_iter_comp_add, h]; rfl
  have e : g' = g + (d : ℤ) • q := by
    funext m
    have := hq m
    simp only [hg', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  have hqN : (fwdDiff 1)^[N] q = 0 := by
    have := h'
    rw [e, fwdDiff_iter_add, h, zero_add, fwdDiff_iter_const_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)
  have S := hasSum_A h
  have S' := hasSum_A h'
  have Q := hasSum_A hqN
  have r1 : (A N g' : ℝ) = A N g + d * A N q := by
    refine S'.unique ?_
    refine (S.add (Q.mul_left (d : ℝ))).congr_fun fun m => ?_
    rw [e]; simp; ring
  have r2 : (2 ^ T : ℝ) * A N g
      = (∑ j ∈ range T, (g j : ℝ) * 2 ^ (T - 1 - j)) + A N g' := by
    have t := (hasSum_nat_add_iff' (f := fun m : ℕ => (g m : ℝ) / 2 ^ (m + 1)) T).2 S
    have t' := t.mul_left (2 ^ T : ℝ)
    have u : (2 ^ T : ℝ) * (A N g - ∑ i ∈ range T, (g i : ℝ) / 2 ^ (i + 1)) = A N g' := by
      refine t'.unique (S'.congr_fun fun m => ?_)
      simp only [hg']
      rw [show m + T + 1 = (m + 1) + T by omega, pow_add]
      field_simp
    have v : (2 ^ T : ℝ) * ∑ i ∈ range T, (g i : ℝ) / 2 ^ (i + 1)
        = ∑ j ∈ range T, (g j : ℝ) * 2 ^ (T - 1 - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have : T = (T - 1 - j) + (j + 1) := by have := mem_range.1 hj; omega
      conv_lhs => rw [this]
      rw [pow_add]
      have e2 : T - 1 - j + (j + 1) - 1 - j = T - 1 - j := by omega
      field_simp
    rw [mul_sub, v] at u
    linarith
  have r3 : (2 ^ T : ℤ) * A N g
      = (∑ j ∈ range T, g j * 2 ^ (T - 1 - j)) + (A N g + d * A N q) := by
    rw [r1] at r2
    exact_mod_cast r2
  have r4 := congrArg (fun z : ℤ => (z : ZMod d)) r3
  push_cast at r4
  rw [ZMod.natCast_self, zero_mul, add_zero] at r4
  linear_combination r4

def G (p : ℕ) : ℕ → ℤ := fun m => (m.choose 3 : ℤ) ^ p

lemma G_deg (p : ℕ) : ∃ N, (fwdDiff 1)^[N] (G p) = 0 := by
  set P : Polynomial ℝ := (Polynomial.C (6⁻¹ : ℝ) * descPochhammer ℝ 3) ^ p with hP
  refine ⟨P.natDegree + 1, ?_⟩
  funext y
  have ev : ∀ m : ℕ, ((G p m : ℤ) : ℝ) = P.eval (m : ℝ) := by
    intro m
    have : (m.choose 3 : ℝ) = 6⁻¹ * (descPochhammer ℝ 3).eval (m : ℝ) := by
      rw [Nat.cast_choose_eq_descPochhammer_div]
      norm_num [Nat.factorial]
      ring
    simp [G, hP, this]
  have z := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P)
    (n := P.natDegree + 1) (Nat.lt_succ_self _)) (y : ℝ)
  have c : (((fwdDiff 1)^[P.natDegree + 1] (G p) y : ℤ) : ℝ)
      = (fwdDiff 1)^[P.natDegree + 1] P.eval (y : ℝ) := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    rw [Int.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, ev]
    simp
  rw [z] at c
  simpa using c

lemma per {T d : ℕ} (h1 : (d : ℕ) ∣ T.choose 1) (h2 : d ∣ T.choose 2) (h3 : d ∣ T.choose 3)
    (m : ℕ) : ((m + T).choose 3 : ZMod d) = (m.choose 3 : ZMod d) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff _ _).2 h1, (ZMod.natCast_eq_zero_iff _ _).2 h2,
    (ZMod.natCast_eq_zero_iff _ _).2 h3]
  simp

lemma red {N T d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (h : (fwdDiff 1)^[N] (G (2 * n)) = 0)
    (h1 : d ∣ T.choose 1) (h2 : d ∣ T.choose 2) (h3 : d ∣ T.choose 3)
    (hi : ∀ j ∈ range T, IsIdempotentElem ((j.choose 3 : ZMod d) ^ 2)) :
    (2 ^ T - 1 : ZMod d) * (A N (G (2 * n)) : ZMod d)
      = ∑ j ∈ range T, (j.choose 3 : ZMod d) ^ 2 * 2 ^ (T - 1 - j) := by
  rw [main hd h (T := T)]
  · refine sum_congr rfl fun j hj => ?_
    congr 1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [G]
    push_cast
    rw [pow_mul]
    exact (hi j hj).pow_succ_eq k
  · intro m
    simp only [G]
    push_cast
    rw [per h1 h2 h3]

end BdrAeven

open BdrAeven in
public theorem solution : type_of% @_root_.OeisA062208.a_even := by
  intro n hn
  obtain ⟨N, hN⟩ := G_deg (2 * n)
  refine ⟨A N (G (2 * n)), ?_, ?_⟩
  · unfold OeisA062208.a
    refine ((hasSum_A hN).congr_fun fun m => ?_).tsum_eq
    simp [G]
  have hn0 : n ≠ 0 := by omega
  have m4 := red (T := 8) (d := 4) (by norm_num) hn0 hN (by decide) (by decide) (by decide)
    (by unfold IsIdempotentElem; decide)
  have m3 := red (T := 9) (d := 3) (by norm_num) hn0 hN (by decide) (by decide) (by decide)
    (by unfold IsIdempotentElem; decide)
  have m5 := red (T := 5) (d := 5) (by norm_num) hn0 hN (by decide) (by decide) (by decide)
    (by unfold IsIdempotentElem; decide)
  generalize A N (G (2 * n)) = S at m3 m4 m5 ⊢
  have k4 : (S : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
    have key : ∀ x : ZMod 4, (2 ^ 8 - 1 : ZMod 4) * x
        = ∑ j ∈ range 8, (j.choose 3 : ZMod 4) ^ 2 * 2 ^ (8 - 1 - j) → x = ((3 : ℤ) : ZMod 4) := by
      decide
    exact key _ m4
  have k3 : (S : ZMod 3) = ((0 : ℤ) : ZMod 3) := by
    have key : ∀ x : ZMod 3, (2 ^ 9 - 1 : ZMod 3) * x
        = ∑ j ∈ range 9, (j.choose 3 : ZMod 3) ^ 2 * 2 ^ (9 - 1 - j) → x = ((0 : ℤ) : ZMod 3) := by
      decide
    exact key _ m3
  have k5 : (S : ZMod 5) = ((3 : ℤ) : ZMod 5) := by
    have key : ∀ x : ZMod 5, (2 ^ 5 - 1 : ZMod 5) * x
        = ∑ j ∈ range 5, (j.choose 3 : ZMod 5) ^ 2 * 2 ^ (5 - 1 - j) → x = ((3 : ℤ) : ZMod 5) := by
      decide
    exact key _ m5
  rw [ZMod.intCast_eq_intCast_iff'] at k3 k4 k5
  omega
