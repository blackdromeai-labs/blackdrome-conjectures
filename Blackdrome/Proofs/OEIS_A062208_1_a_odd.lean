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
public import Blackdrome.Statements.OEIS_A062208_1
import Blackdrome.Statements.OEIS_A062208_1

open Polynomial

namespace A062208Sol

lemma hasSum_choose (k : ℕ) :
    HasSum (fun m : ℕ => (m.choose k : ℝ) / 2 ^ (m + 1)) 1 := by
  have hr : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h1 : HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * (1/2 : ℝ) ^ n)
      (1 / (1 - (1/2 : ℝ)) ^ (k + 1)) := hasSum_choose_mul_geometric_of_norm_lt_one k hr
  have h2 := h1.mul_right ((1/2 : ℝ) ^ (k + 1))
  have e1 : (fun n : ℕ => ((n + k).choose k : ℝ) / 2 ^ (n + k + 1))
      = fun n : ℕ => ((n + k).choose k : ℝ) * (1/2 : ℝ) ^ n * (1/2 : ℝ) ^ (k + 1) := by
    funext n
    rw [mul_assoc, ← pow_add, show n + (k + 1) = n + k + 1 by ring, div_pow, one_pow, mul_one_div]
  have e2 : 1 / (1 - (1/2 : ℝ)) ^ (k + 1) * (1/2 : ℝ) ^ (k + 1) = 1 := by
    rw [show (1 - (1/2 : ℝ)) = 1/2 by norm_num, one_div_mul_cancel]
    positivity
  rw [e2, ← e1] at h2
  have h3 := h2
  have h4 := (hasSum_nat_add_iff (f := fun m : ℕ => (m.choose k : ℝ) / 2 ^ (m + 1)) k).1 h3
  have h5 : ∑ i ∈ Finset.range k, (i.choose k : ℝ) / 2 ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]
    simp
  rwa [h5, add_zero] at h4

lemma good (g : ℕ → ℤ) (q : ℝ[X]) (h : ∀ m : ℕ, (g m : ℝ) = q.eval (m : ℝ)) :
    ∃ z : ℤ, HasSum (fun m : ℕ => (g m : ℝ) / 2 ^ (m + 1)) (z : ℝ) := by
  set D := q.natDegree with hD
  set c : ℕ → ℤ := fun k => (fwdDiff 1)^[k] g 0 with hc
  have hzero : ∀ k, D < k → c k = 0 := by
    intro k hk
    have h1 : ((c k : ℤ) : ℝ) = (fwdDiff (1 : ℝ))^[k] q.eval 0 := by
      simp only [hc]
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [h]
    have h2 : (fwdDiff (1 : ℝ))^[k] q.eval = 0 :=
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk
    rw [h2] at h1
    simpa using h1
  have hg : ∀ m, g m = ∑ k ∈ Finset.range (D + 1), (m.choose k : ℤ) * c k := by
    intro m
    have h1 := shift_eq_sum_fwdDiff_iter (1 : ℕ) g m 0
    simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h1
    rw [h1]
    have e1 : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * c k
        = ∑ k ∈ Finset.range (m + D + 1), (m.choose k : ℤ) * c k := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k _ hk
        rw [Finset.mem_range] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have e2 : ∑ k ∈ Finset.range (D + 1), (m.choose k : ℤ) * c k
        = ∑ k ∈ Finset.range (m + D + 1), (m.choose k : ℤ) * c k := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k _ hk
        rw [Finset.mem_range] at hk
        rw [hzero k (by omega)]
        simp
    rw [e2, ← e1]
  refine ⟨∑ k ∈ Finset.range (D + 1), c k, ?_⟩
  have := hasSum_sum (s := Finset.range (D + 1))
    (f := fun k (m : ℕ) => (c k : ℝ) * ((m.choose k : ℝ) / 2 ^ (m + 1)))
    (a := fun k => (c k : ℝ) * 1) (fun k _ => (hasSum_choose k).mul_left _)
  push_cast
  simp only [mul_one] at this
  convert this using 1
  funext m
  rw [hg m]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

noncomputable def p : ℝ[X] := C (1/6 : ℝ) * (X * (X - 1) * (X - 2))

lemma p_eval (m : ℕ) : p.eval (m : ℝ) = (m.choose 3 : ℝ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [p, descPochhammer_succ_left, Nat.factorial, mul_assoc]
  ring

lemma key (N P M : ℕ) (hM : M ≠ 0)
    (hdvd : ∀ m : ℕ, (M : ℤ) ∣ ((m + P).choose 3 : ℤ) - (m.choose 3 : ℤ)) :
    ∃ k z : ℤ, OeisA062208.a N = k ∧
      (2 ^ P - 1) * k = (∑ j ∈ Finset.range P, 2 ^ (P - 1 - j) * (j.choose 3 : ℤ) ^ N) + M * z := by
  obtain ⟨k, hk⟩ := good (fun m => (m.choose 3 : ℤ) ^ N) (p ^ N) (by
    intro m; simp [p_eval])
  have hd : ∀ m : ℕ, (M : ℤ) ∣ ((m + P).choose 3 : ℤ) ^ N - (m.choose 3 : ℤ) ^ N :=
    fun m => (hdvd m).trans (sub_dvd_pow_sub_pow _ _ N)
  choose g hg using hd
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  obtain ⟨z, hz⟩ := good g (C (1 / (M : ℝ)) * ((p.comp (X + C (P : ℝ))) ^ N - p ^ N)) (by
    intro m
    have h1 := congrArg (fun t : ℤ => (t : ℝ)) (hg m)
    push_cast at h1
    have h2 : p.eval ((m : ℝ) + (P : ℝ)) = ((m + P).choose 3 : ℝ) := by
      rw [← p_eval]; push_cast; rfl
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_comp, eval_add, eval_X, h2, p_eval]
    rw [h1]
    field_simp)
  refine ⟨k, z, ?_, ?_⟩
  · unfold OeisA062208.a
    have := hk.tsum_eq
    push_cast at this
    exact this
  have hshift := (hasSum_nat_add_iff'
    (f := fun m : ℕ => (((m.choose 3 : ℤ) ^ N : ℤ) : ℝ) / 2 ^ (m + 1)) P).2 hk
  have h2 := hshift.mul_left ((2 : ℝ) ^ P)
  have h3 := hk.add (hz.mul_left (M : ℝ))
  have h4 : (fun n : ℕ => (2 : ℝ) ^ P *
        (((((n + P).choose 3 : ℤ) ^ N : ℤ) : ℝ) / 2 ^ (n + P + 1)))
      = fun m : ℕ => (((m.choose 3 : ℤ) ^ N : ℤ) : ℝ) / 2 ^ (m + 1)
          + (M : ℝ) * ((g m : ℝ) / 2 ^ (m + 1)) := by
    funext m
    have h1 := congrArg (fun t : ℤ => (t : ℝ)) (hg m)
    push_cast at h1 ⊢
    rw [show m + P + 1 = (m + 1) + P by ring, pow_add]
    field_simp
    linear_combination h1
  rw [h4] at h2
  have h5 := h2.unique h3
  have h6 : (2 : ℝ) ^ P * ∑ j ∈ Finset.range P, (((j.choose 3 : ℤ) ^ N : ℤ) : ℝ) / 2 ^ (j + 1)
      = ∑ j ∈ Finset.range P, (2 : ℝ) ^ (P - 1 - j) * (j.choose 3 : ℝ) ^ N := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    have : (2 : ℝ) ^ P = 2 ^ (P - 1 - j) * 2 ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    push_cast
    field_simp
  rw [mul_sub, h6] at h5
  have h7 : ((2 : ℝ) ^ P - 1) * (k : ℝ)
      = (∑ j ∈ Finset.range P, (2 : ℝ) ^ (P - 1 - j) * (j.choose 3 : ℝ) ^ N) + (M : ℝ) * z := by
    linear_combination h5
  exact_mod_cast h7

lemma dvd45 (m : ℕ) : ((15 : ℕ) : ℤ) ∣ ((m + 45).choose 3 : ℤ) - (m.choose 3 : ℤ) := by
  have h : (m + 45).choose 3 = m.choose 3 + 15 * (3 * m.choose 2 + 66 * m + 946) := by
    rw [Nat.add_choose_eq]
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    rw [show Nat.choose 45 2 = 990 by decide +kernel, show Nat.choose 45 3 = 14190 by decide +kernel]
    ring
  rw [h]; push_cast; omega

lemma dvd8 (m : ℕ) : ((4 : ℕ) : ℤ) ∣ ((m + 8).choose 3 : ℤ) - (m.choose 3 : ℤ) := by
  have h : (m + 8).choose 3 = m.choose 3 + 4 * (2 * m.choose 2 + 7 * m + 14) := by
    rw [Nat.add_choose_eq]
    simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    rw [show Nat.choose 8 2 = 28 by decide +kernel, show Nat.choose 8 3 = 56 by decide +kernel]
    ring
  rw [h]; push_cast; omega

def S (P M n : ℕ) : ZMod M :=
  ∑ j ∈ Finset.range P, 2 ^ (P - 1 - j) * (j.choose 3 : ZMod M) ^ (2 * n + 1)

lemma S15 (n : ℕ) : S 45 15 n = 1 := by
  have per : ∀ n, S 45 15 (n + 2) = S 45 15 n := by
    intro n
    have hx : ∀ x : ZMod 15, x ^ 5 = x := by decide +kernel
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, pow_add, hx, ← pow_succ]
  have h0 : S 45 15 0 = 1 := by unfold S; decide +kernel
  have h1 : S 45 15 1 = 1 := by unfold S; decide +kernel
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih _ => rw [per]; exact ih

lemma S4 (n : ℕ) : S 8 4 n = 3 := by
  have per : ∀ n, S 8 4 (n + 2) = S 8 4 (n + 1) := by
    intro n
    have hx : ∀ x : ZMod 4, x ^ 5 = x ^ 3 := by decide +kernel
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
      pow_add, hx, ← pow_add]
  have h0 : S 8 4 0 = 3 := by unfold S; decide +kernel
  have h1 : S 8 4 1 = 3 := by unfold S; decide +kernel
  have h2 : ∀ n, S 8 4 (n + 1) = 3 := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [per]; exact ih
  cases n with
  | zero => exact h0
  | succ n => exact h2 n

end A062208Sol

open A062208Sol in
public theorem solution : type_of% @_root_.OeisA062208.a_odd := by
  intro n
  obtain ⟨k, z, hk, h15⟩ := key (2 * n + 1) 45 15 (by norm_num) dvd45
  obtain ⟨k', z', hk', h4⟩ := key (2 * n + 1) 8 4 (by norm_num) dvd8
  have hkk : k' = k := by
    have : (k' : ℝ) = k := by rw [← hk, ← hk']
    exact_mod_cast this
  subst hkk
  refine ⟨k', hk, ?_⟩
  have e15 : ((k' : ℤ) : ZMod 15) = ((1 : ℤ) : ZMod 15) := by
    have h := congrArg (fun t : ℤ => (t : ZMod 15)) h15
    have c1 : (((2 ^ 45 - 1 : ℤ)) : ZMod 15) = 1 := by decide +kernel
    have c2 : (((15 : ℕ) : ℤ) : ZMod 15) = 0 := by decide +kernel
    have c3 : ((∑ j ∈ Finset.range 45, 2 ^ (45 - 1 - j) * (j.choose 3 : ℤ) ^ (2 * n + 1) : ℤ) : ZMod 15)
        = S 45 15 n := by
      unfold S; rw [Int.cast_sum]; simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    simp only [Int.cast_mul (α := ZMod 15) (2 ^ 45 - 1), Int.cast_mul (α := ZMod 15) ((15 : ℕ) : ℤ) z, Int.cast_add] at h
    rw [c1, c2, c3, one_mul, zero_mul, add_zero, S15] at h
    rw [h, Int.cast_one]
  have e4 : ((k' : ℤ) : ZMod 4) = ((1 : ℤ) : ZMod 4) := by
    have h := congrArg (fun t : ℤ => (t : ZMod 4)) h4
    have c1 : (((2 ^ 8 - 1 : ℤ)) : ZMod 4) = 3 := by decide +kernel
    have c2 : (((4 : ℕ) : ℤ) : ZMod 4) = 0 := by decide +kernel
    have c3 : ((∑ j ∈ Finset.range 8, 2 ^ (8 - 1 - j) * (j.choose 3 : ℤ) ^ (2 * n + 1) : ℤ) : ZMod 4)
        = S 8 4 n := by
      unfold S; rw [Int.cast_sum]; simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    simp only [Int.cast_mul (α := ZMod 4) (2 ^ 8 - 1), Int.cast_mul (α := ZMod 4) ((4 : ℕ) : ℤ) z', Int.cast_add] at h
    rw [c1, c2, c3, zero_mul, add_zero, S4] at h
    have c4 : ∀ x : ZMod 4, 3 * x = 3 → x = 1 := by decide +kernel
    rw [Int.cast_one]
    exact c4 _ h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e15 e4
  push_cast at e15 e4
  omega
