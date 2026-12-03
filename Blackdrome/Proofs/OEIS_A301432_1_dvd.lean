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
import Blackdrome.Statements.OEIS_A301432_1

open Polynomial Finset OeisA301432

namespace Sol

noncomputable def fwd (P : ℚ[X]) : ℚ[X] := P.comp (X + 1) - P

lemma eval_fwd_iter (P : ℚ[X]) (j : ℕ) :
    (fun x => (fwd^[j] P).eval x) = (fwdDiff (1:ℚ))^[j] (fun x => P.eval x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    simp [fwd, fwdDiff, eval_comp]

lemma fwd_iter_zero (P : ℚ[X]) (N : ℕ) (h : P.natDegree < N) : fwd^[N] P = 0 := by
  apply Polynomial.funext
  intro x
  have := congrFun (eval_fwd_iter P N) x
  rw [this, eval_zero]
  have e : (fun x => P.eval x) = ∑ d ∈ range N, P.coeff d • (fun x : ℚ => x ^ d) := by
    funext y
    rw [Finset.sum_apply, eval_eq_sum_range' h]
    simp
  rw [e, fwdDiff_iter_finset_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro d hd
  rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.1 hd)]
  simp

noncomputable def L (r : ℚ) (N : ℕ) (P : ℚ[X]) : ℚ :=
  ∑ j ∈ range N, (fwd^[j] P).eval 0 * (r ^ j / (1 - r) ^ (j + 1))

lemma fwd_iter_shift (P : ℚ[X]) (j : ℕ) :
    (fwd^[j] (P.comp (X+1))).eval 0 = (fwd^[j] P).eval 0 + (fwd^[j+1] P).eval 0 := by
  have h : P.comp (X+1) = P + fwd P := by simp [fwd]
  have hadd : ∀ A B : ℚ[X], fwd^[j] (A + B) = fwd^[j] A + fwd^[j] B := by
    intro A B
    induction j generalizing A B with
    | zero => rfl
    | succ j ih =>
      have : fwd (A + B) = fwd A + fwd B := by simp [fwd, add_comp]; ring
      simp only [Function.iterate_succ_apply, this, ih]
  rw [h, hadd, eval_add, Function.iterate_succ_apply]

lemma L_rec (r : ℚ) (hr : 1 - r ≠ 0) (N : ℕ) (P : ℚ[X]) (h : P.natDegree < N) :
    L r N P = P.eval 0 + r * L r N (P.comp (X+1)) := by
  set d : ℕ → ℚ := fun j => (fwd^[j] P).eval 0 with hd
  set c : ℕ → ℚ := fun j => r ^ j / (1 - r) ^ j with hc
  have hc' : ∀ j, r ^ j / (1 - r) ^ (j + 1) = c j / (1-r) := by
    intro j; simp only [hc]; rw [pow_succ, div_div]
  have key : ∑ j ∈ range N, d (j+1) * c (j+1) = (∑ j ∈ range N, d j * c j) - d 0 := by
    have h1 := Finset.sum_range_succ' (fun j => d j * c j) N
    have h2 := Finset.sum_range_succ (fun j => d j * c j) N
    have h3 : d N = 0 := by simp [hd, fwd_iter_zero P N h]
    have h4 : c 0 = 1 := by simp [hc]
    rw [h2, h3, h4] at h1
    linarith
  have e1 : L r N P = (∑ j ∈ range N, d j * c j) / (1-r) := by
    unfold L; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc']; simp only [hd]; ring
  have e2 : r * L r N (P.comp (X+1)) =
      (r/(1-r)) * (∑ j ∈ range N, d j * c j) + ∑ j ∈ range N, d (j+1) * c (j+1) := by
    unfold L
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fwd_iter_shift, hc']
    have : c (j+1) = c j * (r / (1-r)) := by
      simp only [hc]; rw [pow_succ, pow_succ]; field_simp
    rw [this]; simp only [hd]; ring
  have e0 : P.eval 0 = d 0 := rfl
  rw [e1, e2, key, e0]
  field_simp
  ring

lemma L_sum (r : ℚ) (N : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℚ) (P : ι → ℚ[X]) :
    L r N (∑ i ∈ s, C (c i) * P i) = ∑ i ∈ s, c i * L r N (P i) := by
  have hit : ∀ j, (fwd^[j] (∑ i ∈ s, C (c i) * P i)).eval 0
      = ∑ i ∈ s, c i * (fwd^[j] (P i)).eval 0 := by
    intro j
    have := congrFun (eval_fwd_iter (∑ i ∈ s, C (c i) * P i) j) 0
    rw [this]
    have e : (fun x => (∑ i ∈ s, C (c i) * P i).eval x)
        = ∑ i ∈ s, c i • (fun x => (P i).eval x) := by
      funext y; simp [eval_finsetSum]
    rw [e, fwdDiff_iter_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fwdDiff_iter_const_smul, ← eval_fwd_iter]
    simp
  unfold L
  simp only [hit, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def step (r : ℚ) (l : List ℚ) (m : ℕ) : List ℚ :=
  l ++ [((if m = 0 then 1 else 0) + r * ∑ j ∈ Finset.range m, (m.choose j : ℚ) * l.getD j 0) / (1 - r)]

lemma moments_aux (r : ℚ) (hr : 1 - r ≠ 0) (N k : ℕ) (hk : k ≤ N) :
    (List.range k).foldl (step r) [] = (List.range k).map (fun m => L r N (X ^ m)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, step]
    congr 2
    have hrec := L_rec r hr N (X ^ k) (by rw [natDegree_X_pow]; omega)
    have hcomp : (X ^ k : ℚ[X]).comp (X+1)
        = ∑ j ∈ range (k+1), C (k.choose j : ℚ) * X ^ j := by
      rw [X_pow_comp, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [hcomp, L_sum, Finset.sum_range_succ, Nat.choose_self] at hrec
    have h0 : (X ^ k : ℚ[X]).eval 0 = if k = 0 then 1 else 0 := by
      simp [zero_pow_eq]
    have hs : ∑ j ∈ Finset.range k, (k.choose j : ℚ) *
          ((List.range k).map (fun m => L r N (X ^ m))).getD j 0
        = ∑ j ∈ Finset.range k, (k.choose j : ℚ) * L r N (X ^ j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      simp [List.getD_eq_getElem?_getD, hj']
    rw [hs, div_eq_iff hr]
    rw [h0] at hrec
    push_cast at hrec
    linear_combination -hrec

lemma moments_getD (r : ℚ) (hr : 1 - r ≠ 0) (N M d : ℕ) (hM : M + 1 ≤ N) (hd : d < M + 1) :
    (moments r M).getD d 0 = L r N (X ^ d) := by
  have : moments r M = (List.range (M+1)).foldl (step r) [] := rfl
  rw [this, moments_aux r hr N (M+1) hM]
  simp [List.getD_eq_getElem?_getD, hd]

noncomputable def toP (c : List ℚ) : ℚ[X] := ∑ d ∈ range c.length, C (c.getD d 0) * X ^ d

noncomputable def Q (n : ℕ) : ℚ[X] := ∏ i ∈ range n, (X ^ 2 + C (0 - (i:ℚ)))

lemma length_mulStep (c : List ℚ) (s : ℚ) : (mulStep c s).length = c.length + 2 := by
  simp [mulStep]

lemma toP_mulStep (c : List ℚ) (s : ℚ) : toP (mulStep c s) = toP c * (X^2 + C s) := by
  have hg : ∀ d, d < c.length + 2 → (mulStep c s).getD d 0
      = (if 2 ≤ d then c.getD (d - 2) 0 else 0) + s * c.getD d 0 := by
    intro d hd
    simp [mulStep, List.getD_eq_getElem?_getD, hd]
  unfold toP
  rw [length_mulStep]
  rw [Finset.sum_congr rfl (g := fun d =>
    C (if 2 ≤ d then c.getD (d - 2) 0 else 0) * X ^ d + C s * (C (c.getD d 0) * X ^ d))
    (fun d hd => by
      rw [hg d (Finset.mem_range.1 hd), C_add, C_mul]; ring)]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_mul]
    simp only [show ∀ k, 2 ≤ k + 1 + 1 from fun k => by omega, if_true,
      show ¬ (2 ≤ 0 + 1) by omega, show ¬ (2 ≤ 0) by omega, if_false, C_0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [show d + 1 + 1 - 2 = d by omega]
    ring
  · rw [← Finset.mul_sum, mul_comm, Finset.sum_range_succ, Finset.sum_range_succ]
    simp

lemma poly_succ (n : ℕ) : poly (n+1) 0 = mulStep (poly n 0) (0 - (n:ℚ)) := by
  simp [poly, List.range_succ, List.foldl_append]

lemma toP_poly (n : ℕ) : toP (poly n 0) = Q n ∧ (poly n 0).length = 2 * n + 1 := by
  induction n with
  | zero => simp [poly, toP, Q]
  | succ n ih =>
    rw [poly_succ, toP_mulStep, length_mulStep, ih.1, ih.2]
    refine ⟨?_, by omega⟩
    unfold Q
    rw [Finset.prod_range_succ]

lemma natDegree_Q (n : ℕ) : (Q n).natDegree < 2 * n + 2 := by
  have : (Q n).natDegree ≤ ∑ i ∈ range n, 2 := by
    refine (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [natDegree_X_pow_add_C]
  simp at this
  omega

lemma a_eq (n : ℕ) : a n = L (3/4) (2*n+2) (Q n) / (n.factorial : ℚ) / 4 := by
  have hr : (1:ℚ) - 3/4 ≠ 0 := by norm_num
  unfold a S
  simp only
  congr 2
  rw [← (toP_poly n).1]
  unfold toP
  rw [L_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hlen := (toP_poly n).2
  have := Finset.mem_range.1 hd
  rw [moments_getD (3/4) hr (2*n+2) _ d (by omega) (by omega)]

lemma eval_Q (n i : ℕ) : (Q n).eval (i:ℚ) = (n.factorial : ℚ) * ((i^2).choose n : ℚ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, mul_div_cancel₀ _ (by positivity),
    descPochhammer_eval_eq_prod_range]
  unfold Q
  rw [eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp
  ring

def D (n j : ℕ) : ℤ :=
  ∑ k ∈ range (j+1), ((-1 : ℤ) ^ (j - k) * (j.choose k : ℤ)) * ((k^2).choose n : ℤ)

lemma eval_D (n j : ℕ) : (fwd^[j] (Q n)).eval 0 = (n.factorial : ℚ) * (D n j : ℚ) := by
  have := congrFun (eval_fwd_iter (Q n) j) 0
  rw [this, fwdDiff_iter_eq_sum_shift]
  unfold D
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (0:ℚ) + k • (1:ℚ) = (k:ℚ) := by simp
  rw [e, eval_Q]
  simp [zsmul_eq_mul]
  ring

lemma half_zero (n : ℕ) (hn : 1 ≤ n) : L (-1) (2*n+2) (Q n) = 0 := by
  set N := 2*n+2 with hN
  set P := Q n with hP
  set q : ℚ[X] := ∑ j ∈ range N, C ((-1:ℚ)^j / (1 - (-1))^(j+1)) * fwd^[j] P with hq
  have hcomm : ∀ (y : ℚ) (j : ℕ),
      (fwd^[j] (P.comp (X + C y))).eval 0 = (fwd^[j] P).eval y := by
    intro y j
    have : fwd^[j] (P.comp (X + C y)) = (fwd^[j] P).comp (X + C y) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp only [fwd, sub_comp, comp_assoc]
        congr 2
        simp [add_comp]
        ring
    rw [this, eval_comp]
    simp
  have hqe : ∀ y, q.eval y = L (-1) N (P.comp (X + C y)) := by
    intro y
    rw [hq, eval_finsetSum]
    unfold L
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcomm, eval_mul, eval_C, mul_comm]
  have hsum : ∀ y, q.eval y + q.eval (y+1) = P.eval y := by
    intro y
    have hdeg : (P.comp (X + C y)).natDegree < N := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact natDegree_Q n
    have h := L_rec (-1) (by norm_num) N _ hdeg
    have e : (P.comp (X + C y)).comp (X+1) = P.comp (X + C (y+1)) := by
      rw [comp_assoc]; congr 1; simp [add_comp]; ring
    rw [e, ← hqe, ← hqe] at h
    have e0 : (P.comp (X + C y)).eval 0 = P.eval y := by simp [eval_comp]
    rw [e0] at h
    linarith
  have heven : ∀ y, P.eval (-y) = P.eval y := by
    intro y; simp [hP, Q, eval_prod]
  set H : ℚ[X] := q.comp (1 - X) - q with hH
  have hHe : ∀ y, H.eval y = q.eval (1-y) - q.eval y := by
    intro y; simp [hH, eval_comp]
  have hanti : H.comp (X + C 1) = -H := by
    apply Polynomial.funext
    intro y
    rw [eval_comp, eval_neg]
    simp only [eval_add, eval_X, eval_C]
    rw [hHe, hHe]
    have h1 := hsum y
    have h2 := hsum (-y)
    rw [heven] at h2
    rw [show 1 - (y+1) = -y by ring, show 1 - y = -y + 1 by ring]
    linarith
  have hH0 : H = 0 := by
    have h := congrArg leadingCoeff hanti
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; norm_num), leadingCoeff_X_add_C,
      one_pow, mul_one, leadingCoeff_neg] at h
    exact leadingCoeff_eq_zero.1 (by linarith)
  have h01 := hHe 0
  rw [hH0, eval_zero, sub_zero] at h01
  have h2 := hsum 0
  rw [zero_add] at h2
  have hP0 : P.eval 0 = 0 := by
    rw [hP]; unfold Q; rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hn) (by simp)
  have hq0 : q.eval 0 = 0 := by linarith
  rw [hqe] at hq0
  simpa using hq0

end Sol

open Sol

theorem solution : type_of% @_root_.OeisA301432.dvd := by
  intro n hn
  set N := 2*n+2 with hN
  have hfac : (n.factorial : ℚ) ≠ 0 := by positivity
  set M : ℤ := ∑ j ∈ range N, D n j * 3^j with hM
  have haM : a n = (M:ℚ) := by
    rw [a_eq]
    unfold L
    rw [hM]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_D]
    have : ((3:ℚ)/4)^j / (1 - 3/4)^(j+1) = 3^j * 4 := by
      rw [show (1:ℚ) - 3/4 = 1/4 by norm_num, div_pow, div_pow, one_pow, pow_succ (4:ℚ)]
      field_simp
    rw [this]
    field_simp
  have h3 : (3:ℤ) ∣ M := by
    refine Finset.dvd_sum fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have : D n 0 = 0 := by
        simp [D, Nat.choose_eq_zero_of_lt (show 0 < n by omega)]
      simp [this]
    · exact Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have h7 : (7:ℤ) ∣ M := by
    have hZ : ∑ j ∈ range N, D n j * ((-1)^j * 2^(N-j)) = 0 := by
      have h := half_zero n hn
      unfold L at h
      have : ((∑ j ∈ range N, D n j * ((-1)^j * 2^(N-j)) : ℤ) : ℚ) = 0 := by
        have e : ((∑ j ∈ range N, D n j * ((-1)^j * 2^(N-j)) : ℤ) : ℚ)
            = (2^(N+1) / (n.factorial:ℚ)) *
              ∑ j ∈ range N, (fwd^[j] (Q n)).eval 0 * ((-1:ℚ)^j / (1 - (-1))^(j+1)) := by
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          rw [eval_D, show (1:ℚ) - (-1) = 2 by norm_num]
          have : (2:ℚ)^(N+1) = 2^(N-j) * 2^(j+1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          field_simp
        rw [← hN] at h
        rw [e, h, mul_zero]
      exact_mod_cast this
    have hz := congrArg (fun z : ℤ => (z : ZMod 7)) hZ
    have key : ((∑ j ∈ range N, D n j * ((-1)^j * 2^(N-j)) : ℤ) : ZMod 7)
        = 2^N * (M : ZMod 7) := by
      rw [hM]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have e1 : (-1 : ZMod 7) = 2 * 3 := by decide
      have e2 : (2:ZMod 7)^N = 2^(N-j) * 2^j := by
        rw [← pow_add]; congr 1; omega
      rw [e1, mul_pow, e2]
      ring
    simp only [key, Int.cast_zero] at hz
    have h20 : (2:ZMod 7) ≠ 0 := by decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have h2 : (2:ZMod 7)^N ≠ 0 := pow_ne_zero N h20
    have := (mul_eq_zero.1 hz).resolve_left h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd M 7).1 this
  have h21 : (21:ℤ) ∣ M := by omega
  obtain ⟨k, hk⟩ := h21
  exact ⟨k, by rw [haM, hk]; push_cast; ring⟩
