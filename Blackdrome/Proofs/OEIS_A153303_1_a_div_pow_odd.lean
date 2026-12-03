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

public
import Blackdrome.Statements.OEIS_A153303_1

open PowerSeries OeisA153303

namespace Sol

noncomputable def integ (B : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 0 else coeff (k - 1) B / (k : ℚ)

noncomputable def T (B : ℚ⟦X⟧) : ℚ⟦X⟧ := 1 + integ ((integ (B ^ 3)) ^ 3)

def Agree (m : ℕ) (B C : ℚ⟦X⟧) : Prop := ∀ k < m, coeff k B = coeff k C

lemma agree_mul {m B C B' C'} (h : Agree m B C) (h' : Agree m B' C') :
    Agree m (B * B') (C * C') := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

lemma agree_pow3 {m B C} (h : Agree m B C) : Agree m (B ^ 3) (C ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]
  exact agree_mul (agree_mul h h) h

lemma agree_integ {m B C} (h : Agree m B C) : Agree (m+1) (integ B) (integ C) := by
  intro k hk
  simp only [integ, coeff_mk]
  split_ifs with h0
  · rfl
  · rw [h (k-1) (by omega)]

lemma agree_mono {m n B C} (h : Agree m B C) (hn : n ≤ m) : Agree n B C :=
  fun k hk => h k (by omega)

lemma agree_T {m B C} (h : Agree m B C) : Agree (m+1) (T B) (T C) := by
  intro k hk
  have : Agree (m+1) (integ ((integ (B ^ 3)) ^ 3)) (integ ((integ (C ^ 3)) ^ 3)) :=
    agree_integ (agree_mono (agree_pow3 (agree_integ (agree_pow3 h))) (by omega))
  simp only [T, map_add]
  rw [this k hk]

lemma agree_iter (m j : ℕ) (h : m ≤ j) : Agree m (T^[m] 0) (T^[j] 0) := by
  induction m generalizing j with
  | zero => intro k hk; omega
  | succ m ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact agree_T (ih i (by omega))

noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun k => coeff k (T^[k+1] 0)

lemma agree_A (m : ℕ) : Agree m A (T^[m] 0) := by
  intro k hk
  rw [A, coeff_mk]
  exact agree_iter (k+1) m (by omega) k (by omega)

lemma T_A : T A = A := by
  ext k
  have h := agree_T (agree_A k) k (by omega)
  rw [h, ← Function.iterate_succ_apply' T]
  exact (agree_A (k+1) k (by omega)).symm

def Rep (D : ℕ) (p : List ℚ) (P : ℚ⟦X⟧) : Prop := ∀ k ≤ D, p.getD k 0 = coeff k P

lemma getD_map_range (D k : ℕ) (f : ℕ → ℚ) (hk : k ≤ D) :
    ((List.range (D+1)).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

lemma rep_mul {D p q P Q} (h : Rep D p P) (h' : Rep D q Q) : Rep D (mulQ D p q) (P * Q) := by
  intro k hk
  rw [mulQ, getD_map_range D k _ hk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i P * coeff j Q)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h i (by omega), h' (k-i) (by omega)]

lemma rep_integ {D p P} (h : Rep D p P) : Rep D (integQ D p) (integ P) := by
  intro k hk
  rw [integQ, getD_map_range D k _ hk, integ, coeff_mk]
  split_ifs
  · rfl
  · rw [h (k-1) (by omega)]

lemma rep_step {D p P} (h : Rep D p P) : Rep D (stepQ D p) (T P) := by
  intro k hk
  have h3 : Rep D (integQ D (mulQ D (mulQ D p p) p)) (integ (P^3)) := by
    have := rep_integ (rep_mul (rep_mul h h) h)
    simpa only [pow_succ, pow_zero, one_mul] using this
  have h4 := rep_integ (rep_mul (rep_mul h3 h3) h3)
  have e : integ (P^3) * integ (P^3) * integ (P^3) = (integ (P^3))^3 := by ring
  rw [e] at h4
  have h5 := h4 k hk
  have hlen : k < (integQ D (mulQ D (mulQ D (integQ D (mulQ D (mulQ D p p) p))
      (integQ D (mulQ D (mulQ D p p) p))) (integQ D (mulQ D (mulQ D p p) p)))).length := by
    simp [integQ]; omega
  unfold stepQ T
  simp only
  rw [map_add, ← h5]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
  rw [List.getElem?_eq_getElem hlen]
  by_cases h0 : k = 0
  · subst h0; simp [add_comm]
  · have : ¬ (0 = k) := fun e => h0 e.symm
    simp [this, coeff_one, h0]

lemma rep_iter (D j : ℕ) : Rep D ((stepQ D)^[j] (List.replicate (D+1) 0)) (T^[j] 0) := by
  induction j with
  | zero =>
    intro k hk
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega), map_zero]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rep_step ih

lemma a_eq (n : ℕ) : a n = (Nat.factorial (4*n) : ℚ) * coeff (4*n) (A^4) := by
  unfold a
  simp only
  have h := rep_iter (4*n) (4*n+1)
  have h2 := rep_mul (rep_mul h h) (rep_mul h h) (4*n) le_rfl
  rw [h2]
  congr 1
  have hA : Agree (4*n+1) A (T^[4*n+1] 0) := agree_A _
  have := agree_mul (agree_mul hA hA) (agree_mul hA hA) (4*n) (by omega)
  rw [← this]
  congr 1
  ring

lemma d_integ (B : ℚ⟦X⟧) : d⁄dX ℚ (integ B) = B := by
  ext n
  rw [coeff_derivative, integ, coeff_mk, if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

noncomputable def S : ℚ⟦X⟧ := integ (A^3)

lemma cc_integ (B : ℚ⟦X⟧) : constantCoeff (integ B) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, integ, coeff_mk, if_pos rfl]

lemma dS : d⁄dX ℚ S = A^3 := d_integ _

lemma dA : d⁄dX ℚ A = S^3 := by
  conv_lhs => rw [← T_A]
  rw [T, map_add, d_integ]
  simp [S]

lemma cA : constantCoeff A = 1 := by
  rw [← T_A, T, map_add, cc_integ]; simp

lemma cS : constantCoeff S = 0 := cc_integ _

lemma first_int : A^4 - S^4 = 1 := by
  apply derivative.ext
  · simp only [map_sub, Derivation.leibniz_pow, dA, dS, Derivation.map_one_eq_zero, smul_eq_mul]
    ring
  · simp [cA, cS]

noncomputable def u : ℚ⟦X⟧ := A * S

lemma du : d⁄dX ℚ u = 2 * A^4 - 1 := by
  rw [u, Derivation.leibniz, dA, dS, smul_eq_mul, smul_eq_mul]
  linear_combination (-1 : ℚ⟦X⟧) * first_int

lemma ddu : d⁄dX ℚ (d⁄dX ℚ u) = 8 * u^3 := by
  rw [du, map_sub, Derivation.map_one_eq_zero, two_mul, map_add, Derivation.leibniz_pow, dA, u]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

def sys : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (0, 1, 0, 0, 0)
  | m+1 =>
    ((sys m).2.1,
     3 * (sys m).2.2.2.1,
     ∑ i : Fin (m+1), (m.choose i : ℤ) * (sys i).1 * (sys (m - i)).2.1,
     ∑ i : Fin (m+1), (m.choose i : ℤ) * (sys i).2.2.1 * (sys (m - i)).2.1,
     ∑ i : Fin (m+1), (m.choose i : ℤ) * (sys i).2.2.2.1 * (sys (m - i)).2.1)
termination_by n => n
decreasing_by all_goals omega

def v (n : ℕ) := (sys n).1
def p (n : ℕ) := (sys n).2.1
def q (n : ℕ) := (sys n).2.2.1
def r (n : ℕ) := (sys n).2.2.2.1
def s (n : ℕ) := (sys n).2.2.2.2

lemma v0 : v 0 = 0 := by simp [v, sys]
lemma p0 : p 0 = 1 := by simp [p, sys]
lemma q0 : q 0 = 0 := by simp [q, sys]
lemma r0 : r 0 = 0 := by simp [r, sys]
lemma s0 : s 0 = 0 := by simp [s, sys]
lemma vs (m) : v (m+1) = p m := by simp only [v, p]; rw [sys]
lemma ps (m) : p (m+1) = 3 * r m := by simp only [p, r]; rw [sys]
lemma qs (m) : q (m+1) = ∑ i ∈ Finset.range (m+1), (m.choose i : ℤ) * v i * p (m-i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℤ) * v i * p (m-i))]
  simp only [v, p, q]; rw [sys]
lemma rs (m) : r (m+1) = ∑ i ∈ Finset.range (m+1), (m.choose i : ℤ) * q i * p (m-i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℤ) * q i * p (m-i))]
  simp only [q, p, r]; rw [sys]
lemma ss (m) : s (m+1) = ∑ i ∈ Finset.range (m+1), (m.choose i : ℤ) * r i * p (m-i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (m.choose i : ℤ) * r i * p (m-i))]
  simp only [r, p, s]; rw [sys]

noncomputable def E (f : ℕ → ℤ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (f n : ℚ) / n.factorial

lemma dE (f : ℕ → ℤ) : d⁄dX ℚ (E f) = E (fun n => f (n+1)) := by
  ext n
  rw [coeff_derivative, E, E, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp

lemma mulE (f g : ℕ → ℤ) :
    E f * E g = E (fun m => ∑ i ∈ Finset.range (m+1), (m.choose i : ℤ) * f i * g (m-i)) := by
  ext n
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (E f) * coeff j (E g))]
  simp only [E, coeff_mk]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.cast_choose ℚ (by omega : i ≤ n)]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma cE (f : ℕ → ℤ) : constantCoeff (E f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, E, coeff_mk]; simp

lemma dv : d⁄dX ℚ (E v) = E p := by rw [dE]; simp only [vs]
lemma dp : d⁄dX ℚ (E p) = 3 * E r := by
  rw [dE]
  ext n
  have : (3 : ℚ⟦X⟧) = C (3:ℚ) := (map_ofNat C 3).symm
  rw [this, coeff_C_mul]
  simp only [E, coeff_mk, ps]
  push_cast; ring
lemma dq : d⁄dX ℚ (E q) = E v * E p := by rw [dE, mulE]; simp only [qs]
lemma dr : d⁄dX ℚ (E r) = E q * E p := by rw [dE, mulE]; simp only [rs]
lemma ds : d⁄dX ℚ (E s) = E r * E p := by rw [dE, mulE]; simp only [ss]

lemma Qeq : 2 * E q = E v ^ 2 := by
  apply derivative.ext
  · rw [two_mul, map_add, dq, Derivation.leibniz_pow, dv]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  · simp [cE, v0, q0]

lemma Req : 6 * E r = E v ^ 3 := by
  apply derivative.ext
  · have h6 : d⁄dX ℚ (6 * E r) = 6 * (E q * E p) := by
      rw [Derivation.leibniz, dr]
      have : d⁄dX ℚ (6 : ℚ⟦X⟧) = 0 := by
        exact_mod_cast Derivation.map_natCast (d⁄dX ℚ) 6
      rw [this]; simp
    rw [h6, Derivation.leibniz_pow, dv]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast
    linear_combination (3 * E p) * Qeq
  · simp [cE, v0, r0]

lemma d_nat_mul (k : ℕ) (f : ℚ⟦X⟧) : d⁄dX ℚ ((k : ℚ⟦X⟧) * f) = k * d⁄dX ℚ f := by
  rw [Derivation.leibniz, Derivation.map_natCast]; simp

lemma Seq : 24 * E s = E v ^ 4 := by
  apply derivative.ext
  · have h := d_nat_mul 24 (E s)
    push_cast at h
    rw [h, ds, Derivation.leibniz_pow, dv]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast
    linear_combination (4 * E p) * Req
  · simp [cE, v0, s0]

lemma Psq : E p ^ 2 = 1 + 6 * E s := by
  apply derivative.ext
  · have h := d_nat_mul 6 (E s)
    push_cast at h
    rw [map_add, Derivation.map_one_eq_zero, h, ds, Derivation.leibniz_pow, dp]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  · simp [cE, p0, s0]

lemma two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

lemma ddq : d⁄dX ℚ (d⁄dX ℚ (E q)) = 1 + 18 * E s := by
  rw [dq, Derivation.leibniz, dv, dp, smul_eq_mul, smul_eq_mul]
  have h2 : (2 : ℚ⟦X⟧) ≠ 0 := two_ne
  apply mul_left_cancel₀ h2
  linear_combination (2 : ℚ⟦X⟧) * Psq + E v * Req - Seq

lemma q_rec (m : ℕ) : q (m+2) = (if m = 0 then 1 else 0) + 18 * s m := by
  have h := congrArg (coeff m) ddq
  rw [dE, dE] at h
  have e : (18 : ℚ⟦X⟧) = C (18:ℚ) := (map_ofNat C 18).symm
  rw [map_add, e, coeff_C_mul, coeff_one] at h
  simp only [E, coeff_mk] at h
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have : (q (m+2) : ℚ) = (if m = 0 then 1 else 0) + 18 * (s m : ℚ) := by
    rw [div_eq_iff hm] at h
    rw [show m + 2 = m + 1 + 1 from rfl, h]
    split_ifs with h0
    · subst h0; simp
    · rw [zero_add]; field_simp; rw [zero_add]
  exact_mod_cast this

lemma q_mod (i : ℕ) : (q i : ZMod 2) = if i = 2 then 1 else 0 := by
  match i with
  | 0 => simp [q0]
  | 1 => rw [qs]; simp [v0]
  | m+2 =>
    rw [q_rec]
    have : (18 : ZMod 2) = 0 := by decide
    push_cast
    rw [this]
    simp

lemma p_rec (m : ℕ) (hm : 2 ≤ m) : (p (m+2) : ZMod 2) = (m.choose 2 : ZMod 2) * p (m-2) := by
  rw [ps, rs]
  push_cast
  have : (3 : ZMod 2) = 1 := by decide
  rw [this, one_mul, Finset.sum_eq_single 2]
  · rw [q_mod]; simp
  · intro b _ hb; rw [q_mod, if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

lemma p_odd (n : ℕ) : (p (4*n) : ZMod 2) = 1 := by
  induction n with
  | zero => simp [p0]
  | succ n ih =>
    rw [show 4*(n+1) = (4*n+2)+2 by ring, p_rec _ (by omega), Nat.add_sub_cancel, ih, mul_one]
    have h : (4*n+2).choose 2 = 2 * (4*n^2+3*n) + 1 := by
      rw [Nat.choose_two_right]
      have : (4*n+2) * (4*n+2-1) = 2 * (2 * (4*n^2+3*n) + 1) := by
        rw [show 4*n+2-1 = 4*n+1 by omega]; ring
      omega
    rw [h]
    push_cast
    have : (2 : ZMod 2) = 0 := by decide
    rw [this]; ring

noncomputable def w : ℚ⟦X⟧ := PowerSeries.mk fun n => 2^n * (v n : ℚ) / (2 * n.factorial)

lemma w_eq : (2 : ℚ⟦X⟧) * w = rescale (2:ℚ) (E v) := by
  ext n
  have e : (2 : ℚ⟦X⟧) = C (2:ℚ) := (map_ofNat C 2).symm
  rw [e, coeff_C_mul, coeff_rescale]
  simp only [w, E, coeff_mk]
  field_simp

lemma d_rescale (c : ℚ) (f : ℚ⟦X⟧) :
    d⁄dX ℚ (rescale c f) = C c * rescale c (d⁄dX ℚ f) := by
  ext n
  rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_derivative, pow_succ]
  ring

lemma ddw : d⁄dX ℚ (d⁄dX ℚ w) = 8 * w^3 := by
  have h2 : (2 : ℚ⟦X⟧) ≠ 0 := two_ne
  have key : d⁄dX ℚ (d⁄dX ℚ ((2 : ℚ⟦X⟧) * w)) = 2 * (8 * w^3) := by
    rw [w_eq, d_rescale, dv]
    have hC : ∀ f : ℚ⟦X⟧, d⁄dX ℚ (C (2:ℚ) * f) = C (2:ℚ) * d⁄dX ℚ f := by
      intro f
      rw [Derivation.leibniz, derivative_C]; simp
    rw [hC, d_rescale, dp]
    have e : C (2:ℚ) = (2 : ℚ⟦X⟧) := map_ofNat C 2
    have e3 : rescale (2:ℚ) (3 * E r) = 3 * rescale (2:ℚ) (E r) := by
      rw [map_mul, map_ofNat]
    have e6 : 6 * rescale (2:ℚ) (E r) = (2 * w)^3 := by
      have := congrArg (rescale (2:ℚ)) Req
      rw [map_mul, map_pow, map_ofNat, ← w_eq] at this
      exact this
    rw [e, e3]
    linear_combination (2 : ℚ⟦X⟧) * e6
  have hd : ∀ f : ℚ⟦X⟧, d⁄dX ℚ ((2:ℚ⟦X⟧) * f) = 2 * d⁄dX ℚ f := by
    intro f
    have := d_nat_mul 2 f
    simpa using this
  rw [hd, hd] at key
  exact mul_left_cancel₀ h2 key

lemma uniq (f g : ℚ⟦X⟧) (hf : d⁄dX ℚ (d⁄dX ℚ f) = 8 * f^3) (hg : d⁄dX ℚ (d⁄dX ℚ g) = 8 * g^3)
    (h0 : coeff 0 f = coeff 0 g) (h1 : coeff 1 f = coeff 1 g) : f = g := by
  have key : ∀ m, Agree (m+2) f g := by
    intro m
    induction m with
    | zero =>
      intro k hk
      interval_cases k
      · exact h0
      · exact h1
    | succ m ih =>
      intro k hk
      by_cases hk' : k < m+2
      · exact ih k hk'
      obtain rfl : k = m+2 := by omega
      have h3 := agree_pow3 ih m (by omega)
      have e : (8 : ℚ⟦X⟧) = C (8:ℚ) := (map_ofNat C 8).symm
      have a1 := congrArg (coeff m) hf
      have a2 := congrArg (coeff m) hg
      rw [coeff_derivative, coeff_derivative, e, coeff_C_mul] at a1 a2
      rw [h3, ← a2] at a1
      have n1 : ((m:ℚ) + 1) ≠ 0 := by positivity
      have n2 : (((m+1 : ℕ):ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ n2 (mul_right_cancel₀ n1 a1)
  ext k
  exact key k k (by omega)

lemma u_eq_w : u = w := by
  apply uniq _ _ ddu ddw
  · have hu : coeff 0 u = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, u, map_mul, cS, mul_zero]
    have hw : coeff 0 w = 0 := by simp only [w, coeff_mk, v0]; simp
    rw [hu, hw]
  · have h := congrArg (coeff 0) du
    rw [coeff_derivative, coeff_zero_eq_constantCoeff_apply (2 * A^4 - 1), map_sub, map_mul,
      map_pow, cA, map_ofNat, map_one] at h
    norm_num at h
    rw [h]
    simp [w, vs, p0]

end Sol

open Sol in
public theorem solution : type_of% @_root_.OeisA153303.a_div_pow_odd := by
  intro n hn
  refine ⟨p (4*n), ?_, ?_⟩
  · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h
    have h' : (p (4*n) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast h)
    rw [p_odd] at h'
    exact one_ne_zero h'
  · have h := congrArg (coeff (4*n)) du
    rw [u_eq_w, coeff_derivative, map_sub, coeff_one, if_neg (by omega), sub_zero] at h
    have e : (2 : ℚ⟦X⟧) = C (2:ℚ) := (map_ofNat C 2).symm
    rw [e, coeff_C_mul] at h
    rw [a_eq]
    simp only [w, coeff_mk, vs] at h
    have hA : coeff (4*n) (A^4) = 2^(4*n+1) * (p (4*n) : ℚ) / (2 * (4*n+1).factorial)
        * (((4*n : ℕ) : ℚ) + 1) / 2 := by
      rw [h]; ring
    rw [hA, Nat.factorial_succ]
    obtain ⟨k, hk⟩ : ∃ k, 4*n = k+1 := ⟨4*n-1, by omega⟩
    rw [hk, Nat.add_sub_cancel]
    have : ((k+1).factorial : ℚ) ≠ 0 := by positivity
    have : ((k:ℚ)+1+1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
