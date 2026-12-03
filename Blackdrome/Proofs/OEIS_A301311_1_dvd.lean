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
public import Blackdrome.Statements.OEIS_A301311_1
import Blackdrome.Statements.OEIS_A301311_1

open Polynomial Finset
open OeisA301311

namespace Bdr

def T (r : ℚ) (m : ℕ) : ℚ := (moments r m).getD m 0

lemma moments_succ (r : ℚ) (M : ℕ) : moments r (M + 1) = moments r M ++
    [((if M + 1 = 0 then 1 else 0) + r * ∑ j ∈ Finset.range (M + 1),
      ((M+1).choose j : ℚ) * (moments r M).getD j 0) / (1 - r)] := by
  unfold moments
  rw [List.range_succ (n := M + 1), List.foldl_append]
  rfl

lemma moments_length (r : ℚ) (M : ℕ) : (moments r M).length = M + 1 := by
  induction M with
  | zero => simp [moments]
  | succ M ih => rw [moments_succ]; simp [ih]

lemma moments_getD (r : ℚ) (M m : ℕ) (h : m ≤ M) : (moments r M).getD m 0 = T r m := by
  induction M with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ M ih =>
    rcases Nat.lt_or_ge m (M+1) with h' | h'
    · rw [moments_succ, List.getD_append _ _ _ _ (by rw [moments_length]; omega)]
      exact ih (by omega)
    · obtain rfl : m = M + 1 := by omega
      rfl

lemma T_rec (r : ℚ) (m : ℕ) : T r m =
    ((if m = 0 then 1 else 0) + r * ∑ j ∈ Finset.range m, (m.choose j : ℚ) * T r j) / (1 - r) := by
  cases m with
  | zero => simp [T, moments]
  | succ M =>
    unfold T
    rw [moments_succ, List.getD_append_right _ _ _ _ (by rw [moments_length])]
    rw [moments_length]
    simp only [Nat.sub_self, List.getD_cons_zero]
    congr 3
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [moments_getD r M j (by simp at hj; omega)]
    rfl

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun d => LinearMap.toSpanSingleton ℚ ℚ (T (2/3) d))

lemma L_monomial (d : ℕ) (c : ℚ) : L (monomial d c) = c * T (2/3) d := by
  simp [L, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

lemma L_shift (p : ℚ[X]) : L p = p.eval 0 + 2/3 * L (p.comp (X + 1)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, map_add, eval_add]; linear_combination hp + hq
  | monomial m c =>
    have h1 : (monomial m c).comp (X + 1) =
        ∑ j ∈ range (m+1), monomial j (c * (m.choose j : ℚ)) := by
      rw [monomial_comp, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, C_mul, map_natCast]
      ring
    rw [h1, map_sum, L_monomial]
    simp only [L_monomial]
    rw [Finset.sum_range_succ]
    have h2 : ∑ j ∈ range m, c * (m.choose j : ℚ) * T (2/3) j
        = c * ∑ j ∈ range m, (m.choose j : ℚ) * T (2/3) j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, Nat.choose_self]
    have h3 := T_rec (2/3) m
    have h4 : (monomial m c).eval 0 = c * (if m = 0 then 1 else 0) := by
      rw [eval_monomial]
      cases m <;> simp
    rw [h4]
    push_cast
    linear_combination (c/3) * h3

noncomputable def D (p : ℚ[X]) : ℚ[X] := p.comp (X + 1) - p

lemma M_step (p : ℚ[X]) : L p / 3 = p.eval 0 + 2 * (L (D p) / 3) := by
  have := L_shift p
  rw [D, map_sub]
  linear_combination this

lemma M_iter (J : ℕ) (p : ℚ[X]) :
    L p / 3 = ∑ j ∈ range J, 2^j * (D^[j] p).eval 0 + 2^J * (L (D^[J] p) / 3) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih, M_step (D^[J] p), sum_range_succ, Function.iterate_succ_apply']
    ring

lemma D_eval (j : ℕ) (p : ℚ[X]) :
    (fun x => (D^[j] p).eval x) = (fwdDiff (1:ℚ))^[j] (fun x => p.eval x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    simp [D, fwdDiff, eval_comp]

lemma M_sum (J : ℕ) (p : ℚ[X]) (h : p.natDegree < J) :
    L p / 3 = ∑ j ∈ range J, 2^j * (D^[j] p).eval 0 := by
  have h0 : D^[J] p = 0 := by
    apply Polynomial.funext
    intro x
    have := congrFun (D_eval J p) x
    rw [this, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h]
    simp
  rw [M_iter J p, h0]; simp

noncomputable def Q (s : ℚ) (n : ℕ) : ℚ[X] := ∏ i ∈ range n, (X^2 + C (s - i))

lemma poly_succ (n : ℕ) (s : ℚ) : poly (n+1) s = mulStep (poly n s) (s - n) := by
  unfold poly
  simp [List.range_succ, List.foldl_append]

lemma poly_length (n : ℕ) (s : ℚ) : (poly n s).length = 2 * n + 1 := by
  induction n with
  | zero => simp [poly]
  | succ n ih => rw [poly_succ]; simp [mulStep, ih]; omega

lemma mulStep_getD (c : List ℚ) (s : ℚ) (d : ℕ) :
    (mulStep c s).getD d 0 = (if 2 ≤ d then c.getD (d - 2) 0 else 0) + s * c.getD d 0 := by
  rcases Nat.lt_or_ge d (c.length + 2) with h | h
  · simp [mulStep, List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simpa [mulStep] using h),
      List.getD_eq_default c _ (by omega : c.length ≤ d),
      List.getD_eq_default c _ (by omega : c.length ≤ d - 2)]
    simp

lemma poly_coeff (n : ℕ) (s : ℚ) (d : ℕ) : (poly n s).getD d 0 = (Q s n).coeff d := by
  induction n generalizing d with
  | zero =>
    cases d <;> simp [poly, Q, coeff_one]
  | succ n ih =>
    rw [poly_succ, mulStep_getD, Q, prod_range_succ, ← Q, mul_add, coeff_add,
      coeff_mul_X_pow', coeff_mul_C, ih, ih]
    ring

lemma Q_natDegree (n : ℕ) (s : ℚ) : (Q s n).natDegree < 2 * n + 1 := by
  have : (Q s n).natDegree ≤ 2 * n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [← poly_coeff, List.getD_eq_default]
    rw [poly_length]; omega
  omega

lemma L_Q (n : ℕ) (s : ℚ) :
    L (Q s n) = ∑ d ∈ range (poly n s).length, (poly n s).getD d 0 * T (2/3) d := by
  conv_lhs => rw [(Q s n).as_sum_range' (2*n+1) (Q_natDegree n s)]
  rw [map_sum, poly_length]
  simp only [L_monomial, poly_coeff]

lemma a_eq (n : ℕ) : a n = L (C ((n.factorial : ℚ)⁻¹) * Q ((n:ℚ)-1) n) / 3 := by
  rw [← smul_eq_C_mul, map_smul, L_Q, smul_eq_mul]
  unfold a S
  simp only
  rw [inv_mul_eq_div]
  congr 2
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [moments_getD]
  simp at hd; omega

def g (n k : ℕ) : ℕ := (k^2 + n - 1).choose n

lemma P_eval (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (C ((n.factorial : ℚ)⁻¹) * Q ((n:ℚ)-1) n).eval (k:ℚ) = (g n k : ℚ) := by
  have h : (Q ((n:ℚ)-1) n).eval (k:ℚ) = ((k^2+n-1).descFactorial n : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Q, eval_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp at hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp; ring
  rw [eval_mul, eval_C, h, Nat.descFactorial_eq_factorial_mul_choose, g]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

def Z (n N : ℕ) : ℤ :=
  ∑ j ∈ range N, 2^j * ∑ i ∈ range (j+1), (-1)^(j-i) * (j.choose i : ℤ) * (g n i : ℤ)

lemma a_int (n N : ℕ) (hn : 1 ≤ n) (hN : 2 * n < N) : a n = (Z n N : ℚ) := by
  have hdeg : (C ((n.factorial : ℚ)⁻¹) * Q ((n:ℚ)-1) n).natDegree < N :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (lt_of_lt_of_le (Q_natDegree n _) (by omega))
  rw [a_eq, M_sum N _ hdeg, Z]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := congrFun (D_eval j (C ((n.factorial : ℚ)⁻¹) * Q ((n:ℚ)-1) n)) 0
  rw [this, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (0:ℚ) + i • (1:ℚ) = (i:ℚ) := by simp
  rw [e, P_eval n hn]
  simp [zsmul_eq_mul]

lemma g_zero (n : ℕ) (hn : 1 ≤ n) : g n 0 = 0 := by
  unfold g; exact Nat.choose_eq_zero_of_lt (by omega)

lemma Z_two (n N : ℕ) (hn : 1 ≤ n) : (2:ℤ) ∣ Z n N := by
  refine Finset.dvd_sum fun j _ => ?_
  cases j with
  | zero => simp [g_zero n hn]
  | succ j => exact Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero j)) _

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma choose_N (e k : ℕ) (h0 : k ≠ 0) (h : k < 5^e) : (((5^e).choose k : ℕ) : ZMod 5) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.Prime.dvd_choose_pow (by norm_num) h0 (by omega)

lemma choose_top (e m : ℕ) (h : m < 5^e) :
    (((5^e - 1).choose m : ℕ) : ZMod 5) = (-1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := choose_N e (m+1) (by omega) h
    have e1 : 5^e = (5^e - 1) + 1 := by omega
    rw [e1, Nat.choose_succ_succ', Nat.cast_add, ih (by omega)] at h1
    rw [pow_succ]
    linear_combination h1

lemma choose_flip (e i m : ℕ) (h : i + m < 5^e) :
    (((i+m).choose i : ℕ) : ZMod 5) = (-1)^m * (((5^e - 1 - i).choose m : ℕ) : ZMod 5) := by
  induction i generalizing m with
  | zero =>
    rw [Nat.sub_zero, choose_top e m (by omega), ← mul_pow]
    simp
  | succ i ih =>
    induction m with
    | zero => simp
    | succ m ihm =>
      have A := ih (m+1) (by omega)
      have B := ihm (by omega)
      have e1 : 5^e - 1 - i = (5^e - 1 - (i+1)) + 1 := by omega
      rw [e1, Nat.choose_succ_succ', Nat.cast_add] at A
      have e2 : (i+1+(m+1)).choose (i+1) = (i+(m+1)).choose i + (i+1+m).choose (i+1) := by
        rw [show i+1+(m+1) = (i+m+1)+1 by omega, Nat.choose_succ_succ',
          show i+(m+1) = i+m+1 by omega, show i+1+m = i+m+1 by omega]
      rw [e2, Nat.cast_add, A, B, pow_succ]
      ring

lemma weight (e i : ℕ) (h : i < 5^e) :
    ∑ j ∈ Ico i (5^e), (2:ZMod 5)^j * ((-1)^(j-i) * (j.choose i : ZMod 5)) = (-1)^i := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hs : 5^e - i = (5^e - 1 - i) + 1 := by omega
  have : ∀ m ∈ range (5^e - i), (2:ZMod 5)^(i+m) * ((-1)^(i+m-i) * ((i+m).choose i : ZMod 5))
      = 2^i * (2^m * 1^(5^e - 1 - i - m) * ((5^e - 1 - i).choose m : ZMod 5)) := by
    intro m hm
    simp at hm
    rw [Nat.add_sub_cancel_left, choose_flip e i m (by omega), pow_add]
    have : ((-1:ZMod 5))^m * (-1)^m = 1 := by rw [← mul_pow]; simp
    rw [one_pow]
    linear_combination (2^i * 2^m * ((5^e - 1 - i).choose m : ZMod 5)) * this
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hs, ← add_pow]
  have h4 : 4 ∣ 5^e - 1 := by simpa using Nat.sub_dvd_pow_sub_pow 5 1 e
  have h3 : (3:ZMod 5)^(5^e - 1 - i) * 3^i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    obtain ⟨t, ht⟩ := h4
    rw [ht, pow_mul, show (3:ZMod 5)^4 = 1 by decide, one_pow]
  have h6 : ((3:ZMod 5))^i * (2:ZMod 5)^i = 1 := by
    rw [← mul_pow, show (3:ZMod 5) * 2 = 1 by decide, one_pow]
  have h7 : (2:ZMod 5)^i * 2^i = (-1)^i := by
    rw [← mul_pow, show (2:ZMod 5) * 2 = -1 by decide]
  rw [show (2:ZMod 5) + 1 = 3 by decide]
  linear_combination (-((2:ZMod 5)^i * 3^(5^e - 1 - i))) * h6
    + ((2:ZMod 5)^i * 2^i) * h3 + h7

lemma g_period (e n a t : ℕ) (h : n < 5^e) :
    (((a + 5^e * t).choose n : ℕ) : ZMod 5) = (a.choose n : ZMod 5) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + 5^e * (t+1) = 5^e + (a + 5^e * t) by ring, Nat.add_choose_eq, Nat.cast_sum,
      Finset.sum_eq_single (0, n)]
    · simpa using ih
    · rintro ⟨x, y⟩ hxy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hx : x ≠ 0 := by
        rintro rfl
        apply hne
        simp at hxy; simp [hxy]
      rw [Nat.cast_mul, choose_N e x hx (by omega), zero_mul]
    · intro h'
      exact absurd (by simp) h'

lemma g_sym_half (e n i : ℕ) (hn : 1 ≤ n) (h : n < 5^e) (hi : 2 * i ≤ 5^e) :
    (g n (5^e - i) : ZMod 5) = (g n i : ZMod 5) := by
  have : (5^e - i)^2 + n - 1 = (i^2 + n - 1) + 5^e * (5^e - 2*i) := by
    have : (5^e - i)^2 = i^2 + 5^e * (5^e - 2*i) := by
      zify [hi, (by omega : i ≤ 5^e)]; ring
    omega
  unfold g
  rw [this, g_period e n _ _ h]

lemma g_sym (e n i : ℕ) (hn : 1 ≤ n) (h : n < 5^e) (hi : i ≤ 5^e) :
    (g n (5^e - i) : ZMod 5) = (g n i : ZMod 5) := by
  rcases le_or_gt (2*i) (5^e) with h' | h'
  · exact g_sym_half e n i hn h h'
  · have := g_sym_half e n (5^e - i) hn h (by omega)
    rw [Nat.sub_sub_self hi] at this
    exact this.symm

lemma Z_five (e n : ℕ) (hn : 1 ≤ n) (h : n < 5^e) : ((Z n (5^e) : ℤ) : ZMod 5) = 0 := by
  have h1 : ((Z n (5^e) : ℤ) : ZMod 5) = ∑ i ∈ range (5^e), (-1)^i * (g n i : ZMod 5) := by
    unfold Z
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm' (t' := range (5^e)) (s' := fun i => Ico i (5^e))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [← weight e i (by simpa using hi), Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro j i
      simp only [mem_range, mem_Ico]
      omega
  rw [h1]
  have hN : 5^e = (5^e - 1) + 1 := by omega
  rw [hN, Finset.sum_range_succ', g_zero n hn]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  set F : ℕ → ZMod 5 := fun i => (-1)^(i+1) * (g n (i+1) : ZMod 5) with hF
  have hodd : Odd (5^e) := Odd.pow (by decide)
  have hr : ∑ i ∈ range (5^e - 1), F (5^e - 1 - 1 - i) = ∑ i ∈ range (5^e - 1), -F i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    have e1 : 5^e - 1 - 1 - i + 1 = 5^e - (i+1) := by omega
    simp only [hF, e1]
    rw [g_sym e n (i+1) hn h (by omega)]
    have : (-1 : ZMod 5)^(5^e - (i+1)) * (-1)^(i+1) = -1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), hodd.neg_one_pow]
    have sq : (-1 : ZMod 5)^(i+1) * (-1)^(i+1) = 1 := by rw [← mul_pow]; simp
    have : (-1 : ZMod 5)^(5^e - (i+1)) = -(-1)^(i+1) := by
      linear_combination ((-1 : ZMod 5)^(i+1)) * this - ((-1 : ZMod 5)^(5^e - (i+1))) * sq
    rw [this]; ring
  rw [Finset.sum_range_reflect F, Finset.sum_neg_distrib] at hr
  have h2 : (2 : ZMod 5) * ∑ i ∈ range (5^e - 1), F i = 0 := by linear_combination hr
  exact (mul_eq_zero.mp h2).resolve_left (by decide)

end Bdr

public theorem solution : type_of% @_root_.OeisA301311.dvd := by
  intro n hn
  have h : 2 * n < 5^(2*n) := Nat.lt_pow_self (by norm_num)
  have h2 := Bdr.Z_two n (5^(2*n)) hn
  have h5 : (5:ℤ) ∣ Bdr.Z n (5^(2*n)) := by
    have := Bdr.Z_five (2*n) n hn (by omega)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  have h10 : (10:ℤ) ∣ Bdr.Z n (5^(2*n)) := by omega
  obtain ⟨k, hk⟩ := h10
  refine ⟨k, ?_⟩
  rw [Bdr.a_int n (5^(2*n)) hn h, hk]
  push_cast; ring
