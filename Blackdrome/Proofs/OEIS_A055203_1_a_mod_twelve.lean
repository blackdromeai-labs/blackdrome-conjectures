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
import Blackdrome.Statements.OEIS_A055203_1

open Polynomial Finset OeisA055203

namespace BdrSol

lemma len (n : ℕ) : (fubStep^[n] [1]).length = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [fubStep, ih]

lemma step (L : List ℕ) : fubStep L
    = L ++ [∑ j ∈ range L.length, L.getD (L.length - 1 - j) 0 * L.length.choose (j + 1)] := rfl

lemma stable (n j : ℕ) (h : j ≤ n) : (fubStep^[n] [1]).getD j 0 = fub j := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n+1) with h' | h'
    · rw [Function.iterate_succ_apply']
      rw [step]
      rw [List.getD_append _ _ _ _ (by rw [len]; exact h')]
      exact ih (by omega)
    · have : j = n+1 := by omega
      subst this; rfl

lemma fub_succ (n : ℕ) : fub (n+1) = ∑ j ∈ range (n+1), fub (n - j) * (n+1).choose (j+1) := by
  show (fubStep^[n+1] [1]).getD (n+1) 0 = _
  rw [Function.iterate_succ_apply']
  rw [step]
  rw [List.getD_append_right _ _ _ _ (by rw [len]), len]
  simp only [Nat.sub_self, List.getD_cons_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.add_sub_cancel, stable n (n-j) (by omega)]

lemma fub_rec (n : ℕ) : fub (n+1) = ∑ i ∈ range (n+1), fub i * (n+1).choose i := by
  rw [fub_succ, ← sum_range_reflect (fun i => fub i * (n+1).choose i)]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have e : n + 1 - 1 - j = n - j := by omega
  rw [e]
  congr 1
  rw [← Nat.choose_symm (by omega : j + 1 ≤ n + 1)]
  congr 1
  omega

lemma fub_all (n : ℕ) :
    ∑ i ∈ range (n+1), (fub i : ℚ) * (n.choose i : ℚ) = 2 * (fub n : ℚ) - (0:ℚ)^n := by
  cases n with
  | zero =>
    have : fub 0 = 1 := rfl
    simp [this]; norm_num
  | succ n =>
    rw [sum_range_succ, Nat.choose_self]
    have h := congrArg (fun x : ℕ => (x : ℚ)) (fub_rec n)
    push_cast at h
    rw [← h]
    simp; ring

noncomputable def L : ℚ[X] →ₗ[ℚ] ℚ :=
  (Polynomial.basisMonomials ℚ).constr ℚ (fun n => (fub n : ℚ))

lemma L_X (n : ℕ) : L (X^n) = fub n := by
  have : (X^n : ℚ[X]) = Polynomial.basisMonomials ℚ n := by
    simp [Polynomial.coe_basisMonomials, X_pow_eq_monomial]
  rw [this, L, Module.Basis.constr_basis]

lemma L_shift (p : ℚ[X]) : L (p.comp (X+1)) = 2 * L p - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, map_add, map_add, eval_add, hp, hq]; ring
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, ← smul_eq_C_mul,
      ← smul_eq_C_mul, map_smul, map_smul, eval_smul, eval_pow, eval_X, L_X]
    have : L ((X+1)^n) = 2 * (fub n : ℚ) - (0:ℚ)^n := by
      rw [← fub_all, add_pow, map_sum]
      apply sum_congr rfl
      intro i _
      have : (X^i * 1^(n-i) * (n.choose i : ℚ[X])) = (n.choose i : ℚ) • X^i := by
        rw [smul_eq_C_mul, map_natCast]; ring
      rw [this, map_smul, L_X, smul_eq_mul, mul_comm]
    rw [this]
    simp only [smul_eq_mul]; ring

noncomputable def D (k : ℕ) : ℚ[X] := descPochhammer ℚ k

lemma D_succ (k : ℕ) : D (k+1) = D k * (X - (k:ℚ[X])) := descPochhammer_succ_right ℚ k

lemma D_comp (k : ℕ) : (D (k+1)).comp (X+1) = D (k+1) + ((k:ℚ)+1) • D k := by
  have h : (D (k+1)).comp (X+1) = (X+1) * D k := by
    unfold D
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc]
    simp
  rw [h, D_succ, smul_eq_C_mul, map_add, map_natCast, map_one]
  ring

lemma L_D (k : ℕ) : L (D k) = (k.factorial : ℚ) := by
  induction k with
  | zero =>
    have h : D 0 = X^0 := by simp [D]
    have : fub 0 = 1 := rfl
    rw [h, L_X, this]; simp
  | succ k ih =>
    have h := L_shift (D (k+1))
    have e : (D (k+1)).eval 0 = 0 := by
      unfold D
      exact descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero k)
    rw [D_comp, map_add, map_smul, e, ih, smul_eq_mul] at h
    rw [Nat.factorial_succ]
    push_cast
    linarith

noncomputable def B (k : ℕ) : ℚ[X] := C ((k.factorial : ℚ)⁻¹) * D k

lemma L_B (k : ℕ) : L (B k) = 1 := by
  rw [B, ← smul_eq_C_mul, map_smul, L_D, smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast k.factorial_ne_zero

noncomputable def P : ℚ[X] := C (1/2 : ℚ) * (X * (X - 1))

lemma P_B (k : ℕ) : P * B k = ((k+2).choose 2 : ℚ) • B (k+2) + (((k:ℚ)+1) * k) • B (k+1)
    + (k.choose 2 : ℚ) • B k := by
  have hk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 : (k:ℚ) + 1 ≠ 0 := by positivity
  have h2 : (k:ℚ) + 2 ≠ 0 := by positivity
  have e2 : ((k+2).choose 2 : ℚ) * (((k+2).factorial : ℚ))⁻¹ = (1/2) * (k.factorial : ℚ)⁻¹ := by
    rw [Nat.cast_choose_two, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have : (k:ℚ) + 1 + 1 = k + 2 := by ring
    rw [this]
    field_simp
    ring
  have e1 : (((k:ℚ)+1) * k) * (((k+1).factorial : ℚ))⁻¹ = (k:ℚ) * (k.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have e0 : (k.choose 2 : ℚ) * ((k.factorial : ℚ))⁻¹
      = ((k:ℚ) * ((k:ℚ)-1) * (1/2)) * (k.factorial : ℚ)⁻¹ := by
    rw [Nat.cast_choose_two]; ring
  unfold B
  simp only [smul_eq_C_mul, ← mul_assoc (C _) (C _), ← C_mul]
  rw [e2, e1, e0, D_succ (k+1), D_succ k]
  unfold P
  have hh : (C (1/2:ℚ)) * 2 = 1 := by
    rw [show (2:ℚ[X]) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  simp only [C_mul, map_sub, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
  linear_combination (C ((k.factorial:ℚ)⁻¹) * D k * ((k:ℚ[X]) * X - (k:ℚ[X])^2)) * hh

def c : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => k.choose 2 * c n (k-2) + k * (k-1) * c n (k-1) + k.choose 2 * c n k

lemma c_zero (n : ℕ) : ∀ k, 2*n < k → c n k = 0 := by
  induction n with
  | zero => intro k hk; simp [c]; omega
  | succ n ih =>
    intro k hk
    simp [c, ih (k-2) (by omega), ih (k-1) (by omega), ih k (by omega)]

lemma c_sum {M : Type*} [AddCommGroup M] [Module ℚ M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (2*(n+1)+1), (c (n+1) k : ℚ) • f k
      = ∑ k ∈ range (2*n+1), (c n k : ℚ) • (((k+2).choose 2 : ℚ) • f (k+2)
          + (((k:ℚ)+1) * k) • f (k+1) + (k.choose 2 : ℚ) • f k) := by
  have e : 2*(n+1)+1 = 2*n+1+1+1 := by ring
  have s1 : ∑ k ∈ range (2*n+1+1+1), ((k.choose 2 * c n (k-2) : ℕ) : ℚ) • f k
      = ∑ k ∈ range (2*n+1), (c n k : ℚ) • (((k+2).choose 2 : ℚ) • f (k+2)) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [zero_add, Nat.choose_zero_succ, show Nat.choose 1 2 = 0 from rfl, zero_mul, Nat.cast_zero,
      zero_smul, add_zero]
    apply sum_congr rfl
    intro k _
    rw [smul_smul, show k+1+1-2 = k from rfl, Nat.cast_mul, mul_comm]
  have s2 : ∑ k ∈ range (2*n+1+1+1), ((k * (k-1) * c n (k-1) : ℕ) : ℚ) • f k
      = ∑ k ∈ range (2*n+1), (c n k : ℚ) • ((((k:ℚ)+1) * k) • f (k+1)) := by
    rw [sum_range_succ', sum_range_succ]
    simp only [zero_mul, Nat.cast_zero, zero_smul, add_zero, Nat.add_sub_cancel,
      c_zero n (2*n+1) (by omega), mul_zero]
    apply sum_congr rfl
    intro k _
    rw [smul_smul]
    congr 1
    push_cast; ring
  have s3 : ∑ k ∈ range (2*n+1+1+1), ((k.choose 2 * c n k : ℕ) : ℚ) • f k
      = ∑ k ∈ range (2*n+1), (c n k : ℚ) • ((k.choose 2 : ℚ) • f k) := by
    rw [sum_range_succ, sum_range_succ]
    simp only [c_zero n (2*n+1) (by omega), c_zero n (2*n+1+1) (by omega), mul_zero,
      Nat.cast_zero, zero_smul, add_zero]
    apply sum_congr rfl
    intro k _
    rw [smul_smul, Nat.cast_mul, mul_comm]
  rw [e]
  simp only [smul_add, sum_add_distrib]
  rw [← s1, ← s2, ← s3, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← add_smul, ← add_smul]
  simp only [c, Nat.cast_add]

lemma P_pow (n : ℕ) : P^n = ∑ k ∈ range (2*n+1), (c n k : ℚ) • B k := by
  induction n with
  | zero => simp [c, B, D]
  | succ n ih =>
    rw [c_sum, pow_succ', ih, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_smul_comm, P_B]

def A (n : ℕ) : ℕ := ∑ k ∈ range (2*n+1), c n k

lemma L_P (n : ℕ) : L (P^n) = (A n : ℚ) := by
  rw [P_pow, map_sum, A, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [map_smul, L_B, smul_eq_mul, mul_one]

lemma A_succ (n : ℕ) : A (n+1) = ∑ k ∈ range (2*n+1), c n k * (2*(k*(k+1)) + 1) := by
  have h := c_sum (M := ℚ) n (fun _ => (1:ℚ))
  simp only [smul_eq_mul, mul_one] at h
  have : (A (n+1) : ℚ) = ((∑ k ∈ range (2*n+1), c n k * (2*(k*(k+1)) + 1) : ℕ) : ℚ) := by
    unfold A
    rw [Nat.cast_sum, h, Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast; ring
  exact_mod_cast this

lemma A_four (n : ℕ) : A n % 4 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : A (n+1) = A n + 4 * ∑ k ∈ range (2*n+1), c n k * (k*(k+1)/2) := by
      rw [A_succ, A, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have h2 : 2 * (k*(k+1)/2) = k*(k+1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      rw [← h2]
      have : 2 * (k * (k + 1) / 2) / 2 = k*(k+1)/2 := by omega
      rw [this]; ring
    omega

lemma c_three (n k : ℕ) (hk : k % 3 = 1) : 3 ∣ c n k := by
  cases n with
  | zero =>
    have : k ≠ 0 := by omega
    simp [c, this]
  | succ n =>
    have h1 : 3 ∣ k - 1 := by omega
    have h2 : 3 ∣ k.choose 2 := by
      rw [Nat.choose_two_right]
      have h3 : 3 ∣ k * (k-1) := dvd_mul_of_dvd_right h1 k
      have h4 : 2 ∣ k * (k-1) := (Nat.even_mul_pred_self k).two_dvd
      omega
    unfold c
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h2 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)) (dvd_mul_of_dvd_left h2 _)

lemma A_three (n : ℕ) : A n % 3 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : A (n+1) ≡ A n [MOD 3] := by
      rw [A_succ, A]
      unfold Nat.ModEq
      rw [sum_nat_mod]
      conv_rhs => rw [sum_nat_mod]
      congr 1
      apply sum_congr rfl
      intro k _
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
      · rw [Nat.mul_mod]
        have : (2*(k*(k+1)) + 1) % 3 = 1 := by
          simp [Nat.add_mod, Nat.mul_mod, h]
        rw [this]; simp
      · have h3 := c_three n k h
        rw [Nat.mod_eq_zero_of_dvd h3, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3 _)]
      · rw [Nat.mul_mod]
        have : (2*(k*(k+1)) + 1) % 3 = 1 := by
          simp [Nat.add_mod, Nat.mul_mod, h]
        rw [this]; simp
    unfold Nat.ModEq at this
    omega

lemma sum_eq (n : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ range (n + 1), n.choose k * fub (n + k) = 2^(n+1) * A n := by
  have h : ((∑ k ∈ range (n + 1), n.choose k * fub (n + k) : ℕ) : ℚ)
      = L ((X * (X+1))^n) := by
    rw [mul_pow, add_pow, mul_sum, map_sum, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    have : (X^n * (X^i * 1^(n-i) * (n.choose i : ℚ[X]))) = (n.choose i : ℚ) • X^(n+i) := by
      rw [smul_eq_C_mul, map_natCast, pow_add]; ring
    rw [this, map_smul, L_X, smul_eq_mul, Nat.cast_mul]
  have hq : (X * (X+1) : ℚ[X])^n = ((X * (X-1) : ℚ[X])^n).comp (X+1) := by
    rw [pow_comp, mul_comp, sub_comp, X_comp, one_comp]
    ring
  have hP : (X * (X-1) : ℚ[X])^n = (2:ℚ)^n • P^n := by
    rw [smul_eq_C_mul, map_pow, ← mul_pow]
    congr 1
    unfold P
    rw [← mul_assoc, ← C_mul]
    norm_num
  rw [hq, L_shift] at h
  have e : ((X * (X-1) : ℚ[X])^n).eval 0 = 0 := by
    simp [hn]
  rw [e, hP, map_smul, L_P, smul_eq_mul, sub_zero] at h
  have : ((∑ k ∈ range (n + 1), n.choose k * fub (n + k) : ℕ) : ℚ)
      = ((2^(n+1) * A n : ℕ) : ℚ) := by
    rw [h]; push_cast; ring
  exact_mod_cast this

lemma a_eq (n : ℕ) (hn : n ≠ 0) : a n = A n := by
  unfold a
  rw [sum_eq n hn]
  have hp : 0 < 2^(n+1) := by positivity
  rw [Nat.add_sub_assoc hp, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), add_zero]

end BdrSol

theorem solution : type_of% @_root_.OeisA055203.a_mod_twelve := by
  intro n
  by_cases hn : n = 0
  · subst hn
    rw [OeisA055203.a_0]
  · rw [BdrSol.a_eq n hn]
    have h3 := BdrSol.A_three n
    have h4 := BdrSol.A_four n
    omega
