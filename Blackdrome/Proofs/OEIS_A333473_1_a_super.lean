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

public import Blackdrome.Statements.OEIS_A333473_1
import Blackdrome.Statements.OEIS_A333473_1

open PowerSeries Finset OeisA333473

namespace Sol

noncomputable def H : PowerSeries ℤ := PowerSeries.mk 1
noncomputable def F : PowerSeries ℤ := (1 + X) * H
noncomputable def G : PowerSeries ℤ := (1 - 2 * X - X ^ 2) * H ^ 2
noncomputable def Phi (m N : ℕ) : ℤ := coeff m (F ^ (m + N - 1) * G)

lemma hH : H * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ

lemma F_rec : F = 1 + X + X * F := by
  unfold F
  linear_combination (1 + X : PowerSeries ℤ) * hH

lemma F_eq : F = G + 2 * X * H ^ 2 := by
  unfold F G
  linear_combination (-(1 + X) * H : PowerSeries ℤ) * hH

lemma dH : d⁄dX ℤ H = H ^ 2 := by
  have h := congrArg (d⁄dX ℤ) hH
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul] at h
  linear_combination H * h - (d⁄dX ℤ H) * hH

lemma dF : d⁄dX ℤ F = 2 * H ^ 2 := by
  unfold F
  simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, dH]
  linear_combination (-H : PowerSeries ℤ) * hH

lemma cf_eq (M j : ℕ) (hM : 1 ≤ M) : (cf M j : ℤ) = coeff j (F ^ M) := by
  unfold F
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold cf
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨d, rfl⟩ : ∃ d, M = d + 1 := ⟨M - 1, by omega⟩
  congr 1
  · have : ((1 + X : PowerSeries ℤ) ^ (d+1)) = (((1 + Polynomial.X) ^ (d+1) : Polynomial ℤ) : PowerSeries ℤ) := by
      push_cast; ring
    rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  · unfold H
    rw [mk_one_pow_eq_mk_choose_add, coeff_mk]
    have e : d + 1 + j - i - 1 = d + (j - i) := by omega
    rw [e, Nat.choose_symm_add]

lemma Phi_mul (m N : ℕ) (h : 1 ≤ m + N) :
    ((m + N : ℕ) : ℤ) * Phi m N = (N : ℤ) * (cf (m + N) m : ℤ) := by
  rw [cf_eq _ _ h]
  unfold Phi
  obtain ⟨L, hL⟩ : ∃ L, m + N = L + 1 := ⟨m + N - 1, by omega⟩
  rw [hL, Nat.add_sub_cancel]
  have hG : F ^ L * G = F ^ (L+1) - C (2:ℤ) * (X * (F ^ L * H ^ 2)) := by
    have : (C (2:ℤ) : PowerSeries ℤ) = 2 := map_ofNat C 2
    rw [this, pow_succ]
    linear_combination (-(F ^ L)) * F_eq
  rw [hG, map_sub, coeff_C_mul]
  cases m with
  | zero =>
    have : N = L + 1 := by omega
    subst this
    simp
  | succ m =>
    rw [coeff_succ_X_mul]
    have hd : d⁄dX ℤ (F ^ (L+1)) = C (2 * ((L+1 : ℕ) : ℤ)) * (F ^ L * H ^ 2) := by
      rw [Derivation.leibniz_pow, dF, Nat.add_sub_cancel, map_mul, map_natCast, map_ofNat]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    have hc := congrArg (coeff m) hd
    rw [coeff_derivative, coeff_C_mul] at hc
    have : (N : ℤ) = ((L+1 : ℕ) : ℤ) - ((m:ℤ) + 1) := by
      have : N + (m+1) = L+1 := by omega
      have := congrArg (fun t : ℕ => (t:ℤ)) this
      push_cast at this ⊢; omega
    rw [this]
    linear_combination hc

lemma u_eq (m N : ℕ) (h : 1 ≤ m + N) : (u m N : ℤ) = Phi m N := by
  unfold u
  rw [Int.natCast_ediv, Nat.cast_mul, ← Phi_mul m N h]
  exact Int.mul_ediv_cancel_left _ (by omega)

lemma u_rec (j n : ℕ) (hn : 1 ≤ n) :
    (u (j+1) n : ℤ) = u (j+1) (n-1) + u j n + u j (n+1) := by
  rw [u_eq _ _ (by omega), u_eq _ _ (by omega), u_eq _ _ (by omega), u_eq _ _ (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  unfold Phi
  have e1 : j + 1 + (d+1) - 1 = (j + d) + 1 := by omega
  have e2 : j + 1 + (d+1-1) - 1 = j + d := by omega
  have e3 : j + (d+1) - 1 = j + d := by omega
  have e4 : j + (d+1+1) - 1 = (j + d) + 1 := by omega
  rw [e1, e2, e3, e4]
  have : F ^ (j+d+1) * G = F ^ (j+d) * G + X * (F ^ (j+d) * G) + X * (F ^ (j+d+1) * G) := by
    rw [pow_succ]
    linear_combination (F ^ (j+d) * G) * F_rec
  conv_lhs => rw [this]
  rw [map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul]

def M (n k : ℕ) : ℤ :=
  if k = 0 then 1 else ((n+2*k-1).choose k : ℤ) - ((n+2*k-1).choose (k-1) : ℤ)

lemma M_zero (k : ℕ) : M 0 (k+1) = 0 := by
  unfold M
  rw [if_neg (by omega)]
  have e : 0 + 2*(k+1) - 1 = k + (k+1) := by omega
  rw [e, Nat.add_sub_cancel, Nat.choose_symm_add]
  ring

lemma M_rec (n k : ℕ) (hn : 1 ≤ n) : M n (k+1) = M (n-1) (k+1) + M (n+1) k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  cases k with
  | zero =>
    simp [M]
    push_cast; ring
  | succ k =>
    unfold M
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have e1 : d+1 + 2*(k+1+1) - 1 = (d+2*k+3)+1 := by omega
    have e2 : d+1-1 + 2*(k+1+1) - 1 = d+2*k+3 := by omega
    have e3 : d+1+1 + 2*(k+1) - 1 = d+2*k+3 := by omega
    rw [e1, e2, e3]
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ' (d+2*k+3) (k+1), Nat.choose_succ_succ' (d+2*k+3) k]
    push_cast; ring

def V (j n : ℕ) : ℤ := ∑ k ∈ range (j+1), M n k * ((n+j+k-1).choose (j-k) : ℤ)

lemma V_zero (j : ℕ) : V (j+1) 0 = 0 := by
  unfold V
  refine Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | zero =>
    have : (0+(j+1)+0-1).choose (j+1-0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]; simp
  | succ k => rw [M_zero]; ring

lemma V_rec (j n : ℕ) (hn : 1 ≤ n) : V (j+1) n = V (j+1) (n-1) + V j n + V j (n+1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have key : V (j+1) (d+1) =
      (∑ k ∈ range (j+2), M (d+1) k * ((d+j+k).choose (j+1-k) : ℤ)) + V j (d+1) := by
    unfold V
    have h2 : (∑ k ∈ range (j+1), M (d+1) k * (((d+1)+j+k-1).choose (j-k) : ℤ))
        = ∑ k ∈ range (j+2), M (d+1) k * (if k ≤ j then (((d+j+k)).choose (j-k) : ℤ) else 0) := by
      rw [Finset.sum_range_succ _ (j+1), if_neg (by omega), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≤ j := by simpa [Nat.lt_succ_iff] using hk
      rw [if_pos this]
      congr 3; omega
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j+1 := by simpa [Nat.lt_succ_iff] using hk
    rw [← mul_add]
    congr 1
    have e : d+1+(j+1)+k-1 = (d+j+k)+1 := by omega
    rw [e]
    split_ifs with h
    · have e2 : j+1-k = (j-k)+1 := by omega
      rw [e2, Nat.choose_succ_succ']; push_cast; ring
    · have e2 : j+1-k = 0 := by omega
      simp [e2]
  have key2 : (∑ k ∈ range (j+2), M (d+1) k * ((d+j+k).choose (j+1-k) : ℤ))
      = V (j+1) d + V j (d+2) := by
    unfold V
    rw [Finset.sum_range_succ' _ (j+1), Finset.sum_range_succ' _ (j+1)]
    have : ∀ k ∈ range (j+1), M (d+1) (k+1) * ((d+j+(k+1)).choose (j+1-(k+1)) : ℤ)
        = M d (k+1) * ((d+(j+1)+(k+1)-1).choose (j+1-(k+1)) : ℤ)
          + M (d+2) k * ((d+2+j+k-1).choose (j-k) : ℤ) := by
      intro k _
      rw [M_rec (d+1) k (by omega), Nat.add_sub_cancel]
      have a1 : d+(j+1)+(k+1)-1 = d+j+(k+1) := by omega
      have a2 : d+2+j+k-1 = d+j+(k+1) := by omega
      have a3 : j+1-(k+1) = j-k := by omega
      rw [a1, a2, a3]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    have z : M (d+1) 0 * ((d+j+0).choose (j+1-0) : ℤ)
        = M d 0 * ((d+(j+1)+0-1).choose (j+1-0) : ℤ) := by
      have : d+(j+1)+0-1 = d+j+0 := by omega
      rw [this]; simp [M]
    rw [z]; ring
  rw [key, key2]; ring

lemma u_V (j : ℕ) : ∀ n, 1 ≤ n → (u j n : ℤ) = V j n := by
  induction j with
  | zero =>
    intro n hn
    have : u 0 n = 1 := by
      unfold u cf
      simp [Nat.div_self (show 0 < n by omega)]
    simp [this, V, M]
  | succ j ih =>
    intro n
    induction n with
    | zero => omega
    | succ n ihn =>
      intro _
      rw [u_rec j (n+1) (by omega), V_rec j (n+1) (by omega), Nat.add_sub_cancel,
        ih (n+1) (by omega), ih (n+1+1) (by omega)]
      have : (u (j+1) n : ℤ) = V (j+1) n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; rw [V_zero]; simp [u]
        · exact ihn h
      rw [this]

lemma vander (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    ∑ j ∈ Icc 1 n, (-1 : ℤ) ^ (n - j) * ((n - 1).choose (n - j) : ℤ)
        * (if k ≤ j then ((n+j+k-1).choose (j-k) : ℤ) else 0)
      = ((n+k).choose (2*k) : ℤ) := by
  have h1 : (1 - X : PowerSeries ℤ) ^ (n-1) * H ^ (n+2*k) = H ^ (2*k+1) := by
    have e : n + 2*k = (n-1) + (2*k+1) := by omega
    rw [e, pow_add, ← mul_assoc, ← mul_pow, mul_comm (1 - X : PowerSeries ℤ), hH, one_pow, one_mul]
  have h2 := congrArg (coeff (n-k)) h1
  have r : coeff (n-k) (H ^ (2*k+1)) = ((n+k).choose (2*k) : ℤ) := by
    unfold H
    rw [mk_one_pow_eq_mk_choose_add, coeff_mk]
    congr 2; omega
  have c1 : ∀ i, coeff i ((1 - X : PowerSeries ℤ) ^ (n-1)) = (-1)^i * ((n-1).choose i : ℤ) := by
    intro i
    have : (1 - X : PowerSeries ℤ) ^ (n-1) = rescale (-1 : ℤ) ((((1 + Polynomial.X) ^ (n-1) : Polynomial ℤ)) : PowerSeries ℤ) := by
      push_cast
      rw [map_pow, map_add, map_one, rescale_X, map_neg, map_one]
      ring
    rw [this, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  rw [r, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  rw [← h2]

  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi h0
    simp only [mem_range] at hi
    rw [mem_Icc]
    refine ⟨?_, by omega⟩
    by_contra hc
    apply h0
    have : i = n := by omega
    rw [c1, this, Nat.choose_eq_zero_of_lt (show n - 1 < n by omega)]
    simp
  · intro i hi _ i' hi' _ he
    simp only [mem_range] at hi hi'
    omega
  · intro j hj h0
    rw [mem_Icc] at hj
    have hkj : k ≤ j := by
      by_contra hc
      apply h0
      rw [if_neg hc, mul_zero]
    refine ⟨n - j, by simp only [mem_range]; omega, ?_, by omega⟩
    intro hz
    apply h0
    rw [if_pos hkj]
    rw [c1] at hz
    unfold H at hz
    have e : n + 2*k = (n+2*k-1) + 1 := by omega
    rw [e, mk_one_pow_eq_mk_choose_add, coeff_mk] at hz
    have : (n+2*k-1 + (n-k-(n-j))).choose (n+2*k-1) = (n+j+k-1).choose (j-k) := by
      have e1 : n-k-(n-j) = j-k := by omega
      have e2 : n+j+k-1 = (n+2*k-1) + (j-k) := by omega
      rw [e1, e2, Nat.choose_symm_add]
    rw [this] at hz
    exact hz
  · intro i hi h0
    simp only [mem_range] at hi
    have hin : i ≤ n - 1 := by
      by_contra hc
      apply h0
      rw [c1, Nat.choose_eq_zero_of_lt (show n - 1 < i by omega)]
      simp
    have e0 : n - (n - i) = i := by omega
    rw [c1, e0, if_pos (show k ≤ n - i by omega)]
    unfold H
    have e : n + 2*k = (n+2*k-1) + 1 := by omega
    conv_lhs => rw [e, mk_one_pow_eq_mk_choose_add, coeff_mk]
    have e1 : n-k-i = n-i-k := by omega
    have e2 : n+(n-i)+k-1 = (n+2*k-1) + (n-i-k) := by omega
    rw [e1, e2, Nat.choose_symm_add]

def t (n k : ℕ) : ℕ := n.choose k * (n+2*k-1).choose (2*k)

lemma M_t (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    M n k * ((n+k).choose (2*k) : ℤ) = (t n k : ℤ) := by
  unfold t M
  cases k with
  | zero => simp
  | succ i =>
    rw [if_neg (by omega), Nat.add_sub_cancel]
    set m := n+2*(i+1)-1 with hm
    have h1 := Nat.choose_succ_right_eq m i
    have e1 : m - i = n + (i+1) := by omega
    rw [e1] at h1
    have h1' : (m.choose (i+1) : ℤ) * (i+1) = (m.choose i : ℤ) * (n + (i+1)) := by exact_mod_cast h1
    have h2 : ((i:ℤ)+1) * ((m.choose (i+1) : ℤ) - m.choose i) = n * m.choose i := by
      linear_combination h1'
    have h3 : (m.choose i : ℚ) * n * ((n+(i+1)).choose (2*(i+1)))
        = (i+1) * (n.choose (i+1)) * (m.choose (2*(i+1))) := by
      have a1 : i ≤ m := by omega
      have a2 : 2*(i+1) ≤ n+(i+1) := by omega
      have a3 : 2*(i+1) ≤ m := by omega
      rw [Nat.cast_choose ℚ a1, Nat.cast_choose ℚ a2, Nat.cast_choose ℚ hk, Nat.cast_choose ℚ a3]
      have b1 : m - i = n+(i+1) := e1
      have b2 : n+(i+1) - 2*(i+1) = n - (i+1) := by omega
      have b3 : m - 2*(i+1) = n - 1 := by omega
      rw [b1, b2, b3]
      have f1 : (n.factorial : ℚ) = n * (n-1).factorial := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
      have f2 : ((i+1).factorial : ℚ) = (i+1) * i.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [f1, f2]
      have : ∀ x : ℕ, (x.factorial : ℚ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
      have := this i
      have := ‹∀ x : ℕ, (x.factorial : ℚ) ≠ 0› (n-1)
      have := ‹∀ x : ℕ, (x.factorial : ℚ) ≠ 0› (n-(i+1))
      have := ‹∀ x : ℕ, (x.factorial : ℚ) ≠ 0› (2*(i+1))
      have := ‹∀ x : ℕ, (x.factorial : ℚ) ≠ 0› (n+(i+1))
      have : (i:ℚ)+1 ≠ 0 := by positivity
      field_simp
    have h3' : (m.choose i : ℤ) * n * ((n+(i+1)).choose (2*(i+1)))
        = (i+1) * (n.choose (i+1)) * (m.choose (2*(i+1))) := by exact_mod_cast h3
    have hne : (i:ℤ)+1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    push_cast
    linear_combination ((n+(i+1)).choose (2*(i+1)) : ℤ) * h2 + h3'

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = ∑ k ∈ range (n+1), (t n k : ℤ) := by
  unfold a
  rw [if_neg (by omega)]
  have : ∀ j ∈ Icc 1 n, (-1 : ℤ) ^ (n - j) * ((n - 1).choose (n - j) : ℤ) * (u j n : ℤ)
      = ∑ k ∈ range (n+1), M n k * ((-1 : ℤ) ^ (n - j) * ((n - 1).choose (n - j) : ℤ)
        * (if k ≤ j then ((n+j+k-1).choose (j-k) : ℤ) else 0)) := by
    intro j hj
    rw [mem_Icc] at hj
    rw [u_V j n hn]
    unfold V
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (range_mono (show j+1 ≤ n+1 by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≤ j := by simpa [Nat.lt_succ_iff] using hk
      rw [if_pos this]; ring
    · intro k _ hk
      have : ¬ k ≤ j := by simpa [Nat.lt_succ_iff] using hk
      rw [if_neg this]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  rw [← Finset.mul_sum, vander n k hn hk', M_t n k hn hk']

def W (p n : ℕ) : ℕ := ∏ q ∈ range n, ∏ i ∈ Ico 1 p, (p*q+i)
def E (p c b : ℕ) : ℕ := ∏ q ∈ range b, ∏ i ∈ Ico 1 p, (c + (p*q+i))

lemma fact_W (p n : ℕ) (hp : 1 ≤ p) : (p*n).factorial = p^n * n.factorial * W p n := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
    have h1 : (p*(n+1)).factorial = (p*n).factorial * (p*n+1).ascFactorial p := by
      rw [Nat.factorial_mul_ascFactorial]; ring_nf
    have h2 : (p*n+1).ascFactorial p = (∏ i ∈ Ico 1 p, (p*n+i)) * (p*(n+1)) := by
      rw [Nat.ascFactorial_eq_prod_range, Finset.prod_Ico_eq_prod_range]
      obtain ⟨q, rfl⟩ : ∃ q, p = q+1 := ⟨p-1, by omega⟩
      rw [Finset.prod_range_succ, Nat.add_sub_cancel]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by ring
      · ring
    rw [h1, h2, ih]
    unfold W
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    ring

lemma choose_W (p a b : ℕ) (hp : 1 ≤ p) (hb : b ≤ a) :
    (p*a).choose (p*b) * W p b = a.choose b * E p (p*(a-b)) b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by omega⟩
  rw [Nat.add_sub_cancel]
  have hW : W p (c+b) = W p c * E p (p*c) b := by
    unfold W E
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun i _ => by ring
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hb)
  have h2 := Nat.choose_mul_factorial_mul_factorial hb
  have e : p*(c+b) - p*b = p*c := by rw [Nat.mul_add, Nat.add_sub_cancel]
  rw [e, fact_W p b hp, fact_W p c hp, fact_W p (c+b) hp, hW] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← h2, pow_add] at h1
  have pos : 0 < p^b * p^c * b.factorial * c.factorial * W p c := by
    have : 0 < W p c := by
      unfold W
      refine Finset.prod_pos fun q _ => Finset.prod_pos fun i hi => ?_
      rw [mem_Ico] at hi; omega
    have : 0 < p^b := pow_pos (by omega) _
    have : 0 < p^c := pow_pos (by omega) _
    have := b.factorial_pos
    have := c.factorial_pos
    positivity
  apply Nat.eq_of_mul_eq_mul_left pos
  linear_combination h1

lemma coprime_W (p n : ℕ) (hp : p.Prime) : (W p n).Coprime p := by
  unfold W
  refine Nat.Coprime.prod_left fun q _ => Nat.Coprime.prod_left fun i hi => ?_
  rw [mem_Ico] at hi
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have : p ∣ i := (Nat.dvd_add_right (dvd_mul_right p q)).mp h
  have := Nat.le_of_dvd (by omega) this
  omega

lemma prod_sq {R ι : Type*} [CommRing R] [DecidableEq ι] (c : R) (hc : c*c = 0) (y : ι → R) (s : Finset ι) :
    ∏ x ∈ s, (1 + c * y x) = 1 + c * ∑ x ∈ s, y x := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, sum_insert hx, ih]
    linear_combination (y x * ∑ z ∈ s, y z) * hc

lemma E_W (p a b s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : p^s ∣ a) (hb : p^s ∣ b) (hab : b ≤ a) :
    (E p (p*(a-b)) b : ZMod (p^(2*s+2))) = (W p b : ZMod (p^(2*s+2))) := by
  set m := p^(2*s+2) with hm
  set c : ZMod m := ((p*(a-b) : ℕ) : ZMod m) with hc
  let P := range b ×ˢ Ico 1 p
  let f : ℕ × ℕ → ZMod m := fun x => ((p*x.1+x.2 : ℕ) : ZMod m)
  let y : ℕ × ℕ → ZMod m := fun x => (f x)⁻¹
  have hunit : ∀ x ∈ P, f x * y x = 1 := by
    intro x hx
    simp only [P, mem_product, mem_Ico] at hx
    apply ZMod.coe_mul_inv_eq_one
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have : p ∣ x.2 := (Nat.dvd_add_right (dvd_mul_right p x.1)).mp h
    have := Nat.le_of_dvd (by omega) this
    omega
  have hz : ∀ z : ℕ, p^(s+1) ∣ z → ∀ w : ℕ, p^(s+1) ∣ w → ((z : ZMod m) * (w : ZMod m)) = 0 := by
    intro z hz w hw
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    have : m = p^(s+1) * p^(s+1) := by rw [hm, ← pow_add]; congr 1; omega
    rw [this]; exact mul_dvd_mul hz hw
  have d1 : p^(s+1) ∣ p*(a-b) := by
    rw [pow_succ']; exact mul_dvd_mul_left _ (Nat.dvd_sub ha hb)
  have d2 : p^(s+1) ∣ p*b := by
    rw [pow_succ']; exact mul_dvd_mul_left _ hb
  have hcc : c*c = 0 := hz _ d1 _ d1
  have hcpb : c * ((p*b : ℕ) : ZMod m) = 0 := hz _ d1 _ d2
  have hW : (W p b : ZMod m) = ∏ x ∈ P, f x := by
    unfold W; simp only [P, f, Finset.prod_product, Nat.cast_prod]
  have hE : (E p (p*(a-b)) b : ZMod m) = ∏ x ∈ P, (c + f x) := by
    unfold E; simp only [P, f, c, Finset.prod_product, Nat.cast_prod, Nat.cast_add]
  have hE2 : ∏ x ∈ P, (c + f x) = (∏ x ∈ P, f x) * ∏ x ∈ P, (1 + c * y x) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    linear_combination (-c) * hunit x hx
  let σ : ℕ × ℕ → ℕ × ℕ := fun x => (b-1-x.1, p - x.2)
  have hσ : ∀ x ∈ P, σ x ∈ P := by
    intro x hx
    simp only [P, σ, mem_product, mem_range, mem_Ico] at hx ⊢
    omega
  have hσσ : ∀ x ∈ P, σ (σ x) = x := by
    intro x hx
    simp only [P, mem_product, mem_range, mem_Ico] at hx
    simp only [σ]
    ext <;> simp <;> omega
  have hsum : ∑ x ∈ P, y x = ∑ x ∈ P, y (σ x) :=
    Finset.sum_nbij' σ σ hσ hσ hσσ hσσ (fun x hx => by rw [hσσ x hx])
  have hpair : ∀ x ∈ P, c * (y x + y (σ x)) = 0 := by
    intro x hx
    have h1 := hunit x hx
    have h2 := hunit _ (hσ x hx)
    have h3 : f x + f (σ x) = ((p*b : ℕ) : ZMod m) := by
      simp only [f, σ]
      rw [← Nat.cast_add]
      congr 1
      simp only [P, mem_product, mem_range, mem_Ico] at hx
      obtain ⟨q, i⟩ := x
      simp only at hx ⊢
      obtain ⟨r, hr⟩ : ∃ r, b = q + 1 + r := ⟨b - q - 1, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, p = i + w := ⟨p - i, by omega⟩
      have e1 : b - 1 - q = r := by omega
      have e2 : p - i = w := by omega
      rw [e1, e2, hr, hw]; ring
    have : y x + y (σ x) = (f x + f (σ x)) * (y x * y (σ x)) := by
      linear_combination (-(y (σ x))) * h1 - (y x) * h2
    rw [this, h3, ← mul_assoc, hcpb, zero_mul]
  have h2s : (2 : ZMod m) * (c * ∑ x ∈ P, y x) = 0 := by
    have : c * ∑ x ∈ P, (y x + y (σ x)) = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero hpair
    rw [Finset.sum_add_distrib, ← hsum] at this
    linear_combination this
  have h2u : IsUnit (2 : ZMod m) := by
    have : IsUnit ((2:ℕ) : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    simpa using this
  have h0 : c * ∑ x ∈ P, y x = 0 := (h2u.mul_right_eq_zero).mp h2s
  rw [hE, hE2, hW, prod_sq c hcc, h0, add_zero, mul_one]

lemma dvd_part (p e v q B n C : ℕ) (hp : p.Prime) (hq : ¬ p ∣ q) (hn : p^e ∣ n)
    (h : (p^v * q) * B = n * C) : p^(e - v) ∣ B := by
  rcases le_or_gt e v with hev | hev
  · simp [Nat.sub_eq_zero_of_le hev]
  have h1 : p^e ∣ p^v * (q * B) := by
    rw [← mul_assoc, h]; exact dvd_mul_of_dvd_left hn _
  have e1 : p^e = p^v * p^(e-v) := by rw [← pow_add]; congr 1; omega
  rw [e1] at h1
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) h1
  exact (Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).mpr hq)).dvd_of_dvd_mul_left h2

lemma choose_a (n j : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) : j * n.choose j = n * (n-1).choose (j-1) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a+1 := ⟨n-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b+1 := ⟨j-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, mul_comm]

lemma choose_b (n j : ℕ) (hj : 1 ≤ j) :
    (2*j) * (n+2*j-1).choose (2*j) = n * (n+2*j-1).choose (2*j-1) := by
  have h := Nat.choose_succ_right_eq (n+2*j-1) (2*j-1)
  have e1 : 2*j-1+1 = 2*j := by omega
  have e2 : n+2*j-1-(2*j-1) = n := by omega
  rw [e1, e2] at h
  rw [mul_comm, h, mul_comm]

lemma t_nondvd (p n k j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hpn : p^k ∣ n) (hj : ¬ p ∣ j) :
    p^(2*k) ∣ t n j := by
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact absurd (h ▸ dvd_zero p) hj
    · exact h
  have h2j : ¬ p ∣ 2*j := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hj h
  have A := dvd_part p k 0 j _ n _ hp hj hpn (by rw [pow_zero, one_mul]; exact choose_a n j hj1 hn)
  have B := dvd_part p k 0 (2*j) _ n _ hp h2j hpn (by rw [pow_zero, one_mul]; exact choose_b n j hj1)
  rw [Nat.sub_zero] at A B
  unfold t
  rw [two_mul k, pow_add]
  exact mul_dvd_mul A B

lemma t_dvd (p n k i : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hpn : p^(k-1) ∣ n) (hi : i ≤ n) :
    (t (p*n) (p*i) : ℤ) ≡ (t n i : ℤ) [ZMOD (p:ℤ)^(2*k)] := by
  rcases Nat.eq_zero_or_pos i with h0 | hi1
  · subst h0; simp [t]
  obtain ⟨v, q, hq, hiq⟩ : ∃ v q, ¬ p ∣ q ∧ i = p^v * q := by
    obtain ⟨v, q, hq, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i) (by omega) p hp.ne_one
    exact ⟨v, q, hq, h⟩
  set s := min v (k-1) with hs
  have hsi : p^s ∣ i := by
    rw [hiq]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left _ _)) _
  have hsn : p^s ∣ n := (pow_dvd_pow _ (min_le_right _ _)).trans hpn
  have ht : p^(2*(k-1-s)) ∣ t n i := by
    have es : k-1-s = k-1-v := by omega
    have h2q : ¬ p ∣ 2*q := by
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact hq h
    have A := dvd_part p (k-1) v q (n.choose i) n ((n-1).choose (i-1)) hp hq hpn
      (by rw [← hiq]; exact choose_a n i hi1 hn)
    have B := dvd_part p (k-1) v (2*q) ((n+2*i-1).choose (2*i)) n ((n+2*i-1).choose (2*i-1)) hp h2q hpn
      (by
        have : p^v * (2*q) = 2*i := by rw [hiq]; ring
        rw [this]; exact choose_b n i hi1)
    unfold t
    rw [es, two_mul, pow_add]
    exact mul_dvd_mul A B

  have c1 := choose_W p n i hp.pos hi
  have c2 := choose_W p (n+2*i) (2*i) hp.pos (by omega)
  have e0 : n+2*i - 2*i = n := by omega
  rw [e0] at c2
  have sym : ∀ N j : ℕ, 1 ≤ N → (N+2*j) * (N+2*j-1).choose (2*j) = N * (N+2*j).choose (2*j) := by
    intro N j hN
    have h := Nat.choose_mul_succ_eq (N+2*j-1) (2*j)
    have a1 : N+2*j-1+1 = N+2*j := by omega
    have a2 : N+2*j - 2*j = N := by omega
    rw [a1, a2] at h
    rw [mul_comm, h, mul_comm]
  have s1 := sym n i hn
  have s2 := sym (p*n) (p*i) (Nat.mul_pos hp.pos hn)
  have a3 : p*n + 2*(p*i) = p*(n+2*i) := by ring
  have a4 : 2*(p*i) = p*(2*i) := by ring
  have key : t (p*n) (p*i) * (W p i * W p (2*i))
      = t n i * (E p (p*(n-i)) i * E p (p*n) (2*i)) := by
    have s2' : (n+2*i) * (p*n + 2*(p*i) - 1).choose (2*(p*i)) = n * (p*(n+2*i)).choose (p*(2*i)) := by
      rw [a3, a4] at s2
      rw [a3, a4]
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      linear_combination s2
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n+2*i by omega)
    unfold t
    calc (n+2*i) * ((p*n).choose (p*i) * (p*n+2*(p*i)-1).choose (2*(p*i)) * (W p i * W p (2*i)))
        = ((p*n).choose (p*i) * W p i) * ((n+2*i) * (p*n+2*(p*i)-1).choose (2*(p*i))) * W p (2*i) := by ring
      _ = (n.choose i * E p (p*(n-i)) i) * n * ((p*(n+2*i)).choose (p*(2*i)) * W p (2*i)) := by
          rw [s2', c1]; ring
      _ = (n.choose i * E p (p*(n-i)) i) * (n * (n+2*i).choose (2*i)) * E p (p*n) (2*i) := by
          rw [c2]; ring
      _ = _ := by rw [← s1]; ring

  have g1 := E_W p n i s hp hp2 hsn hsi hi
  have g2 := E_W p (n+2*i) (2*i) s hp hp2 (dvd_add hsn (dvd_mul_of_dvd_right hsi _))
    (dvd_mul_of_dvd_right hsi _) (by omega)
  rw [e0] at g2
  have g : E p (p*(n-i)) i * E p (p*n) (2*i) ≡ W p i * W p (2*i) [MOD p^(2*s+2)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, g1, g2]
  have gz := Nat.modEq_iff_dvd.mp g
  have hdiv : (p:ℤ)^(2*k) ∣ ((t n i : ℤ) - t (p*n) (p*i)) * ((W p i * W p (2*i) : ℕ) : ℤ) := by
    have keyz : (t (p*n) (p*i) : ℤ) * ((W p i * W p (2*i) : ℕ):ℤ)
        = (t n i : ℤ) * ((E p (p*(n-i)) i * E p (p*n) (2*i) : ℕ) : ℤ) := by exact_mod_cast key
    have : ((t n i : ℤ) - t (p*n) (p*i)) * ((W p i * W p (2*i) : ℕ) : ℤ)
        = (t n i : ℤ) * (((W p i * W p (2*i) : ℕ) : ℤ) - ((E p (p*(n-i)) i * E p (p*n) (2*i) : ℕ) : ℤ)) := by
      linear_combination -keyz
    rw [this]
    have ek : 2*k = 2*(k-1-s) + (2*s+2) := by omega
    rw [ek, pow_add]
    refine mul_dvd_mul ?_ ?_
    · exact_mod_cast ht
    · exact_mod_cast gz
  have cop : IsCoprime ((p:ℤ)^(2*k)) ((W p i * W p (2*i) : ℕ) : ℤ) := by
    have : Nat.Coprime (p^(2*k)) (W p i * W p (2*i)) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (coprime_W p i hp).symm (coprime_W p (2*i) hp).symm)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  rw [Int.modEq_iff_dvd]
  exact cop.dvd_of_dvd_mul_right hdiv

end Sol

open Sol in
public theorem solution : type_of% @_root_.OeisA333473.a_super := by
  intro p n k hp hp5 hn hk
  have hp2 : p ≠ 2 := by omega
  set N := n * p^(k-1) with hN
  have hNpos : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos _)
  have e : n * p^k = p * N := by
    have : p^k = p * p^(k-1) := by rw [← pow_succ']; congr 1; omega
    rw [hN, this]; ring
  rw [e, a_eq _ (Nat.mul_pos hp.pos hNpos), a_eq _ hNpos]
  rw [← Finset.sum_filter_add_sum_filter_not (range (p*N+1)) (fun j => p ∣ j)]
  have h1 : ∑ j ∈ (range (p*N+1)).filter (fun j => p ∣ j), (t (p*N) j : ℤ)
      = ∑ i ∈ range (N+1), (t (p*N) (p*i) : ℤ) := by
    have : (range (p*N+1)).filter (fun j => p ∣ j) = (range (N+1)).image (fun i => p*i) := by
      ext j
      simp only [mem_filter, mem_range, mem_image, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hj, i, rfl⟩
        exact ⟨i, Nat.le_of_mul_le_mul_left hj hp.pos, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Nat.mul_le_mul_left _ hi, dvd_mul_right _ _⟩
    rw [this, Finset.sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [h1]
  have hpN : p^k ∣ p*N := by
    rw [← e]; exact dvd_mul_left _ _
  have h2 : ∑ j ∈ (range (p*N+1)).filter (fun j => ¬ p ∣ j), (t (p*N) j : ℤ) ≡ 0 [ZMOD (p:ℤ)^(2*k)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj => ?_
    rw [mem_filter] at hj
    exact_mod_cast t_nondvd p (p*N) k j hp hp2 (Nat.mul_pos hp.pos hNpos) hpN hj.2
  have h3 : ∑ i ∈ range (N+1), (t (p*N) (p*i) : ℤ) ≡ ∑ i ∈ range (N+1), (t N i : ℤ) [ZMOD (p:ℤ)^(2*k)] := by
    refine Int.ModEq.sum fun i hi => ?_
    have : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
    exact t_dvd p N k i hp hp2 hNpos hk (dvd_mul_left _ _) this
  simpa using h3.add h2
