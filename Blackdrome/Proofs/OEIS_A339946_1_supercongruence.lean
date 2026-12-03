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
import Blackdrome.Statements.OEIS_A339946_1

open Finset PowerSeries OeisA339946

namespace Sol

noncomputable section

def t (k i : ℕ) : ℤ :=
  if k = 0 then (if i = 0 then 1 else 0)
  else if k ≤ i then (-1) ^ (i - k) * ((i - 1).choose (i - k) : ℤ) else 0

lemma t_rec (k i : ℕ) : t (k+1) (i+1) + t (k+1) i = t k i := by
  unfold t
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 : (1:ℕ) ≤ i := hi
      have e : i = (i-1)+1 := by omega
      simp [h1, hi.ne']
      rw [e]; simp [pow_succ]
  · have hk0 : k ≠ 0 := hk.ne'
    simp only [Nat.succ_ne_zero, if_false, hk0, Nat.add_le_add_iff_right, Nat.add_sub_add_right,
      Nat.add_sub_cancel]
    by_cases h1 : k + 1 ≤ i
    · have h2 : k ≤ i := by omega
      rw [if_pos h2, if_pos h1, if_pos h2]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have e1 : k + 1 + d - k = d + 1 := by omega
      have e2 : k + 1 + d - (k+1) = d := by omega
      have e3 : k + 1 + d - 1 = k + d := by omega
      rw [e1, e2, e3, show k+1+d = (k+d)+1 by omega, Nat.choose_succ_succ']
      push_cast; ring
    · rw [if_neg h1, add_zero]
      by_cases h2 : k ≤ i
      · have : i = k := by omega
        subst this
        simp
      · simp [h2]

def T (k : ℕ) : PowerSeries ℤ := PowerSeries.mk (t k)

lemma T_step (k : ℕ) : (1 + X) * T (k+1) = X * T k := by
  ext i
  rw [add_mul, one_mul, map_add]
  cases i with
  | zero => simp [T, t]
  | succ i =>
    simp only [coeff_succ_X_mul, T, coeff_mk]
    exact t_rec k i

lemma T_pow (k : ℕ) : (1 + X) ^ k * T k = X ^ k := by
  induction k with
  | zero =>
    ext i; simp [T, t, coeff_one]
  | succ k ih =>
    rw [pow_succ, mul_assoc, T_step, mul_left_comm, ih, pow_succ']

lemma alt (j : ℕ) : ∀ N M : ℕ, j ≤ M →
    ∑ k ∈ range (j+1), (-1:ℤ)^k * (j.choose k : ℤ) * ((N+k).choose M : ℤ)
      = (-1)^j * (N.choose (M-j) : ℤ) := by
  induction j with
  | zero => intro N M _; simp
  | succ j ih =>
    intro N M h
    have key : ∑ k ∈ range (j+1+1), (-1:ℤ)^k * ((j+1).choose k : ℤ) * ((N+k).choose M : ℤ)
        = ∑ k ∈ range (j+1), (-1:ℤ)^k * (j.choose k : ℤ) * ((N+k).choose M : ℤ)
          - ∑ k ∈ range (j+1), (-1:ℤ)^k * (j.choose k : ℤ) * ((N+1+k).choose M : ℤ) := by
      have := Finset.sum_choose_succ_mul (R := ℤ)
        (fun k _ => (-1:ℤ)^k * ((N+k).choose M : ℤ)) j
      have e1 : ∑ k ∈ range (j+1+1), (-1:ℤ)^k * ((j+1).choose k : ℤ) * ((N+k).choose M : ℤ)
          = ∑ k ∈ range (j+2), ((j+1).choose k : ℤ) * ((-1:ℤ)^k * ((N+k).choose M : ℤ)) :=
        sum_congr rfl (fun _ _ => by ring)
      rw [e1, this, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1
      · exact sum_congr rfl (fun _ _ => by ring)
      · refine sum_congr rfl (fun k _ => ?_)
        rw [show N+(k+1) = N+1+k by omega, pow_succ]; ring
    rw [key, ih N M (by omega), ih (N+1) M (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, M - j = d + 1 := ⟨M - j - 1, by omega⟩
    rw [hd, show M - (j+1) = d by omega, Nat.choose_succ_succ', pow_succ]
    push_cast; ring

def q (N i : ℕ) : ℤ := (-1)^i * (N.choose i : ℤ)^2

def F (N : ℕ) : PowerSeries ℤ := PowerSeries.mk (pc N)

lemma F_sum (N : ℕ) : F N = ∑ k ∈ range (N+1),
    C ((N.choose k : ℤ) * ((N+k).choose k : ℤ) * (-1)^k) * T k := by
  ext i
  simp only [F, coeff_mk, map_sum, coeff_C_mul, T]
  unfold pc
  split_ifs with hi
  · subst hi
    rw [sum_eq_single 0]
    · simp [t]
    · intro k _ hk
      simp [t, hk]
    · simp
  · symm
    rw [← sum_subset (s₁ := Icc 1 (min N i))]
    · refine sum_congr rfl (fun k hk => ?_)
      rw [mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have hki : k ≤ i := by omega
      have : (-1:ℤ)^i = (-1)^k * (-1)^(i-k) := by rw [← pow_add]; congr 1; omega
      simp only [t, if_neg hk0, if_pos hki]
      rw [this]; ring
    · intro k hk
      rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro k hk hk'
      rw [mem_range] at hk; rw [mem_Icc] at hk'
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · simp [t, hi]
      · have : ¬ k ≤ i := by omega
        simp [t, h0.ne', this]

lemma F_mul (N : ℕ) : F N * (1+X)^N = PowerSeries.mk (q N) := by
  have h1 : F N * (1+X)^N = ∑ k ∈ range (N+1),
      C ((N.choose k : ℤ) * ((N+k).choose k : ℤ) * (-1)^k) * (X^k * (1+X)^(N-k)) := by
    rw [F_sum, sum_mul]
    refine sum_congr rfl (fun k hk => ?_)
    rw [mem_range] at hk
    have : (1+X : PowerSeries ℤ)^N = (1+X)^k * (1+X)^(N-k) := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← T_pow k]; ring
  rw [h1]
  ext j
  have hc : ∀ k, coeff j (X^k * (1+X : PowerSeries ℤ)^(N-k))
      = if k ≤ j then (((N-k).choose (j-k) : ℕ) : ℤ) else 0 := by
    intro k
    rw [coeff_X_pow_mul']
    split_ifs
    · have : (1+X : PowerSeries ℤ)^(N-k) = (((1 + Polynomial.X)^(N-k) : Polynomial ℤ) : PowerSeries ℤ) := by
        simp
      rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
    · rfl
  simp only [map_sum, coeff_C_mul, hc, coeff_mk, q]
  by_cases hj : j ≤ N
  · rw [← sum_subset (s₁ := range (j+1))]
    · have : ∀ k ∈ range (j+1), (N.choose k : ℤ) * ((N+k).choose k : ℤ) * (-1)^k *
          (if k ≤ j then (((N-k).choose (j-k) : ℕ) : ℤ) else 0)
          = (N.choose j : ℤ) * ((-1)^k * (j.choose k : ℤ) * ((N+k).choose N : ℤ)) := by
        intro k hk
        rw [mem_range] at hk
        have hkj : k ≤ j := by omega
        rw [if_pos hkj]
        have h2 : (N.choose j : ℤ) * (j.choose k : ℤ) = (N.choose k : ℤ) * ((N-k).choose (j-k) : ℤ) := by
          exact_mod_cast Nat.choose_mul (n := N) hkj
        have h3 : (N+k).choose N = (N+k).choose k := Nat.choose_symm_add
        rw [h3]
        linear_combination (-(((N+k).choose k : ℤ) * (-1)^k)) * h2
      rw [sum_congr rfl this, ← mul_sum, alt j N N hj, Nat.choose_symm hj]
      ring
    · intro k hk
      rw [mem_range] at hk ⊢; omega
    · intro k _ hk
      rw [mem_range] at hk
      rw [if_neg (by omega), mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < j)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    refine sum_eq_zero (fun k hk => ?_)
    rw [mem_range] at hk
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - k < j - k)]; simp
    · simp

def h (N j : ℕ) : ℤ :=
  if j = 0 then 1 else -∑ i ∈ (Icc 1 j).attach, q N i.1 * h N (j - i.1)
termination_by j
decreasing_by
  have := mem_Icc.1 i.2
  omega

lemma h_zero (N : ℕ) : h N 0 = 1 := by rw [h]; simp

lemma h_pos (N j : ℕ) (hj : j ≠ 0) : h N j = -∑ i ∈ Icc 1 j, q N i * h N (j - i) := by
  rw [h, if_neg hj, sum_attach (Icc 1 j) (fun i => q N i * h N (j - i))]

lemma QH (N : ℕ) : PowerSeries.mk (q N) * PowerSeries.mk (h N) = 1 := by
  ext j
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, coeff_one]
  split_ifs with hj
  · subst hj; simp [q, h_zero]
  · rw [sum_range_eq_add_Ico _ (by omega)]
    have : Ico 1 (j+1) = Icc 1 j := by ext; simp
    have q0 : q N 0 = 1 := by simp [q]
    rw [this, q0, one_mul, Nat.sub_zero, h_pos N j hj]; ring

lemma list_spec (N : ℕ) (g : ℕ → ℤ) (g0 : g 0 = 1)
    (gs : ∀ m, 0 < m → g m = -∑ i ∈ Icc 1 m, pc N i * g (m - i)) (L : ℕ) :
    (List.range L).foldl (fun l _ => invStep N l) [1] = (List.range (L+1)).map g := by
  induction L with
  | zero => simp [g0]
  | succ L ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.range_succ (n := L+1), List.map_append]
    unfold invStep
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil]
    congr 2
    rw [gs (L+1) (by omega)]
    congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [mem_Icc] at hi
    have : L+1-i < L+1 := by omega
    simp [List.getD_eq_getElem?_getD, this]

lemma a_eq (N : ℕ) : a N = ∑ J ∈ range (N+1), (N.choose J : ℤ) * h N J := by
  set G : PowerSeries ℤ := (1+X)^N * PowerSeries.mk (h N) with hG
  have FG : F N * G = 1 := by
    rw [hG, ← mul_assoc, F_mul, QH]
  have g0 : coeff 0 G = 1 := by
    have := congrArg (coeff 0) FG
    simpa [coeff_mul, F, pc] using this
  have gs : ∀ m, 0 < m → coeff m G = -∑ i ∈ Icc 1 m, pc N i * coeff (m - i) G := by
    intro m hm
    have := congrArg (coeff m) FG
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one, if_neg hm.ne',
      sum_range_eq_add_Ico _ (by omega)] at this
    have e : Ico 1 (m+1) = Icc 1 m := by ext; simp
    rw [e] at this
    simp only [F, coeff_mk, Nat.sub_zero] at this
    have p0 : pc N 0 = 1 := by simp [pc]
    rw [p0, one_mul] at this
    linarith
  have : a N = coeff N G := by
    unfold a am
    rw [list_spec N (fun m => coeff m G) g0 gs]
    simp [List.getD_eq_getElem?_getD]
  rw [this, hG, mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl (fun J hJ => ?_)
  rw [mem_range] at hJ
  have : (1+X : PowerSeries ℤ)^N = (((1 + Polynomial.X)^N : Polynomial ℤ) : PowerSeries ℤ) := by
    simp
  simp only [coeff_mk]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_symm (by omega)]
  ring

def S (p b : ℕ) : Finset ℕ := (range (p*b)).filter (fun i => ¬ p ∣ i)

lemma prod_split (p b : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ i ∈ range (p*b), f (i+1) = (∏ i ∈ S p b, f i) * ∏ j ∈ range b, f (p*(j+1)) := by
  induction b with
  | zero => simp [S]
  | succ b ih =>
    have hS : ∏ i ∈ S p (b+1), f i = (∏ i ∈ S p b, f i) * ∏ i ∈ range (p-1), f (p*b+i+1) := by
      unfold S
      rw [prod_filter, prod_filter, Nat.mul_succ, prod_range_add]
      congr 1
      conv_lhs => rw [show p = (p-1)+1 by omega]
      rw [prod_range_succ']
      have e : p - 1 + 1 = p := by omega
      simp only [e, add_zero, dvd_mul_right, not_true_eq_false, if_false, mul_one]
      refine prod_congr rfl (fun i hi => ?_)
      rw [mem_range] at hi
      have : ¬ p ∣ p*b+(i+1) := by
        rw [Nat.dvd_add_right (dvd_mul_right p b)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      rw [if_pos this, add_assoc]
    rw [Nat.mul_succ, prod_range_add, ih, hS, prod_range_succ]
    have : ∏ i ∈ range p, f (p*b+i+1) = (∏ i ∈ range (p-1), f (p*b+i+1)) * f (p*(b+1)) := by
      conv_lhs => rw [show p = (p-1)+1 by omega]
      rw [prod_range_succ]
      have e : p - 1 + 1 = p := by omega
      rw [e]; congr 2; rw [Nat.mul_succ]; omega
    rw [this]; ring

lemma choose_id (p b c : ℕ) (hp : 0 < p) :
    (p*(b+c)).choose (p*b) * ∏ i ∈ S p b, i = (b+c).choose b * ∏ i ∈ S p b, (p*c + i) := by
  have asc : ∀ m n : ℕ, ∏ i ∈ range n, (m + (i+1)) = n.factorial * (m+n).choose n := by
    intro m n
    rw [← Nat.ascFactorial_eq_factorial_mul_choose]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, Nat.ascFactorial_succ, mul_comm]
      congr 1; omega
  have A := prod_split p b hp (fun i => p*c + i)
  have B := prod_split p b hp (fun i => i)
  rw [asc] at A
  have B' := asc 0 (p*b)
  simp only [zero_add, Nat.choose_self, mul_one] at B'
  rw [B'] at B
  have A2 : ∏ j ∈ range b, (p*c + p*(j+1)) = p^b * (b.factorial * (c+b).choose b) := by
    rw [← asc c b]
    conv_rhs => rw [show p^b = ∏ _j ∈ range b, p by simp]
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by ring)
  have B2 : ∏ j ∈ range b, (p*(j+1)) = p^b * b.factorial := by
    have fac : ∀ n : ℕ, ∏ j ∈ range n, (j+1) = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    rw [prod_mul_distrib, fac]; simp
  rw [A2] at A
  rw [B2] at B
  rw [show p*c + p*b = p*(b+c) by ring, show c+b = b+c by omega] at *
  have hpos : 0 < p^b * b.factorial := Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (p*(b+c)).choose (p*b) * (∏ i ∈ S p b, i) * (p^b * b.factorial)
      = (p*b).factorial * (p*(b+c)).choose (p*b) := by rw [B]; ring
    _ = _ := by rw [A]; ring

lemma sum_units_sq (p β : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) [NeZero (p^(β+1))] :
    ∑ u : (ZMod (p^(β+1)))ˣ, ((u : ZMod (p^(β+1)))⁻¹)^2 = 0 := by
  have cop : ∀ m : ℕ, 0 < m → m < p → IsUnit ((m : ℕ) : ZMod (p^(β+1))) := by
    intro m hm hmp
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2
      (Nat.not_dvd_of_pos_of_lt hm hmp)).symm)
  have e : ∑ u : (ZMod (p^(β+1)))ˣ, ((u : ZMod (p^(β+1)))⁻¹)^2
      = ∑ u : (ZMod (p^(β+1)))ˣ, (u : ZMod (p^(β+1)))^2 := by
    refine Fintype.sum_equiv (Equiv.inv _) _ _ (fun u => ?_)
    simp [ZMod.inv_coe_unit]
  rw [e]
  obtain ⟨w, hw⟩ := cop 2 (by omega) (by omega)
  set s := ∑ u : (ZMod (p^(β+1)))ˣ, (u : ZMod (p^(β+1)))^2 with hs
  have : (w : ZMod (p^(β+1)))^2 * s = s := by
    rw [hs, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun u => ?_)
    simp [mul_pow]
  have h3 : ((3:ℕ) : ZMod (p^(β+1))) * s = 0 := by
    rw [hw] at this
    push_cast at this ⊢
    linear_combination this
  exact (cop 3 (by omega) (by omega)).mul_right_eq_zero.1 h3

lemma sum_S (p β b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hb : p^β ∣ b) [NeZero (p^(β+1))] :
    ∑ i ∈ S p b, (((i : ℕ) : ZMod (p^(β+1)))⁻¹)^2 = 0 := by
  set m := p^(β+1) with hm
  obtain ⟨d, hd⟩ := hb
  have hpb : p*b = m*d := by rw [hm, hd, pow_succ]; ring
  have hpm : p ∣ m := dvd_pow_self p (by omega)
  let g : ℕ → ZMod m := fun i => if ¬ p ∣ i then (((i : ℕ) : ZMod m)⁻¹)^2 else 0
  have per : ∀ x i, g (m*x+i) = g i := by
    intro x i
    have : p ∣ m*x+i ↔ p ∣ i := Nat.dvd_add_right (dvd_mul_of_dvd_left hpm x)
    simp only [g, this]
    simp
  have block : ∑ i ∈ range m, g i = 0 := by
    rw [← sum_units_sq p β hp hp5]
    simp only [g]
    rw [← sum_filter]
    symm
    refine sum_bij (fun (u : (ZMod m)ˣ) _ => (u : ZMod m).val) ?_ ?_ ?_ ?_
    · intro u _
      rw [mem_filter, mem_range]
      refine ⟨ZMod.val_lt _, fun hdv => ?_⟩
      have c := ZMod.val_coe_unit_coprime u
      have := Nat.dvd_gcd hdv hpm
      rw [c] at this
      exact hp.not_dvd_one this
    · intro u _ v _ huv
      exact Units.ext (ZMod.val_injective m huv)
    · intro i hi
      rw [mem_filter, mem_range] at hi
      have c : Nat.Coprime i m := Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hi.2).symm)
      refine ⟨ZMod.unitOfCoprime i c, mem_univ _, ?_⟩
      simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi.1]
    · intro u _
      simp
  have all : ∀ x, ∑ i ∈ range (m*x), g i = 0 := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simp only [per]
      exact block
  unfold S
  rw [sum_filter, hpb]
  exact all d

lemma prod_one_add {R : Type*} [CommRing R] (x : R) (hx : x^2 = 0) (u : ℕ → R) (s : Finset ℕ) :
    ∏ i ∈ s, (1 + x * u i) = 1 + x * ∑ i ∈ s, u i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (u a * ∑ i ∈ s, u i) * hx

lemma jac (p α β e a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hab : b ≤ a) (hβ : β ≤ α)
    (ha : p^α ∣ a) (hb : p^β ∣ b) (he : p^e ∣ a.choose b) :
    ((p : ℤ)^(3+α+2*β+e)) ∣ ((p*a).choose (p*b) : ℤ) - (a.choose b : ℤ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hc : p^β ∣ c := (Nat.dvd_add_right hb).1 (dvd_trans (pow_dvd_pow p hβ) ha)
  set N := 3+α+2*β with hN
  haveI : NeZero (p^N) := ⟨(pow_pos hp.pos _).ne'⟩
  haveI : NeZero (p^(β+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have key : ((∏ i ∈ S p b, (p*c+i) : ℕ) : ZMod (p^N)) = ((∏ i ∈ S p b, i : ℕ) : ZMod (p^N)) := by
    set Y : ZMod (p^N) := ∏ i ∈ S p b, (i : ZMod (p^N)) with hY
    set Z : ZMod (p^N) := ∏ i ∈ S p b, ((p*c+i : ℕ) : ZMod (p^N)) with hZ
    have unit : ∀ i : ℕ, ¬ p ∣ i → IsUnit (i : ZMod (p^N)) := by
      intro i hi
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hi).symm)
    have memS : ∀ i ∈ S p b, i < p*b ∧ ¬ p ∣ i := by
      intro i hi; simpa [S] using hi
    have refl_mem : ∀ i ∈ S p b, p*b - i ∈ S p b := by
      intro i hi
      obtain ⟨h1, h2⟩ := memS i hi
      have h0 : i ≠ 0 := fun h => h2 (h ▸ dvd_zero p)
      simp only [S, mem_filter, mem_range]
      refine ⟨by omega, fun hd => h2 ?_⟩
      have := Nat.dvd_sub (dvd_mul_right p b) hd
      rwa [Nat.sub_sub_self h1.le] at this
    have refl : ∀ f : ℕ → ZMod (p^N), ∏ i ∈ S p b, f (p*b - i) = ∏ i ∈ S p b, f i := by
      intro f
      refine prod_nbij' (fun i => p*b - i) (fun i => p*b - i) refl_mem refl_mem ?_ ?_ ?_
      · intro i hi; have := (memS i hi).1; omega
      · intro i hi; have := (memS i hi).1; omega
      · intro i _; rfl
    set x : ZMod (p^N) := ((p^2 * (b+c) * c : ℕ) : ZMod (p^N)) with hx
    set u : ℕ → ZMod (p^N) := fun i => ((i * (p*b - i) : ℕ) : ZMod (p^N))⁻¹ with hu
    have inv : ∀ i ∈ S p b, ((i * (p*b - i) : ℕ) : ZMod (p^N)) * u i = 1 := by
      intro i hi
      apply ZMod.mul_inv_of_unit
      rw [Nat.cast_mul]
      exact (unit i (memS i hi).2).mul (unit _ (memS _ (refl_mem i hi)).2)
    have x2 : x^2 = 0 := by
      rw [hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have h1 : p^(2+α+β) ∣ p^2 * (b+c) * c := by
        rw [pow_add, pow_add]
        exact mul_dvd_mul (mul_dvd_mul_left _ ha) hc
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd h1 2)
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    have sq : Z^2 = Y^2 := by
      have e1 : Z^2 = ∏ i ∈ S p b, (((i * (p*b - i) : ℕ) : ZMod (p^N)) * (1 + x * u i)) := by
        rw [sq]
        nth_rewrite 2 [hZ]
        rw [← refl (fun i => ((p*c+i : ℕ) : ZMod (p^N))), hZ, ← prod_mul_distrib]
        refine prod_congr rfl (fun i hi => ?_)
        have hi' := (memS i hi).1.le
        have : (p*c+i) * (p*c+(p*b - i)) = i * (p*b - i) + p^2*(b+c)*c := by
          zify [hi']; ring
        rw [← Nat.cast_mul, this, Nat.cast_add, ← hx]
        linear_combination (-x) * inv i hi
      have e2 : ∏ i ∈ S p b, (((i * (p*b - i) : ℕ) : ZMod (p^N))) = Y^2 := by
        simp only [Nat.cast_mul]
        rw [prod_mul_distrib, refl (fun i => (i : ZMod (p^N))), ← hY, sq]
      have e3 : x * ∑ i ∈ S p b, u i = 0 := by
        have hsum : ((∑ i ∈ S p b, (u i).val : ℕ) : ZMod (p^(β+1))) = 0 := by
          have hdv : p^(β+1) ∣ p^N := pow_dvd_pow p (by omega)
          set φ := ZMod.castHom hdv (ZMod (p^(β+1))) with hφ
          have : ∀ i ∈ S p b, (((u i).val : ℕ) : ZMod (p^(β+1)))
              = -(((i : ℕ) : ZMod (p^(β+1)))⁻¹)^2 := by
            intro i hi
            have h1 : (((u i).val : ℕ) : ZMod (p^(β+1))) = φ (u i) := by
              rw [ZMod.natCast_val, hφ, ZMod.castHom_apply]
            have h2 := congrArg φ (inv i hi)
            rw [map_mul, map_one, map_natCast] at h2
            have hpb0 : ((p*b : ℕ) : ZMod (p^(β+1))) = 0 := by
              rw [ZMod.natCast_eq_zero_iff, pow_succ']
              exact mul_dvd_mul_left p hb
            rw [Nat.cast_mul, Nat.cast_sub (memS i hi).1.le, hpb0, zero_sub] at h2
            have hiu : ((i:ℕ) : ZMod (p^(β+1))) * ((i:ℕ) : ZMod (p^(β+1)))⁻¹ = 1 := by
              apply ZMod.mul_inv_of_unit
              rw [ZMod.isUnit_iff_coprime]
              exact Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 (memS i hi).2).symm)
            rw [h1]
            set y := ((i:ℕ) : ZMod (p^(β+1)))
            set z := y⁻¹
            linear_combination (-(z^2)) * h2 - (φ (u i) * (y*z+1)) * hiu
          rw [Nat.cast_sum, sum_congr rfl this, sum_neg_distrib, sum_S p β b hp hp5 hb, neg_zero]
        rw [ZMod.natCast_eq_zero_iff] at hsum
        have h2 : ∑ i ∈ S p b, u i = ((∑ i ∈ S p b, (u i).val : ℕ) : ZMod (p^N)) := by
          rw [Nat.cast_sum]; simp
        rw [h2, hx, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have h1 : p^(2+α+β) ∣ p^2 * (b+c) * c := by
          rw [pow_add, pow_add]
          exact mul_dvd_mul (mul_dvd_mul_left _ ha) hc
        have := mul_dvd_mul h1 hsum
        rwa [← pow_add, show 2+α+β+(β+1) = N by omega] at this
      rw [e1, prod_mul_distrib, e2, prod_one_add x x2, e3, add_zero, mul_one]
    have Yu : IsUnit Y := by
      rw [hY, IsUnit.prod_iff]
      exact fun i hi => unit i (memS i hi).2
    have sumu : IsUnit (Z + Y) := by
      have hpN : p ∣ p^N := dvd_pow_self p (by omega)
      haveI : Fact p.Prime := ⟨hp⟩
      have hv : ((Z+Y).val : ZMod (p^N)) = Z+Y := ZMod.natCast_zmod_val _
      rw [← hv]
      apply unit
      intro hd
      set ψ := ZMod.castHom hpN (ZMod p) with hψ
      have h0 : ψ (Z+Y) = 0 := by
        rw [← hv, map_natCast, ZMod.natCast_eq_zero_iff]; exact hd
      have hZY : ψ Z = ψ Y := by
        rw [hZ, hY, map_prod, map_prod]
        refine prod_congr rfl (fun i _ => ?_)
        simp
      rw [map_add, hZY, ← two_mul] at h0
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro h
        have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h
        rw [ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by omega) this
        omega
      exact (mul_ne_zero h2 (Yu.map ψ).ne_zero) h0
    have ZY : Z = Y := by
      have : (Z - Y) * (Z + Y) = 0 := by linear_combination sq
      exact sub_eq_zero.1 (sumu.mul_left_eq_zero.1 this)
    rw [Nat.cast_prod, Nat.cast_prod, ← hY, ← hZ, ZY]
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).1 key
  have h2 : (p:ℤ)^N ∣ ((∏ i ∈ S p b, (p*c+i) : ℕ) : ℤ) - ((∏ i ∈ S p b, i : ℕ) : ℤ) := by
    exact_mod_cast Nat.modEq_iff_dvd.1 h1.symm
  have cop : IsCoprime ((p:ℤ)^(N+e)) ((∏ i ∈ S p b, i : ℕ) : ℤ) := by
    rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.pow_left _ (Finset.prod_induction _ (fun m => Nat.Coprime p m)
      (fun _ _ h1 h2 => Nat.Coprime.mul_right h1 h2) (Nat.coprime_one_right p) (fun i hi => ?_))
    have : ¬ p ∣ i := by
      have := hi; simp [S] at this; exact this.2
    exact hp.coprime_iff_not_dvd.2 this
  refine cop.dvd_of_dvd_mul_right ?_
  have id := congrArg (fun n : ℕ => (n : ℤ)) (choose_id p b c hp.pos)
  simp only [Nat.cast_mul] at id
  have : (((p*(b+c)).choose (p*b) : ℤ) - ((b+c).choose b : ℤ)) * ((∏ i ∈ S p b, i : ℕ) : ℤ)
      = ((b+c).choose b : ℤ) *
        (((∏ i ∈ S p b, (p*c+i) : ℕ) : ℤ) - ((∏ i ∈ S p b, i : ℕ) : ℤ)) := by
    linear_combination id
  rw [this, pow_add, mul_comm]
  refine mul_dvd_mul ?_ h2
  exact_mod_cast he

lemma choose_dvd (p k v N i : ℕ) (hp : p.Prime) (hN : p^k ∣ N) (hi : ¬ p^(v+1) ∣ i) :
    p^(k-v) ∣ N.choose i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact absurd (dvd_zero _) hi
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [Nat.choose_eq_zero_of_lt hi0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N-1) (i-1)
  rw [Nat.sub_add_cancel hN0, Nat.sub_add_cancel hi0] at e
  have h1 : p^k ∣ N.choose i * i := e ▸ dvd_mul_of_dvd_left hN _
  obtain ⟨w, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0.ne' p hp.ne_one
  have hw : w ≤ v := by
    by_contra hc
    exact hi (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _)
  have h2 : p^k ∣ (N.choose (p^w*m) * p^w) * m := by rwa [mul_assoc]
  have h3 := (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.2 hm)).dvd_of_dvd_mul_right h2
  rcases le_or_gt k v with hkv | hkv
  · rw [Nat.sub_eq_zero_of_le hkv]; simp
  have h4 : p^(k-w) * p^w ∣ N.choose (p^w*m) * p^w := by
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]
  exact dvd_trans (pow_dvd_pow p (by omega)) (Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos _) h4)

lemma q_dvd (p k v N i : ℕ) (hp : p.Prime) (hN : p^k ∣ N) (hi : ¬ p^(v+1) ∣ i) :
    (p:ℤ)^(2*(k-v)) ∣ q N i := by
  unfold q
  apply dvd_mul_of_dvd_right
  rw [mul_comm, pow_mul]
  apply pow_dvd_pow_of_dvd
  exact_mod_cast choose_dvd p k v N i hp hN hi

lemma h_dvd (p k v N : ℕ) (hp : p.Prime) (hN : p^k ∣ N) (J : ℕ) (hJ : ¬ p^(v+1) ∣ J) :
    (p:ℤ)^(2*(k-v)) ∣ h N J := by
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    have J0 : J ≠ 0 := fun e => hJ (e ▸ dvd_zero _)
    rw [h_pos N J J0, dvd_neg]
    refine dvd_sum (fun i hi => ?_)
    rw [mem_Icc] at hi
    by_cases hd : p^(v+1) ∣ i
    · apply dvd_mul_of_dvd_right
      refine ih (J-i) (by omega) (fun h' => hJ ?_)
      have := Nat.dvd_add h' hd
      rwa [Nat.sub_add_cancel hi.2] at this
    · exact dvd_mul_of_dvd_left (q_dvd p k v N i hp hN hd) _

lemma sum_mult (p j : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ i ∈ Icc 1 (p*j), f i
      = (∑ i ∈ (Icc 1 (p*j)).filter (fun i => ¬ p ∣ i), f i) + ∑ i ∈ Icc 1 j, f (p*i) := by
  rw [← sum_filter_not_add_sum_filter (Icc 1 (p*j)) (fun i => p ∣ i)]
  congr 1
  have : (Icc 1 (p*j)).filter (fun i => p ∣ i) = (Icc 1 j).image (fun i => p*i) := by
    ext x
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, d, rfl⟩
      refine ⟨d, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp⟩, rfl⟩
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp at h1
      · exact h
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right _ _⟩
  rw [this, sum_image]
  intro x _ y _ e
  exact Nat.eq_of_mul_eq_mul_left hp e

theorem main (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n k : ℕ) (hk : 0 < k) :
    (p:ℤ)^(3*k) ∣ a (n*p^k) - a (n*p^(k-1)) := by
  set M := n*p^(k-1) with hM
  have hNM : n*p^k = p*M := by
    rw [hM, show p^k = p^(k-1)*p by rw [← pow_succ]; congr 1; omega]; ring
  rw [hNM]
  have hMd : p^(k-1) ∣ M := dvd_mul_left _ _
  have hNd : p^k ∣ p*M := hNM ▸ dvd_mul_left _ _
  let β : ℕ → ℕ := fun j => Nat.findGreatest (fun b => p^b ∣ j) (k-1)
  have βle : ∀ j, β j ≤ k-1 := fun j => Nat.findGreatest_le _
  have βdvd : ∀ j, p^(β j) ∣ j := fun j =>
    Nat.findGreatest_spec (P := fun b => p^b ∣ j) (m := 0) (Nat.zero_le _) (by simp)
  have βmax : ∀ j b, b ≤ k-1 → p^b ∣ j → b ≤ β j := fun j b h1 h2 =>
    Nat.le_findGreatest h1 h2
  have βnot : ∀ j, β j < k-1 → ¬ p^(β j + 1) ∣ j := by
    intro j hlt hd
    have := βmax j _ hlt hd
    omega
  have cdvd : ∀ j, (p:ℤ)^(k-1-β j) ∣ (M.choose j : ℤ) := by
    intro j
    rcases lt_or_ge (β j) (k-1) with h1 | h1
    · exact_mod_cast choose_dvd p (k-1) (β j) M j hp hMd (βnot j h1)
    · rw [Nat.sub_eq_zero_of_le h1]; simp
  have cdiff : ∀ j ≤ M, (p:ℤ)^(2*k+1+β j) ∣
      ((p*M).choose (p*j) : ℤ) - (M.choose j : ℤ) := by
    intro j hj
    have := jac p (k-1) (β j) (k-1-β j) M j hp hp5 hj (βle j) hMd (βdvd j)
      (by exact_mod_cast cdvd j)
    have h1 := βle j
    rwa [show 3+(k-1)+2*β j+(k-1-β j) = 2*k+1+β j by omega] at this
  have pw : ∀ (e f g : ℕ) (x y : ℤ), (p:ℤ)^e ∣ x → (p:ℤ)^f ∣ y → g ≤ e+f → (p:ℤ)^g ∣ x*y := by
    intro e f g x y hx hy hg
    refine dvd_trans (pow_dvd_pow _ hg) ?_
    rw [pow_add]; exact mul_dvd_mul hx hy
  have hdiff : ∀ j, (p:ℤ)^(2*k+1+β j) ∣ h (p*M) (p*j) - h M j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | j0
      · simp [h_zero]
      have pj0 : p*j ≠ 0 := (Nat.mul_pos hp.pos j0).ne'
      rw [h_pos _ _ pj0, h_pos M j j0.ne', sum_mult p j hp.pos]
      have e : ∀ A B C : ℤ, -(A + B) - -C = -A - (B - C) := by intros; ring
      rw [e, ← sum_sub_distrib]
      refine dvd_sub (dvd_neg.2 (dvd_sum (fun i hi => ?_))) (dvd_sum (fun i hi => ?_))
      · rw [mem_filter, mem_Icc] at hi
        have h1 : ¬ p^(0+1) ∣ i := by simpa using hi.2
        have h2 : ¬ p^(0+1) ∣ p*j - i := by
          simp only [zero_add, pow_one]
          intro hd
          have := Nat.dvd_sub (dvd_mul_right p j) hd
          rw [Nat.sub_sub_self hi.1.2] at this
          exact hi.2 this
        refine pw _ _ _ _ _ (q_dvd p k 0 _ i hp hNd h1) (h_dvd p k 0 _ hp hNd _ h2) ?_
        have := βle j
        omega
      · rw [mem_Icc] at hi
        rw [← Nat.mul_sub]
        have hij : i ≤ j := hi.2
        have qeq : q (p*M) (p*i) = (-1)^i * ((p*M).choose (p*i) : ℤ)^2 := by
          unfold q
          rw [pow_mul, (hp.odd_of_ne_two (by omega)).neg_one_pow]
        have split : q (p*M) (p*i) * h (p*M) (p*(j-i)) - q M i * h M (j-i)
            = (-1)^i * ((((p*M).choose (p*i) : ℤ)^2 - (M.choose i : ℤ)^2) * h (p*M) (p*(j-i)))
              + (-1)^i * ((M.choose i : ℤ)^2 * (h (p*M) (p*(j-i)) - h M (j-i))) := by
          rw [qeq]; unfold q; ring
        rw [split]
        refine dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_right ?_ _)
        · apply dvd_mul_of_dvd_left
          by_cases hiM : i ≤ M
          · have c1 := cdiff i hiM
            have c2 := cdvd i
            have : (p:ℤ)^(3*k) ∣ ((p*M).choose (p*i) : ℤ)^2 - (M.choose i : ℤ)^2 := by
              have e2 : ((p*M).choose (p*i) : ℤ)^2 - (M.choose i : ℤ)^2
                  = (((p*M).choose (p*i) : ℤ) - M.choose i) *
                    ((((p*M).choose (p*i) : ℤ) - M.choose i) + 2 * M.choose i) := by ring
              rw [e2, mul_add]
              have := βle i
              refine dvd_add (pw _ _ _ _ _ c1 c1 (by omega)) ?_
              exact pw _ _ _ _ _ c1 (dvd_mul_of_dvd_right c2 2) (by omega)
            refine dvd_trans (pow_dvd_pow _ ?_) this
            have := βle j
            omega
          · rw [Nat.choose_eq_zero_of_lt (by omega : M < i),
              Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)]
            simp
        · have c2 := cdvd i
          have d := ih (j-i) (by omega)
          rw [sq, mul_assoc]
          have inner := pw _ _ ((k-1-β i) + (2*k+1+β (j-i))) _ _ c2 d le_rfl
          refine pw _ _ _ _ _ c2 inner ?_
          have h1 := βle i
          have h2 := βle j
          have h3 := βle (j-i)
          rcases le_or_gt (β i) (β (j-i)) with hc | hc
          · have : β i ≤ β j := by
              refine βmax j _ h1 ?_
              have := Nat.dvd_add (dvd_trans (pow_dvd_pow p hc) (βdvd (j-i))) (βdvd i)
              rwa [Nat.sub_add_cancel hij] at this
            omega
          · have : β j ≤ β (j-i) := by
              by_contra hcon
              have hb : β (j-i) + 1 ≤ k-1 := by omega
              have d1 : p^(β (j-i)+1) ∣ j := dvd_trans (pow_dvd_pow p (by omega)) (βdvd j)
              have d2 : p^(β (j-i)+1) ∣ i := dvd_trans (pow_dvd_pow p (by omega)) (βdvd i)
              have := βmax (j-i) _ hb (Nat.dvd_sub d1 d2)
              omega
            omega
  rw [a_eq, a_eq]
  have ext : ∑ J ∈ range (M+1), (M.choose J : ℤ) * h M J
      = ∑ J ∈ Icc 1 (p*M), (if J ≤ M then (M.choose J : ℤ) * h M J else 0) + 1 := by
    rw [sum_range_succ', h_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    rw [← sum_filter]
    have : (Icc 1 (p*M)).filter (fun J => J ≤ M) = Ico 1 (M+1) := by
      ext x
      have : M ≤ p*M := Nat.le_mul_of_pos_left M hp.pos
      simp only [mem_filter, mem_Icc, mem_Ico]; omega
    rw [this, sum_Ico_eq_sum_range]
    simp [add_comm]
  have extN : ∑ J ∈ range (p*M+1), ((p*M).choose J : ℤ) * h (p*M) J
      = ∑ J ∈ Icc 1 (p*M), ((p*M).choose J : ℤ) * h (p*M) J + 1 := by
    rw [sum_range_succ', h_zero]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    have : Icc 1 (p*M) = Ico 1 (p*M+1) := by ext; simp
    rw [this, sum_Ico_eq_sum_range]
    simp [add_comm]
  have ext2 : ∑ J ∈ Icc 1 M, (M.choose J : ℤ) * h M J
      = ∑ J ∈ Icc 1 (p*M), (if J ≤ M then (M.choose J : ℤ) * h M J else 0) := by
    rw [← sum_filter]
    congr 1
    ext x
    have : M ≤ p*M := Nat.le_mul_of_pos_left M hp.pos
    simp only [mem_filter, mem_Icc]; omega
  rw [extN, ext, ← ext2, sum_mult p M hp.pos]
  have e : ∀ A B C : ℤ, (A + B + 1) - (C + 1) = A + (B - C) := by intros; ring
  rw [e, ← sum_sub_distrib]
  refine dvd_add (dvd_sum (fun J hJ => ?_)) (dvd_sum (fun j hj => ?_))
  · rw [mem_filter] at hJ
    have h1 : ¬ p^(0+1) ∣ J := by simpa using hJ.2
    have c : (p:ℤ)^(k-0) ∣ ((p*M).choose J : ℤ) := by
      exact_mod_cast choose_dvd p k 0 (p*M) J hp hNd h1
    exact pw _ _ _ _ _ c (h_dvd p k 0 _ hp hNd _ h1) (by omega)
  · rw [mem_Icc] at hj
    have split : ((p*M).choose (p*j) : ℤ) * h (p*M) (p*j) - (M.choose j : ℤ) * h M j
        = (((p*M).choose (p*j) : ℤ) - M.choose j) * h M j
          + (((p*M).choose (p*j) : ℤ) - M.choose j) * (h (p*M) (p*j) - h M j)
          + (M.choose j : ℤ) * (h (p*M) (p*j) - h M j) := by ring
    rw [split]
    have c1 := cdiff j hj.2
    have c2 := cdvd j
    have d := hdiff j
    have hb := βle j
    refine dvd_add (dvd_add ?_ (pw _ _ _ _ _ c1 d (by omega)))
      (pw _ _ _ _ _ c2 d (by omega))
    rcases lt_or_ge (β j) (k-1) with h1 | h1
    · exact pw _ _ _ _ _ c1 (h_dvd p (k-1) (β j) M hp hMd j (βnot j h1)) (by omega)
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ (by omega)) c1) _

end

end Sol

theorem solution : type_of% @_root_.OeisA339946.supercongruence := by
  intro p hp hp3 n k _ hk
  exact (Int.modEq_iff_dvd.2 (Sol.main p hp hp3 n k hk)).symm
