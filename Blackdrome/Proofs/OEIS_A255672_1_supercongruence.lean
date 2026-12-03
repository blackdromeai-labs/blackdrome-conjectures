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
import Blackdrome.Statements.OEIS_A255672_1

open PowerSeries Finset OeisA255672

namespace Sol

variable {R : Type*} [CommRing R]

noncomputable def th (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX R f

lemma coeff_th (f : R⟦X⟧) (n : ℕ) : coeff n (th f) = n * coeff n f := by
  cases n with
  | zero => simp [th]
  | succ n =>
    rw [th, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

def LD (f L : R⟦X⟧) : Prop := th f = f * L

lemma th_mul (f g : R⟦X⟧) : th (f * g) = f * th g + g * th f := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

lemma LD.mul {f g L K : R⟦X⟧} (h1 : LD f L) (h2 : LD g K) : LD (f * g) (L + K) := by
  unfold LD at *; rw [th_mul, h1, h2]; ring

lemma LD_one : LD (1 : R⟦X⟧) 0 := by
  simp [LD, th]

lemma LD.pow {f L : R⟦X⟧} (h : LD f L) (m : ℕ) : LD (f ^ m) ((m : R⟦X⟧) * L) := by
  induction m with
  | zero => simpa using (LD_one (R := R))
  | succ m ih =>
    have := ih.mul h
    rw [pow_succ]
    convert this using 1
    push_cast; ring

lemma LD.prod {ι : Type*} (s : Finset ι) (f L : ι → R⟦X⟧) (h : ∀ i ∈ s, LD (f i) (L i)) :
    LD (∏ i ∈ s, f i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (LD_one (R := R))
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma LD.rec {f L : R⟦X⟧} (h : LD f L) (h0 : coeff 0 L = 0) (j : ℕ) :
    (j : R) * coeff j f = ∑ k ∈ Icc 1 j, coeff k L * coeff (j - k) f := by
  rw [← coeff_th, h, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a L * coeff b f)]
  symm
  apply sum_subset
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx hx'
    simp only [mem_Icc, mem_range] at *
    have : x = 0 := by omega
    subst this; rw [h0, zero_mul]

noncomputable def g (t : ℕ) : ℤ⟦X⟧ := invOfUnit (1 - X ^ t) 1

lemma g_mul (t : ℕ) (ht : 0 < t) : (1 - X ^ t) * g t = 1 := by
  apply mul_invOfUnit
  simp [zero_pow ht.ne']

lemma g_coeff (t : ℕ) (ht : 0 < t) (n : ℕ) : coeff n (g t) = if t ∣ n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h : g t = 1 + X ^ t * g t := by
      linear_combination g_mul t ht
    rw [h, map_add, coeff_one, coeff_X_pow_mul']
    by_cases htn : t ≤ n
    · have hn : n ≠ 0 := by omega
      rw [if_neg hn, if_pos htn, ih (n - t) (by omega), zero_add]
      simp only [Nat.dvd_sub_iff_left htn dvd_rfl]
    · rw [if_neg htn, add_zero]
      by_cases hn : n = 0
      · simp [hn]
      · have : ¬ t ∣ n := fun hd => htn (Nat.le_of_dvd (by omega) hd)
        simp [hn, this]

lemma g_LD (t : ℕ) (ht : 0 < t) : LD (g t) ((t : ℤ⟦X⟧) * (g t - 1)) := by
  have h1 := g_mul t ht
  have h2 : th ((1 - X ^ t) * g t) = 0 := by
    rw [h1]; simp [th]
  have h3 : th (1 - X ^ t : ℤ⟦X⟧) = -((t : ℤ⟦X⟧) * X ^ t) := by
    ext n
    rw [coeff_th, map_neg, map_sub, ← map_natCast (C (R := ℤ)) t, coeff_C_mul, coeff_one,
      coeff_X_pow]
    by_cases h : n = t
    · subst h
      simp [ht.ne']
    · by_cases h0 : n = 0
      · simp [h0, ht.ne]
      · simp [h, h0]
  rw [th_mul, h3] at h2
  unfold LD
  linear_combination (g t) * h2 - th (g t) * h1 - (t : ℤ⟦X⟧) * g t * h1

noncomputable def P (M : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range M, g (i + 1) ^ (i + 1)

noncomputable def LP (M : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ range M, ((i + 1 : ℕ) : ℤ⟦X⟧) * (((i + 1 : ℕ) : ℤ⟦X⟧) * (g (i+1) - 1))

lemma P_LD (M : ℕ) : LD (P M) (LP M) :=
  LD.prod _ _ _ fun i _ => (g_LD (i+1) (by omega)).pow (i+1)

lemma LP_coeff (M j : ℕ) : coeff j (LP M) =
    ∑ i ∈ range M, ((i+1 : ℕ):ℤ)^2 * (if j ≠ 0 ∧ (i+1) ∣ j then 1 else 0) := by
  rw [LP, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← Nat.cast_mul, ← map_natCast (C (R := ℤ)), coeff_C_mul, map_sub,
    g_coeff _ (by omega), coeff_one]
  by_cases h : j = 0
  · simp [h]
  · simp [h, sq]

lemma LP_zero (M : ℕ) : coeff 0 (LP M) = 0 := by
  simp [LP_coeff]

lemma LP_c (M j : ℕ) (h1 : 0 < j) (h2 : j ≤ M) : coeff j (LP M) = c j := by
  rw [LP_coeff]
  unfold c sig2
  have : j ≠ 0 := by omega
  simp only [this, ne_eq, not_false_eq_true, true_and, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter] at hi
    exact Nat.mem_divisors.2 ⟨hi.2, this⟩
  · intro a _ b _ h; omega
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 h1
    have hdj := Nat.le_of_dvd h1 hd.1
    refine ⟨d - 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hd0]; exact hd.1
  · intro i _; rfl

lemma P_rec (M m j : ℕ) (h : j ≤ M) :
    (j : ℤ) * coeff j (P M ^ m) = m * ∑ k ∈ Icc 1 j, c k * coeff (j - k) (P M ^ m) := by
  have := ((P_LD M).pow m).rec (by
    rw [← map_natCast (C (R := ℤ)), coeff_C_mul, LP_zero, mul_zero]) j
  rw [this, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  rw [← map_natCast (C (R := ℤ)), coeff_C_mul, LP_c M k (by omega) (by omega), mul_assoc]

lemma P_const (M : ℕ) : constantCoeff (P M) = 1 := by
  rw [P, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [map_pow, g, constantCoeff_invOfUnit]; simp

lemma a_eq (M m : ℕ) (h : m ≤ M) : a m = coeff m (P M ^ m) := by
  have key : ∀ i, i ≤ M → (List.range i).foldl (fun l _ => step m l) [1]
      = (List.range (i+1)).map (fun j => coeff j (P M ^ m)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [P_const]
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.range_succ (n := i+1), List.map_append]
      unfold step
      simp only [List.length_map, List.length_range, List.map_cons, List.map_nil]
      congr 2
      have hs : ∑ k ∈ Icc 1 (i+1), c k *
          ((List.range (i+1)).map (fun j => coeff j (P M ^ m))).getD (i + 1 - k) 0
          = ∑ k ∈ Icc 1 (i+1), c k * coeff (i+1-k) (P M ^ m) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Icc] at hk
        have : i + 1 - k < i + 1 := by omega
        simp [List.getD_eq_getElem?_getD, this]
      rw [hs, ← P_rec M m (i+1) hi]
      rw [Int.mul_ediv_cancel_left]
      omega
  unfold a
  rw [key m h]
  simp [List.getD_eq_getElem?_getD]

variable (p : ℕ) [hp : Fact p.Prime]

def Sm (m : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ (p:ℚ) ^ (-(m:ℤ))

lemma Sm_mul {m n : ℕ} {x y : ℚ} (hx : Sm p m x) (hy : Sm p n y) : Sm p (m+n) (x*y) := by
  unfold Sm at *
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [padicNorm.mul, Nat.cast_add, neg_add, zpow_add₀ hp0]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_nonneg (Nat.cast_nonneg _) _)

lemma Sm_mono {m n : ℕ} {x : ℚ} (hx : Sm p m x) (h : n ≤ m) : Sm p n x := by
  refine le_trans hx (zpow_le_zpow_right₀ ?_ (by omega))
  exact_mod_cast hp.out.one_lt.le

lemma Sm_int (z : ℤ) : Sm p 0 z := by
  simpa [Sm] using padicNorm.of_int (p := p) z

lemma Sm_iff (m : ℕ) (z : ℤ) : Sm p m z ↔ (p:ℤ)^m ∣ z := by
  have := (padicNorm.dvd_iff_norm_le (p := p) (n := m) (z := z))
  rw [Nat.cast_pow] at this
  exact this.symm

lemma Sm_pow (m : ℕ) : Sm p m ((p:ℚ)^m) := by
  have := (Sm_iff p m ((p:ℤ)^m)).2 dvd_rfl
  simpa using this

lemma Sm_add {m : ℕ} {x y : ℚ} (hx : Sm p m x) (hy : Sm p m y) : Sm p m (x+y) :=
  le_trans padicNorm.nonarchimedean (max_le hx hy)

lemma Sm_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Sm p m (f i)) :
    Sm p m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [sum_empty]; unfold Sm; rw [padicNorm.zero]; exact zpow_nonneg (Nat.cast_nonneg _) _
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact Sm_add p (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma norm_unit (u : ℕ) (hu : ¬ p ∣ u) : padicNorm p (u:ℚ) = 1 :=
  (padicNorm.nat_eq_one_iff u).2 hu

lemma Sm_cancel {m v : ℕ} {x y : ℚ} (u : ℕ) (hu : ¬ p ∣ u) (h : y = (p:ℚ)^v * u * x)
    (hy : Sm p (m+v) y) : Sm p m x := by
  unfold Sm at *
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hv : padicNorm p ((p:ℚ)^v) = (p:ℚ)^(-(v:ℤ)) := by
    have : ∀ n : ℕ, padicNorm p ((p:ℚ)^n) = (padicNorm p p)^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]
    rw [this, padicNorm.padicNorm_p_of_prime, zpow_neg, zpow_natCast, inv_pow]
  rw [h, padicNorm.mul, padicNorm.mul, hv, norm_unit p u hu, mul_one, Nat.cast_add, neg_add,
    zpow_add₀ hp0, mul_comm ((p:ℚ)^(-(m:ℤ)))] at hy
  exact le_of_mul_le_mul_left hy (zpow_pos (by exact_mod_cast hp.out.pos) _)

lemma c_diff (v s : ℕ) (hs : ¬ p ∣ s) :
    (p:ℤ)^(2*(v+1)) ∣ c (p^(v+1) * s) - c (p^v * s) := by
  have hc : ∀ n, c n = (ArithmeticFunction.sigma 2 n : ℤ) := by
    intro n; simp [c, sig2, ArithmeticFunction.sigma_apply]
  have hco : ∀ i, Nat.Coprime (p^i) s := fun i =>
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hs)
  rw [hc, hc, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hco _),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hco _),
    ArithmeticFunction.sigma_apply_prime_pow hp.out,
    ArithmeticFunction.sigma_apply_prime_pow hp.out, sum_range_succ _ (v+1)]
  push_cast
  refine ⟨(ArithmeticFunction.sigma 2 s : ℤ), ?_⟩
  rw [mul_comm 2 (v+1)]; ring

def dd (j : ℕ) : ℤ := c j - if p ∣ j then c (j/p) else 0

def Rc (j : ℕ) : ℚ := dd p j / j

lemma Rc_mul (v s : ℕ) (hs : ¬ p ∣ s) : Sm p (v+1) (Rc p (p * (p^v * s))) := by
  have hs0 : s ≠ 0 := fun h => hs (h ▸ dvd_zero p)
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have e : p * (p^v * s) = p^(v+1) * s := by ring
  have hd : dd p (p * (p^v * s)) = c (p^(v+1) * s) - c (p^v * s) := by
    rw [dd, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos, e]
  refine Sm_cancel p (v := v+1) s hs (y := (dd p (p * (p^v * s)) : ℚ)) ?_ ?_
  · rw [Rc]
    have : ((p * (p^v * s) : ℕ) : ℚ) = (p:ℚ)^(v+1) * s := by rw [e]; push_cast; ring
    rw [this]
    have h1 : (p:ℚ)^(v+1) * s ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp0)) (by exact_mod_cast hs0)
    field_simp
  · rw [Sm_iff, hd, show v+1+(v+1) = 2*(v+1) by ring]
    exact c_diff p v s hs

lemma Rc_int (j : ℕ) : Sm p 0 (Rc p j) := by
  by_cases h : p ∣ j
  · obtain ⟨t, rfl⟩ := h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [Rc, Sm]
    obtain ⟨v, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' p hp.out.ne_one
    exact Sm_mono p (Rc_mul p v s hs) (Nat.zero_le _)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Rc, Sm]
    refine Sm_cancel p (v := 0) j h (y := (dd p j : ℚ)) ?_ (Sm_int p _)
    have : (j:ℚ) ≠ 0 := by exact_mod_cast hj.ne'
    rw [Rc]; field_simp

lemma Sm_coeff_pow (f : ℚ⟦X⟧) (hf : ∀ j, Sm p 0 (coeff j f)) (r j : ℕ) :
    Sm p 0 (coeff j (f^r)) := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · simpa using Sm_int p 1
    · simpa using Sm_int p 0
  | succ r ih =>
    rw [pow_succ, coeff_mul]
    exact Sm_sum p _ _ fun x _ => Sm_mul p (ih _) (hf _)

lemma Sm_fact (k r : ℕ) (hk : 0 < k) (hp3 : 3 ≤ p) (hr : 2 ≤ r) (M : ℕ) (hM : p^k ∣ M) :
    Sm p (2*k) ((M:ℚ)^r / r.factorial) := by
  obtain ⟨v, u, hu, hfu⟩ := Nat.exists_eq_pow_mul_and_not_dvd r.factorial_ne_zero p hp.out.ne_one
  have hv : padicValNat p r.factorial = v := by
    have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
    rw [hfu, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hu0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hu, add_zero]
  have h2v : 2 * v < r := by
    have h := sub_one_mul_padicValNat_factorial (p := p) r
    rw [hv] at h
    have hd : 0 < (p.digits r).sum := by
      have hne : p.digits r ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
      have := Nat.getLast_digit_ne_zero p (m := r) (by omega)
      have hm := List.getLast_mem hne
      have := List.single_le_sum (fun x _ => Nat.zero_le x) _ hm
      omega
    have : 2 * v ≤ (p-1) * v := Nat.mul_le_mul_right _ (by omega)
    omega
  have hkv : 2*k + v ≤ k * r := by
    have h1 : v ≤ r - 2 := by omega
    have h2 : r - 2 ≤ k * (r-2) := Nat.le_mul_of_pos_left _ hk
    have h3 : k * r = k * (r-2) + 2*k := by
      conv_lhs => rw [show r = (r-2) + 2 by omega]
      rw [Nat.mul_add, mul_comm k 2]
    omega
  refine Sm_cancel p (v := v) u hu (y := (M:ℚ)^r) ?_ ?_
  · have h0 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have : (r.factorial : ℚ) = (p:ℚ)^v * u := by exact_mod_cast hfu
    rw [← this]; field_simp
  · refine Sm_mono p ?_ hkv
    obtain ⟨w, rfl⟩ := hM
    have : (((p^k * w : ℕ)):ℚ)^r = (p:ℚ)^(k*r) * ((w^r : ℤ) : ℚ) := by
      push_cast; rw [mul_pow, pow_mul]
    rw [this]
    simpa using Sm_mul p (Sm_pow p (k*r)) (Sm_int p (w^r))

lemma uniq (L e t : ℕ → ℚ) (J : ℕ) (h0 : e 0 = t 0)
    (he : ∀ j ≤ J, (j:ℚ) * e j = ∑ k ∈ Icc 1 j, L k * e (j-k))
    (ht : ∀ j ≤ J, (j:ℚ) * t j = ∑ k ∈ Icc 1 j, L k * t (j-k)) :
    ∀ j ≤ J, e j = t j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h0
    have : (j:ℚ) * e j = j * t j := by
      rw [he j hj, ht j hj]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      rw [ih (j-k) (by omega) (by omega)]
    exact mul_left_cancel₀ (by exact_mod_cast hj0.ne') this

noncomputable def T (f : ℚ⟦X⟧) (J : ℕ) : ℚ⟦X⟧ := ∑ r ∈ range (J+1), C ((r.factorial:ℚ)⁻¹) * f^r

lemma coeff_pow_lt (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) (r j : ℕ) (h : j < r) :
    coeff j (f^r) = 0 := by
  have : X^r ∣ f^r := pow_dvd_pow_of_dvd (X_dvd_iff.2 hf) r
  exact X_pow_dvd_iff.1 this j h

lemma T_th (f : ℚ⟦X⟧) (J : ℕ) :
    th (T f J) = th f * (T f J - C ((J.factorial:ℚ)⁻¹) * f^J) := by
  have : ∀ n, th (T f n) = th f * (T f n - C ((n.factorial:ℚ)⁻¹) * f^n) := by
    intro n
    induction n with
    | zero => simp [T, th]
    | succ n ih =>
      have hs : T f (n+1) = T f n + C (((n+1).factorial:ℚ)⁻¹) * f^(n+1) := by
        rw [T, sum_range_succ]; rfl
      have hth : th (C (((n+1).factorial:ℚ)⁻¹) * f^(n+1))
          = th f * (C ((n.factorial:ℚ)⁻¹) * f^n) := by
        have hc : (C (((n+1).factorial:ℚ)⁻¹) : ℚ⟦X⟧) * ((n+1 : ℕ) : ℚ⟦X⟧)
            = C ((n.factorial:ℚ)⁻¹) := by
          rw [← map_natCast (C (R := ℚ)), ← map_mul]
          congr 1
          rw [Nat.factorial_succ]; push_cast
          field_simp
        have hpow : th (f^(n+1)) = ((n+1 : ℕ) : ℚ⟦X⟧) * f^n * th f := by
          simp only [th, derivative_pow, Nat.add_sub_cancel]; ring
        have hC : th (C (((n+1).factorial:ℚ)⁻¹) : ℚ⟦X⟧) = 0 := by simp [th]
        rw [th_mul, hC, mul_zero, add_zero, hpow, ← hc]; ring
      have hadd : th (T f (n+1)) = th (T f n) + th (C (((n+1).factorial:ℚ)⁻¹) * f^(n+1)) := by
        rw [hs]; simp only [th, map_add]; ring
      rw [hadd, ih, hth, hs]; ring
  exact this J

lemma T_rec (f : ℚ⟦X⟧) (hf : constantCoeff f = 0) (J j : ℕ) (hj : j ≤ J) :
    (j:ℚ) * coeff j (T f J) = ∑ k ∈ Icc 1 j, coeff k (th f) * coeff (j-k) (T f J) := by
  rw [← coeff_th, T_th, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (th f) * coeff b (T f J - C ((J.factorial:ℚ)⁻¹) * f^J))]
  symm
  rw [← sum_subset (s₁ := Icc 1 j) (s₂ := range j.succ)]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [map_sub, coeff_C_mul, coeff_pow_lt f hf J (j-k) (by omega), mul_zero, sub_zero]
  · intro x hx; simp only [mem_Icc, mem_range] at *; omega
  · intro x hx hx'
    simp only [mem_Icc, mem_range] at *
    have : x = 0 := by omega
    subst this; simp [coeff_th]

lemma expand_LD (F L : ℤ⟦X⟧) (h : LD F L) (hp0 : p ≠ 0) :
    LD (expand p hp0 F) ((p:ℤ⟦X⟧) * expand p hp0 L) := by
  have key : th (expand p hp0 F) = (p:ℤ⟦X⟧) * expand p hp0 (th F) := by
    ext n
    rw [coeff_th, ← map_natCast (C (R := ℤ)), coeff_C_mul]
    by_cases hd : p ∣ n
    · obtain ⟨t, rfl⟩ := hd
      rw [coeff_expand_mul, coeff_expand_mul, coeff_th]; push_cast; ring
    · rw [coeff_expand_of_not_dvd p hp0 _ hd, coeff_expand_of_not_dvd p hp0 _ hd]; ring
  unfold LD at *
  rw [key, h, map_mul]; ring

theorem main (hp3 : 3 ≤ p) (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ (2 * k)] := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨N, hN⟩ : ∃ N, N = n * p^(k-1) := ⟨_, rfl⟩
  have hM : n * p^k = p * N := by
    rw [hN]
    conv_lhs => rw [show k = (k-1)+1 by omega]
    rw [pow_succ]; ring
  have hNM : N ≤ p * N := Nat.le_mul_of_pos_left _ hp.out.pos
  rw [← hN, a_eq (p*N) (n*p^k) hM.le, a_eq (p*N) N hNM, hM]
  obtain ⟨F, hF⟩ : ∃ F, F = P (p*N) := ⟨_, rfl⟩
  rw [← hF]
  obtain ⟨Fi, hFi⟩ : ∃ G, G = invOfUnit F 1 := ⟨_, rfl⟩
  have hFF : F * Fi = 1 := by
    rw [hFi]; apply mul_invOfUnit; rw [hF, P_const]; rfl
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = F^p * expand p hp0 Fi := ⟨_, rfl⟩
  have hEF : expand p hp0 F * expand p hp0 Fi = 1 := by rw [← map_mul, hFF, map_one]
  have hsplit : F^(p*N) = expand p hp0 (F^N) * Q^N := by
    rw [hQ, map_pow, ← mul_pow, pow_mul]
    congr 1
    linear_combination (-(F^p)) * hEF
  have hFLD : LD F (LP (p*N)) := hF ▸ P_LD (p*N)
  have hEiLD : LD (expand p hp0 Fi) (-((p:ℤ⟦X⟧) * expand p hp0 (LP (p*N)))) := by
    have h1 := expand_LD p F _ hFLD hp0
    have h2 : th (expand p hp0 F * expand p hp0 Fi) = 0 := by rw [hEF]; simp [th]
    unfold LD at *
    rw [th_mul, h1] at h2
    linear_combination (expand p hp0 Fi) * h2 - th (expand p hp0 Fi) * hEF
      - (expand p hp0 Fi) * (p:ℤ⟦X⟧) * expand p hp0 (LP (p*N)) * hEF
  have hQLD : LD (Q^N) ((N:ℤ⟦X⟧) * ((p:ℤ⟦X⟧) * LP (p*N)
      + -((p:ℤ⟦X⟧) * expand p hp0 (LP (p*N))))) := by
    rw [hQ]; exact ((hFLD.pow p).mul hEiLD).pow N
  have hLcoef : ∀ j, coeff j ((N:ℤ⟦X⟧) * ((p:ℤ⟦X⟧) * LP (p*N)
      + -((p:ℤ⟦X⟧) * expand p hp0 (LP (p*N)))))
      = ((p*N : ℕ):ℤ) * (coeff j (LP (p*N)) - coeff j (expand p hp0 (LP (p*N)))) := by
    intro j
    rw [← mul_neg, ← mul_add, ← mul_assoc, ← Nat.cast_mul, ← map_natCast (C (R := ℤ)),
      coeff_C_mul, ← sub_eq_add_neg, map_sub, mul_comm N p]
  have hLd : ∀ j, 0 < j → j ≤ p*N →
      coeff j (LP (p*N)) - coeff j (expand p hp0 (LP (p*N))) = dd p j := by
    intro j hj hjM
    rw [LP_c _ j hj hjM, dd]
    congr 1
    by_cases hd : p ∣ j
    · obtain ⟨t, rfl⟩ := hd
      have ht : 0 < t := Nat.pos_of_mul_pos_left hj
      rw [coeff_expand_mul, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos,
        LP_c _ t ht (le_trans (Nat.le_mul_of_pos_left _ hp.out.pos) hjM)]
    · rw [coeff_expand_of_not_dvd p hp0 _ hd, if_neg hd]
  have hQ0 : constantCoeff Q = 1 := by
    have h1 : constantCoeff F = 1 := by rw [hF, P_const]
    have h2 : constantCoeff Fi = 1 := by rw [hFi, constantCoeff_invOfUnit]; simp
    rw [hQ, map_mul, map_pow, h1, one_pow, one_mul, constantCoeff_expand, h2]

  obtain ⟨f, hf⟩ : ∃ f : ℚ⟦X⟧, f = PowerSeries.mk (Rc p) := ⟨_, rfl⟩
  have hf0 : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hf, coeff_mk]; simp [Rc]
  have hexp : ∀ j ≤ p*N, ((coeff j (Q^N) : ℤ) : ℚ)
      = coeff j (T (C ((p*N : ℕ):ℚ) * f) (p*N)) := by
    have hg0 : constantCoeff (C ((p*N : ℕ):ℚ) * f) = 0 := by rw [map_mul, hf0, mul_zero]
    refine uniq (fun i => ((p*N : ℕ):ℚ) * dd p i) _ _ (p*N) ?_ ?_ ?_
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_pow, hQ0,
        one_pow, T, map_sum, sum_range_succ']
      simp [hf0]
    · intro j hj
      have h00 : coeff 0 (expand p hp0 (LP (p*N))) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
          ← coeff_zero_eq_constantCoeff_apply, LP_zero]
      have := hQLD.rec (by rw [hLcoef, LP_zero, h00, sub_zero, mul_zero]) j
      have := congrArg (fun z : ℤ => (z:ℚ)) this
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at this
      rw [this]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_Icc] at hi
      rw [hLcoef, hLd i (by omega) (by omega)]
      push_cast; ring
    · intro j hj
      rw [T_rec _ hg0 _ j hj]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_Icc] at hi
      congr 1
      have : (i:ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
      rw [coeff_th, coeff_C_mul, hf, coeff_mk, Rc]; field_simp
  have hMdiv : p^k ∣ p*N := hM ▸ dvd_mul_left _ _
  have he : ∀ j, 0 < j → j ≤ p*N →
      Sm p (2*k) (((coeff j (Q^N) : ℤ) : ℚ) - ((p*N : ℕ):ℚ) * Rc p j) := by
    intro j hj hjM
    have h1 : 1 ≤ p*N := by omega
    obtain ⟨J, hJ⟩ : ∃ J, p*N = J+1 := ⟨p*N-1, by omega⟩
    have : ((coeff j (Q^N) : ℤ) : ℚ) - ((p*N : ℕ):ℚ) * Rc p j
        = ∑ r ∈ range J, ((p*N : ℕ):ℚ)^(r+2) / (r+2).factorial * coeff j (f^(r+2)) := by
      rw [hexp j hjM, T, map_sum]
      rw [sum_range_succ', show range (p*N) = range (J+1) from congrArg range hJ, sum_range_succ']
      have hz : coeff j (C (((0:ℕ).factorial:ℚ)⁻¹) * (C ((p*N : ℕ):ℚ) * f)^0) = 0 := by
        simp [coeff_one, hj.ne']
      have ho : coeff j (C (((0+1:ℕ).factorial:ℚ)⁻¹) * (C ((p*N : ℕ):ℚ) * f)^(0+1))
          = ((p*N : ℕ):ℚ) * Rc p j := by
        rw [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul,
          coeff_C_mul, hf, coeff_mk]
      rw [hz, ho, add_zero, add_sub_cancel_right]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul]
      ring
    rw [this]
    refine Sm_sum p _ _ fun r _ => ?_
    have hfi : ∀ i, Sm p 0 (coeff i f) := fun i => by rw [hf, coeff_mk]; exact Rc_int p i
    simpa using Sm_mul p (Sm_fact p k (r+2) hk hp3 (by omega) (p*N) hMdiv)
      (Sm_coeff_pow p f hfi (r+2) j)

  have hsum : coeff (p*N) (F^(p*N))
      = ∑ t ∈ range (N+1), coeff t (F^N) * coeff (p*(N-t)) (Q^N) := by
    rw [hsplit, coeff_mul]
    symm
    refine sum_bij_ne_zero (fun t _ _ => (p*t, p*(N-t))) ?_ ?_ ?_ ?_
    · intro t ht _
      rw [mem_range] at ht
      rw [HasAntidiagonal.mem_antidiagonal, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
    · intro a _ _ b _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (Prod.ext_iff.1 h).1
    · intro x hx hx0
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have hd : p ∣ x.1 := by
        by_contra hd
        exact hx0 (by rw [coeff_expand_of_not_dvd p hp0 _ hd, zero_mul])
      obtain ⟨t, ht⟩ := hd
      have htN : t ≤ N := Nat.le_of_mul_le_mul_left (by omega) hp.out.pos
      have h2 : x.2 = p*(N-t) := by rw [Nat.mul_sub]; omega
      refine ⟨t, mem_range.2 (by omega), ?_, ?_⟩
      · rwa [ht, h2, coeff_expand_mul] at hx0
      · exact Prod.ext ht.symm h2.symm
    · intro t _ _
      simp only [coeff_expand_mul]
  have hq : coeff 0 (Q^N) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hQ0, one_pow]
  rw [Int.modEq_comm, Int.modEq_iff_dvd, hsum, sum_range_succ, Nat.sub_self, mul_zero,
    hq, mul_one, add_sub_cancel_right]
  refine dvd_sum fun t ht => ?_
  rw [mem_range] at ht
  obtain ⟨s, hs, hts⟩ : ∃ s, 0 < s ∧ t + s = N := ⟨N - t, by omega, by omega⟩
  rw [show N - t = s by omega, ← Sm_iff]
  have hsM : p*s ≤ p*N := Nat.mul_le_mul_left _ (by omega)
  have hE := he (p*s) (Nat.mul_pos hp.out.pos hs) hsM
  have hsplit2 : ((coeff t (F^N) * coeff (p*s) (Q^N) : ℤ) : ℚ)
      = ((coeff t (F^N) : ℤ) : ℚ) * (((coeff (p*s) (Q^N) : ℤ) : ℚ) - ((p*N : ℕ):ℚ) * Rc p (p*s))
        + ((coeff t (F^N) : ℤ) : ℚ) * (((p*N : ℕ):ℚ) * Rc p (p*s)) := by
    push_cast; ring
  rw [hsplit2]
  refine Sm_add p (by simpa using Sm_mul p (Sm_int p _) hE) ?_
  obtain ⟨v, u, hu, hsu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs.ne' p hp.out.ne_one
  have hR : Sm p (v+1) (Rc p (p*s)) := hsu ▸ Rc_mul p v u hu
  have hMS : Sm p k (((p*N : ℕ)):ℚ) := by
    have := (Sm_iff p k ((p*N : ℕ):ℤ)).2 (by exact_mod_cast hMdiv)
    simpa only [Int.cast_natCast] using this
  have hb : Sm p (k-1-v) ((coeff t (F^N) : ℤ) : ℚ) := by
    by_cases hv : k-1 ≤ v
    · rw [Nat.sub_eq_zero_of_le hv]; exact Sm_int p _
    have hsplitpow : p^(k-1) = p^v * p^(k-1-v) := by
      rw [← pow_add]; congr 1; omega
    obtain ⟨w, hw⟩ : ∃ w, t = p^v * w ∧ ¬ p ∣ w := by
      have h1 : t + p^v * u = p^v * (n * p^(k-1-v)) := by
        rw [← hsu, hts, hN, hsplitpow]; ring
      have h2 : u ≤ n * p^(k-1-v) :=
        Nat.le_of_mul_le_mul_left (c := p^v) (by omega) (pow_pos hp.out.pos _)
      refine ⟨n * p^(k-1-v) - u, by rw [Nat.mul_sub]; omega, fun hd => hu ?_⟩
      have h3 : p ∣ n * p^(k-1-v) := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) _
      have := Nat.dvd_sub h3 hd
      rwa [Nat.sub_sub_self h2] at this
    have hrec := P_rec (p*N) N t (by omega)
    rw [← hF] at hrec
    refine Sm_cancel p (v := v) w hw.2 (y := ((t:ℤ) * coeff t (F^N) : ℤ)) ?_ ?_
    · have : (t:ℚ) = (p:ℚ)^v * w := by exact_mod_cast hw.1
      push_cast; rw [this]
    · rw [Sm_iff, hrec, show k-1-v+v = k-1 by omega]
      refine Dvd.dvd.mul_right ?_ _
      have : p^(k-1) ∣ N := hN ▸ dvd_mul_left _ _
      exact_mod_cast this
  exact Sm_mono p (Sm_mul p hb (Sm_mul p hMS hR)) (by omega)

end Sol

theorem solution : type_of% @_root_.OeisA255672.supercongruence := by
  intro p hp hp3 n k hn hk
  haveI : Fact p.Prime := ⟨hp⟩
  exact Sol.main p hp3 n k hn hk
