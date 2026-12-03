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
import FormalConjecturesUtil
import Blackdrome.Statements.OEIS_A193438_1

open PowerSeries Finset

namespace Sol

noncomputable def c (n : ℕ) : ℚ := (OeisA193438.a n : ℚ) / n.factorial

noncomputable def f : ℚ⟦X⟧ := PowerSeries.mk c

def w : ℚ⟦X⟧ := PowerSeries.mk fun i => if 4 ∣ i then 1 else 0

noncomputable def g (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if m % 4 = 1 ∧ ¬ p ∣ m then (m : ℚ)⁻¹ else 0

lemma c_zero : c 0 = 1 := by
  simp [c, OeisA193438.a]

lemma c_rec (n : ℕ) : c (n + 1) * (n + 1) = ∑ k ∈ range (n / 4 + 1), c (n - 4 * k) := by
  have h : (OeisA193438.a (n+1) : ℚ) =
      ∑ k ∈ range (n / 4 + 1), (n.factorial : ℚ) * c (n - 4 * k) := by
    rw [OeisA193438.a, ← Fin.sum_univ_eq_sum_range (fun k => (n.factorial : ℚ) * c (n - 4 * k))]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 4 * k.1 ≤ n := by have := k.2; omega
    rw [dif_pos hk]
    have := Nat.choose_mul_factorial_mul_factorial hk
    have h2 : ((n.choose (4*k.1) : ℚ)) * (4*k.1).factorial * (n - 4*k.1).factorial
        = n.factorial := by exact_mod_cast this
    unfold c
    rw [← h2]
    have : ((n - 4*k.1).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [← Finset.mul_sum] at h
  unfold c at h ⊢
  rw [h, Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

lemma w_mul_coeff (n : ℕ) : coeff n (w * f) = ∑ k ∈ range (n / 4 + 1), c (n - 4 * k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [w, f, coeff_mk, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ => 4 * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range, mem_filter] at hk ⊢
    omega
  · intro x _ y _ h; omega
  · intro b hb
    simp only [mem_range, mem_filter] at hb
    refine ⟨b / 4, ?_, ?_⟩
    · simp only [mem_range]; omega
    · omega
  · intros; rfl

lemma f_deriv : d⁄dX ℚ f = w * f := by
  ext n
  rw [coeff_derivative, w_mul_coeff, ← c_rec]
  simp [f]

lemma uniq (u y z : ℚ⟦X⟧) (hy : d⁄dX ℚ y = u * y) (hz : d⁄dX ℚ z = u * z)
    (h0 : coeff 0 y = coeff 0 z) : y = z := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have e : coeff n (d⁄dX ℚ y) = coeff n (d⁄dX ℚ z) := by
        rw [hy, hz, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hx
        rw [ih x.2 (by omega)]
      rw [coeff_derivative, coeff_derivative] at e
      have : (n : ℚ) + 1 ≠ 0 := by positivity
      exact mul_right_cancel₀ this e

section
variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def E : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst ((p : ℚ⟦X⟧) * g p)

lemma g0 : constantCoeff ((p : ℚ⟦X⟧) * g p) = 0 := by
  rw [map_mul]
  have : constantCoeff (g p) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [g]
  rw [this, mul_zero]

lemma hsub : HasSubst ((p : ℚ⟦X⟧) * g p) := HasSubst.of_constantCoeff_zero' (g0 p)

lemma E_coeff (n : ℕ) : coeff n (E p) =
    ∑ᶠ d : ℕ, ((p : ℚ) ^ d / d.factorial) * coeff n (g p ^ d) := by
  rw [E, coeff_subst' (hsub p)]
  refine finsum_congr fun d => ?_
  rw [mul_pow, coeff_exp]
  have : ((p : ℚ⟦X⟧)) ^ d = C ((p:ℚ)^d) := by rw [map_pow, map_natCast]
  rw [this, coeff_C_mul]
  rw [show ∀ x : ℚ, algebraMap ℚ ℚ x = x from fun _ => rfl]
  ring

lemma pow_g_zero (n d : ℕ) (h : n < d) : coeff n (g p ^ d) = 0 := by
  have hX : (X : ℚ⟦X⟧) ∣ g p := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]; simp [g]
  exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX d) n h

lemma E_coeff' (n : ℕ) : coeff n (E p) =
    ∑ d ∈ range (n+1), ((p : ℚ) ^ d / d.factorial) * coeff n (g p ^ d) := by
  rw [E_coeff]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hd
  simp only
  rw [pow_g_zero p n d (by omega), mul_zero]

noncomputable def S : Subring ℚ :=
  (PadicInt.subring p).comap (Rat.castHom ℚ_[p])

lemma mem_S (q : ℚ) : q ∈ S p ↔ ‖(q : ℚ_[p])‖ ≤ 1 := Iff.rfl

lemma inv_mem_S (m : ℕ) (h : ¬ p ∣ m) : (m : ℚ)⁻¹ ∈ S p := by
  rw [mem_S]
  have : ‖(m : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr h
  push_cast
  rw [norm_inv, this, inv_one]

lemma g_pow_mem (d n : ℕ) : coeff n (g p ^ d) ∈ S p := by
  have : ∃ G : (S p)⟦X⟧, PowerSeries.map (S p).subtype G = g p := by
    have h : ∀ m, coeff m (g p) ∈ S p := by
      intro m
      simp only [g, coeff_mk]
      split_ifs with h
      · exact inv_mem_S p m h.2
      · exact zero_mem _
    refine ⟨PowerSeries.mk fun m => ⟨_, h m⟩, ?_⟩
    ext m
    simp
  obtain ⟨G, hG⟩ := this
  rw [← hG, ← map_pow, coeff_map]
  exact (coeff n (G ^ d)).2

lemma coef_bound (d : ℕ) (hd : d ≠ 0) : ((p:ℚ)^d / d.factorial) / p ∈ S p := by
  rw [mem_S]
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hv : padicValNat p d.factorial < d := by
    have h1 := sub_one_mul_padicValNat_factorial (p := p) d
    have h2 : 0 < (p.digits d).sum := by
      have hne : p.digits d ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hd
      have := Nat.getLast_digit_ne_zero p hd
      have hm := List.getLast_mem hne
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero this) (List.le_sum_of_mem hm)
    have h3 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    have h4 : padicValNat p d.factorial ≤ (p-1) * padicValNat p d.factorial :=
      Nat.le_mul_of_pos_left _ h3
    omega
  have hf : (d.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have hnf : ‖(d.factorial : ℚ_[p])‖ = (p:ℝ) ^ (-(padicValNat p d.factorial : ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hf, Padic.valuation_natCast]
  push_cast
  rw [norm_div, norm_div, norm_pow, Padic.norm_p, hnf]
  have hpr : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpr0 : (p:ℝ) ≠ 0 := by positivity
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_sub₀ hpr0, ← zpow_neg_one, ← zpow_sub₀ hpr0]
  apply zpow_le_one_of_nonpos₀ hpr.le
  omega

lemma E_div_mem (n : ℕ) (hn : n ≠ 0) : coeff n (E p) / p ∈ S p := by
  rw [E_coeff', Finset.sum_div]
  refine sum_mem fun d _ => ?_
  by_cases hd : d = 0
  · subst hd
    rw [pow_zero (g p), coeff_one, if_neg hn, mul_zero, zero_div]
    exact zero_mem _
  · rw [mul_div_right_comm]
    exact mul_mem (coef_bound p d hd) (g_pow_mem p d n)

lemma E_zero : coeff 0 (E p) = 1 := by
  rw [E_coeff']
  simp

variable (h4 : p % 4 = 1)
include h4

lemma g_deriv : d⁄dX ℚ (g p) = w - X ^ (p - 1) * expand p hp.out.ne_zero w := by
  ext j
  have hp1 := hp.out.one_lt
  have hlhs : coeff j (d⁄dX ℚ (g p)) = if 4 ∣ j ∧ ¬ p ∣ (j+1) then 1 else 0 := by
    rw [coeff_derivative]
    simp only [g, coeff_mk]
    have : (j+1) % 4 = 1 ↔ 4 ∣ j := by omega
    simp only [this]
    split_ifs
    · have : (j : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    · simp
  have hrhs : coeff j (X ^ (p - 1) * expand p hp.out.ne_zero w)
      = if 4 ∣ j ∧ p ∣ (j+1) then 1 else 0 := by
    rw [coeff_X_pow_mul']
    by_cases hd : p ∣ (j+1)
    · obtain ⟨t, ht⟩ := hd
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
      rw [Nat.mul_succ] at ht
      have hle : p - 1 ≤ j := by omega
      have hsub : j - (p-1) = p * s := by omega
      rw [if_pos hle, hsub, coeff_expand_mul]
      have hmod : (p * s) % 4 = s % 4 := by
        rw [Nat.mul_mod, h4, one_mul, Nat.mod_mod]
      have : 4 ∣ s ↔ 4 ∣ j := by omega
      have hd' : p ∣ j + 1 := ⟨s+1, by rw [Nat.mul_succ]; omega⟩
      simp only [w, coeff_mk, this, hd', and_true]
    · rw [if_neg (show ¬ (4 ∣ j ∧ p ∣ (j+1)) from fun h => hd h.2)]
      split_ifs with hle
      · rw [coeff_expand_of_not_dvd]
        intro h
        apply hd
        have : j + 1 = (j - (p-1)) + p := by omega
        rw [this]
        exact dvd_add h dvd_rfl
      · rfl
  rw [map_sub, hlhs, hrhs]
  simp only [w, coeff_mk]
  by_cases h1 : 4 ∣ j <;> by_cases h2 : p ∣ (j+1) <;> simp [h1, h2]

lemma main_id : f ^ p = expand p hp.out.ne_zero f * E p := by
  have hp0 := hp.out.ne_zero
  apply uniq ((p : ℚ⟦X⟧) * w)
  · rw [derivative_pow, f_deriv]
    have : f ^ p = f ^ (p-1) * f := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  · have hE : d⁄dX ℚ (E p) = E p * ((p : ℚ⟦X⟧) * d⁄dX ℚ (g p)) := by
      rw [E, derivative_subst (hsub p), derivative_exp]
      congr 1
      rw [Derivation.leibniz]
      simp
    have hF : d⁄dX ℚ (expand p hp0 f)
        = (p : ℚ⟦X⟧) * X ^ (p-1) * expand p hp0 w * expand p hp0 f := by
      have hX : HasSubst ((X : ℚ⟦X⟧) ^ p) := HasSubst.X_pow hp0
      rw [expand_apply, expand_apply, derivative_subst hX, f_deriv,
        subst_mul hX, derivative_pow, derivative_X]
      ring
    rw [Derivation.leibniz, hE, hF, g_deriv p h4]
    simp only [smul_eq_mul]
    ring
  · have h1 : constantCoeff f = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; simp [f, c_zero]
    have h2 : constantCoeff (E p) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact E_zero p
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_pow, map_mul,
      constantCoeff_expand, h1, h2, one_pow, mul_one]

lemma c_mem (n : ℕ) : c n ∈ S p := by
  have hp0 := hp.out.ne_zero
  have hp1 := hp.out.one_lt
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn; rw [c_zero]; exact one_mem _
    let t : ℕ → S p := fun m => if h : m < n then ⟨c m, ih m h⟩ else 0
    let T : Polynomial (S p) := ∑ m ∈ range n, Polynomial.monomial m (t m)
    have hT : ∀ m, T.coeff m = t m := by
      intro m
      simp only [T, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (range n) m]
      split_ifs with h
      · rfl
      · simp only [mem_range] at h
        simp [t, h]

    let φ : S p →+* ℤ_[p] :=
      { toFun := fun q => ⟨((q : ℚ) : ℚ_[p]), q.2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun a b => Subtype.ext (Rat.cast_mul (α := ℚ_[p]) a.1 b.1)
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b => Subtype.ext (Rat.cast_add (α := ℚ_[p]) a.1 b.1) }
    let ψ : S p →+* ZMod p := PadicInt.toZMod.comp φ
    have frob : (T ^ p).map ψ = Polynomial.expand (ZMod p) p (T.map ψ) := by
      rw [Polynomial.map_pow, ZMod.expand_card]
    have frobc := congrArg (fun q => Polynomial.coeff q n) frob
    simp only [Polynomial.coeff_map, Polynomial.coeff_expand hp.out.pos] at frobc
    set r : S p := (T^p).coeff n - (if p ∣ n then T.coeff (n/p) else 0) with hr
    have hr0 : ψ r = 0 := by
      rw [hr, map_sub, frobc, apply_ite ψ, map_zero, sub_self]
    have hrdiv : (r : ℚ) / p ∈ S p := by
      have : φ r ∈ Ideal.span {(p : ℤ_[p])} := by
        rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
        exact hr0
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp this
      rw [mem_S]
      have hy' : (((r : ℚ)) : ℚ_[p]) = (p : ℚ_[p]) * (y : ℚ_[p]) := by
        have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hy
        exact this.trans (by simp)
      have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp0
      push_cast
      rw [hy', mul_div_cancel_left₀ _ hpq]
      exact y.2

    set Tq : ℚ⟦X⟧ := ((T.map (S p).subtype : Polynomial ℚ) : ℚ⟦X⟧) with hTq
    have hTc : ∀ m, coeff m Tq = if m < n then c m else 0 := by
      intro m
      rw [hTq, Polynomial.coeff_coe, Polynomial.coeff_map, hT]
      by_cases h : m < n <;> simp [t, h]
    have hdvd : (X : ℚ⟦X⟧) ^ n ∣ f - Tq := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, hTc, if_pos hm]; simp [f]
    obtain ⟨R, hR⟩ := hdvd
    have hR0 : constantCoeff R = c n := by
      have := congrArg (coeff n) hR
      rw [map_sub, hTc, if_neg (lt_irrefl n), sub_zero] at this
      have e : coeff n (X ^ n * R) = coeff 0 R := by
        have := coeff_X_pow_mul R n 0
        rwa [zero_add] at this
      rw [e, coeff_zero_eq_constantCoeff_apply] at this
      rw [← this]; simp [f]
    have hfp : coeff n (f ^ p) = coeff n (Tq ^ p) + p * c n := by
      have hf : f = Tq + X ^ n * R := by rw [← hR]; ring
      have key : (X : ℚ⟦X⟧) ^ (n+1) ∣ f ^ p - (Tq ^ p + (p : ℚ⟦X⟧) * Tq ^ (p-1) * (X^n * R)) := by
        have h2 : (X^n * R)^2 ∣ (Tq + X^n*R)^p - (Tq^p + (p : ℚ⟦X⟧) * Tq^(p-1) * (X^n*R)) := by
          have := (Polynomial.X ^ p : Polynomial ℚ⟦X⟧).binomExpansion Tq (X^n*R)
          obtain ⟨k, hk⟩ := this
          simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
            Polynomial.eval_mul, Polynomial.eval_C] at hk
          refine ⟨k, ?_⟩
          rw [hk]; ring
        rw [← hf] at h2
        refine dvd_trans ?_ h2
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
      have := X_pow_dvd_iff.mp key n (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [this, map_add]
      congr 1
      have e : (p : ℚ⟦X⟧) * Tq ^ (p-1) * (X^n * R) = X^n * (C (p:ℚ) * (Tq^(p-1) * R)) := by
        rw [map_natCast]; ring
      have e2 := coeff_X_pow_mul (C (p:ℚ) * (Tq^(p-1) * R)) n 0
      rw [zero_add] at e2
      rw [e, e2, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_pow, constantCoeff_C, hR0]
      have : constantCoeff Tq = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hTc, if_pos (by omega), c_zero]
      rw [this, one_pow, one_mul]
    have hTp : coeff n (Tq ^ p) = (((T^p).coeff n : S p) : ℚ) := by
      rw [hTq, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_pow,
        Polynomial.coeff_map]
      rfl

    have hex : ∀ i, i ≤ n → coeff i (expand p hp0 f) ∈ S p := by
      intro i hi
      by_cases h : p ∣ i
      · obtain ⟨k, rfl⟩ := h
        rw [coeff_expand_mul]
        simp only [f, coeff_mk]
        apply ih
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp1
          omega
      · rw [coeff_expand_of_not_dvd _ _ _ h]; exact zero_mem _
    have hrhs : (coeff n (f^p) - coeff n (expand p hp0 f)) / p ∈ S p := by
      rw [main_id p h4, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Nat.sub_self, E_zero, mul_one, add_sub_cancel_right,
        Finset.sum_div]
      refine sum_mem fun i hi => ?_
      rw [mem_range] at hi
      rw [mul_div_assoc]
      exact mul_mem (hex i hi.le) (E_div_mem p (n-i) (by omega))
    have hexn : coeff n (expand p hp0 f)
        = (((if p ∣ n then T.coeff (n/p) else 0 : S p)) : ℚ) := by
      split_ifs with h
      · obtain ⟨k, hk⟩ := h
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | h
          · omega
          · exact h
        have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp1
        have hkn : k < n := by omega
        have : n / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.out.pos]
        rw [this, hT]
        conv_lhs => rw [hk]
        rw [coeff_expand_mul]
        simp [t, hkn, f]
      · rw [coeff_expand_of_not_dvd _ _ _ h]; simp
    have final : c n = (coeff n (f^p) - coeff n (expand p hp0 f)) / p - (r : ℚ) / p := by
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
      rw [hfp, hTp, hexn, hr]
      push_cast
      field_simp
      ring
    rw [final]
    exact sub_mem hrhs hrdiv

end

end Sol

theorem solution : type_of% @_root_.OeisA193438.a193438_dvd := by
  intro p n hp h4
  haveI : Fact p.Prime := ⟨hp⟩
  have hc := Sol.c_mem p h4 n
  rw [Sol.mem_S] at hc
  have hfac : p ^ (n / p) ∣ n.factorial := by
    have h1 : p ^ (n/p) ∣ (p * (n/p)).factorial := by
      rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
      omega
    exact h1.trans (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
  have hnorm : ‖((OeisA193438.a n : ℤ) : ℚ_[p])‖ ≤ (p:ℝ) ^ (-(n/p : ℕ) : ℤ) := by
    have e : ((OeisA193438.a n : ℤ) : ℚ_[p]) = ((Sol.c n : ℚ) : ℚ_[p]) * ((n.factorial : ℤ) : ℚ_[p]) := by
      have : (OeisA193438.a n : ℚ) = Sol.c n * n.factorial := by
        unfold Sol.c
        have : (n.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      have := congrArg (fun q : ℚ => (q : ℚ_[p])) this
      simpa using this
    rw [e, norm_mul]
    have h2 : ‖((n.factorial : ℤ) : ℚ_[p])‖ ≤ (p:ℝ) ^ (-(n/p : ℕ) : ℤ) := by
      rw [Padic.norm_int_le_pow_iff_dvd]
      exact_mod_cast hfac
    calc _ ≤ 1 * (p:ℝ) ^ (-(n/p : ℕ) : ℤ) :=
          mul_le_mul hc h2 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [Padic.norm_int_le_pow_iff_dvd] at hnorm
  exact_mod_cast hnorm
