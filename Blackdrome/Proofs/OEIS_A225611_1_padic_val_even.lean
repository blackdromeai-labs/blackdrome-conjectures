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
import Blackdrome.Statements.OEIS_A225611_1

open Finset

namespace Sol

variable {p : ℕ} [Fact p.Prime]

noncomputable def tau (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤ_[p] :=
  ((WittVector.equiv p).toRingHom.toMonoidHom.comp (WittVector.teichmuller p)).comp
    (Units.coeHom (ZMod p))

lemma tau_inj : Function.Injective (tau p) := by
  intro a b h
  have h1 : WittVector.teichmuller p (a : ZMod p) = WittVector.teichmuller p (b : ZMod p) :=
    (WittVector.equiv p).injective h
  have h2 := congrArg (fun w => w.coeff 0) h1
  simp only [WittVector.teichmuller_coeff_zero] at h2
  exact Units.ext h2

lemma tau_pow_card (a : (ZMod p)ˣ) : tau p a ^ (p - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

def chi (a : ZMod p) : ℤ := quadraticChar (ZMod p) a

lemma leg_eq (a : ℤ) : OeisA225611.leg p a = chi (a : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h0 : a % (p : ℤ) = 0 ↔ (a : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have h1 : (∃ x ∈ Finset.range p, ((x : ℤ) ^ 2 - a) % (p : ℤ) = 0) ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨x, -, hx⟩
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      push_cast at hx
      exact ⟨(x : ZMod p), by rw [← sq]; exact (sub_eq_zero.mp hx).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hy, sq, sub_self]
  unfold OeisA225611.leg chi
  rw [quadraticChar_apply, quadraticCharFun]
  simp only [h0, h1]

lemma chi_abs (a : ZMod p) : |chi a| ≤ 1 := by
  unfold chi
  rw [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> simp

lemma sum_unit (F : (ZMod p)ˣ → ℤ) (hF : ∀ t, |F t| ≤ 1)
    (h0 : ((∑ t, F t : ℤ) : ℤ_[p]) ≠ 0) : IsUnit ((∑ t, F t : ℤ) : ℤ_[p]) := by
  have hp : p.Prime := Fact.out
  rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
  have hne : (∑ t, F t) ≠ 0 := by
    intro h; apply h0; rw [h]; simp
  have hle : |∑ t, F t| ≤ ((p - 1 : ℕ) : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun t _ => hF t)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units p]; simp
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hnd : ¬ (p : ℤ) ∣ ∑ t, F t := by
    intro hd
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)
    have := hp.pos
    omega
  have : Nat.Coprime p (∑ t, F t).natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hnd (Int.natCast_dvd.mpr h))
  rw [Int.gcd_comm]
  simpa [Int.gcd] using this

end Sol

open Sol in
public theorem solution : type_of% @_root_.OeisA225611.padic_val_even := by
  intro p hp hp2 c d hd hne
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
    rcases hp.odd_of_ne_two hp2 with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hdz : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hd
  set δ : (ZMod p)ˣ := Units.mk0 (d : ZMod p) hdz with hδ
  set g : (ZMod p)ˣ → ℤ := fun t => chi (1 + (c : ZMod p) * (t : ZMod p) + (d : ZMod p) * (t : ZMod p) ^ 2)
    with hg

  have hlt : ∀ i : Fin (p - 1), (((i : ℕ) + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro i h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    have := i.isLt
    omega
  let f : Fin (p - 1) → (ZMod p)ˣ := fun i => Units.mk0 _ (hlt i)
  have finj : Function.Injective f := by
    intro i j h
    have h' : (((i : ℕ) + 1 : ℕ) : ZMod p) = (((j : ℕ) + 1 : ℕ) : ZMod p) :=
      congrArg Units.val h
    rw [ZMod.natCast_eq_natCast_iff] at h'
    have hi := i.isLt
    have hj := j.isLt
    have := Nat.ModEq.eq_of_lt_of_lt h' (by omega) (by omega)
    exact Fin.ext (by omega)
  have fbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨finj, by rw [Fintype.card_fin, ZMod.card_units p]⟩
  let e := Equiv.ofBijective f fbij
  let A : Matrix (ZMod p)ˣ (ZMod p)ˣ ℤ := Matrix.of fun x y => g (y * x⁻¹)
  have hentry : ∀ i j, OeisA225611.M1 p c d i j = chi ((f i : ZMod p) ^ 2) * A (f i) (f j) := by
    intro i j
    have hx : (f i : ZMod p) ≠ 0 := (f i).ne_zero
    simp only [OeisA225611.M1, Matrix.of_apply, A, hg, leg_eq]
    unfold chi
    rw [← map_mul]
    congr 1
    have e1 : ∀ k : Fin (p-1), (f k : ZMod p) = ((k : ℕ) : ZMod p) + 1 := by
      intro k; simp [f]
    push_cast
    rw [← e1 i, ← e1 j]
    field_simp
  have hsq : ∀ x : (ZMod p)ˣ, chi ((x : ZMod p) ^ 2) = 1 := by
    intro x
    exact quadraticChar_sq_one' x.ne_zero
  have hdet : (OeisA225611.M1 p c d).det = A.det := by
    have : OeisA225611.M1 p c d = A.submatrix e e := by
      ext i j
      rw [hentry, hsq, one_mul]
      rfl
    rw [this, Matrix.det_submatrix_equiv_self]

  let lam : ℕ → ℤ_[p] := fun k => ∑ t, (g t : ℤ_[p]) * tau p t ^ k
  let B : Matrix (ZMod p)ˣ (ZMod p)ˣ ℤ_[p] := A.map (Int.castRingHom ℤ_[p])
  let V : Matrix (ZMod p)ˣ (Fin (p - 1)) ℤ_[p] := Matrix.of fun x k => tau p x ^ (k : ℕ)
  let W : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ_[p] := V.submatrix f id
  have hW : W.det ≠ 0 := by
    have : W = Matrix.vandermonde (fun i => tau p (f i)) := by
      ext i k; rfl
    rw [this, Matrix.det_vandermonde_ne_zero_iff]
    exact tau_inj.comp finj
  have heig : B.submatrix e e * W = W * Matrix.diagonal (fun k : Fin (p-1) => lam k) := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    show ∑ j, (g (f j * (f i)⁻¹) : ℤ_[p]) * tau p (f j) ^ (k : ℕ)
      = tau p (f i) ^ (k : ℕ) * lam k
    rw [fbij.sum_comp (fun y => (g (y * (f i)⁻¹) : ℤ_[p]) * tau p y ^ (k : ℕ))]
    rw [← Equiv.sum_comp (Equiv.mulRight (f i))]
    simp only [Equiv.coe_mulRight, mul_inv_cancel_right, map_mul, mul_pow, lam, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have hprod : (A.det : ℤ_[p]) = ∏ k ∈ range (p - 1), lam k := by
    have h1 := congrArg Matrix.det heig
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_submatrix_equiv_self,
      mul_comm W.det] at h1
    have h2 := mul_right_cancel₀ hW h1
    rw [Fin.prod_univ_eq_prod_range] at h2
    rw [← h2]
    exact (Int.castRingHom ℤ_[p]).map_det A
  have hA0 : (A.det : ℤ_[p]) ≠ 0 := by
    rw [← hdet]; exact_mod_cast hne

  have hgsym : ∀ t, g (δ * t)⁻¹ = chi (d : ZMod p) * g t := by
    intro t
    have ht : (t : ZMod p) ≠ 0 := t.ne_zero
    set s : (ZMod p)ˣ := (δ * t)⁻¹ with hs
    have hsv : (s : ZMod p) = ((d : ZMod p) * t)⁻¹ := by
      rw [hs, Units.val_inv_eq_inv_val, Units.val_mul, hδ, Units.val_mk0]
    have key : 1 + (c : ZMod p) * s + (d : ZMod p) * (s : ZMod p) ^ 2
        = (d : ZMod p) * (1 + (c : ZMod p) * t + (d : ZMod p) * (t : ZMod p) ^ 2)
          * (((d : ZMod p) * t)⁻¹) ^ 2 := by
      rw [hsv]; field_simp; ring
    simp only [hg]
    rw [key]
    unfold chi
    rw [map_mul, map_mul, quadraticChar_sq_one' (inv_ne_zero (mul_ne_zero hdz ht)), mul_one]
  have hpair : ∀ k, k ≤ p - 1 →
      lam k = ((chi (d : ZMod p) : ℤ_[p]) * tau p δ⁻¹ ^ k) * lam (p - 1 - k) := by
    intro k hk
    have hinv : ∀ t, tau p t⁻¹ ^ k = tau p t ^ (p - 1 - k) := by
      intro t
      have h1 : tau p t⁻¹ * tau p t = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc tau p t⁻¹ ^ k = tau p t⁻¹ ^ k * tau p t ^ (p - 1) := by
            rw [tau_pow_card, mul_one]
        _ = (tau p t⁻¹ * tau p t) ^ k * tau p t ^ (p - 1 - k) := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
        _ = _ := by rw [h1, one_pow, one_mul]
    simp only [lam]
    rw [← Equiv.sum_comp ((Equiv.mulLeft δ).trans (Equiv.inv _)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.inv_apply]
    rw [hgsym, mul_inv, map_mul, mul_pow, hinv t]
    push_cast
    ring
  have hchiu : IsUnit (chi (d : ZMod p) : ℤ_[p]) := by
    rcases quadraticChar_dichotomy hdz with h | h <;> simp [chi, h]
  have htauu : ∀ t, IsUnit (tau p t) := fun t => (Group.isUnit t).map (tau p)

  have hsplit : ∏ k ∈ range (p - 1), lam k
      = lam 0 * lam m * ((∏ k ∈ Ico 1 m, lam k) * ∏ k ∈ Ico 1 m, lam (p - 1 - k)) := by
    have hr : ∏ k ∈ Ico 1 m, lam (p - 1 - k) = ∏ k ∈ Ico (m+1) (p-1), lam k := by
      have := Finset.prod_Ico_reflect lam 1 (m := m) (n := p - 1 - 1 + 0) (by omega)
      have e1 : p - 1 - 1 + 0 + 1 - m = m := by omega
      have e2 : p - 1 - 1 + 0 + 1 - 1 = p - 1 - 1 := by omega
      have e3 : ∀ k ∈ Ico 1 m, lam (p - 1 - k) = lam (p - 1 - k) := fun _ _ => rfl
      refine Finset.prod_nbij' (fun k => p - 1 - k) (fun k => p - 1 - k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      all_goals intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico] at ha ⊢; omega
    rw [hr, Finset.range_eq_Ico,
      ← Finset.prod_Ico_consecutive lam (Nat.zero_le (m+1)) (by omega : m + 1 ≤ p - 1),
      Finset.prod_Ico_succ_top (Nat.zero_le m),
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < m)]
    simp only [zero_add]
    ring
  set Q := ∏ k ∈ Ico 1 m, lam (p - 1 - k) with hQ
  set U := ∏ k ∈ Ico 1 m, ((chi (d : ZMod p) : ℤ_[p]) * tau p δ⁻¹ ^ k) with hU
  have hUu : IsUnit U := by
    rw [hU]
    exact IsUnit.prod_iff.mpr (fun k _ => hchiu.mul ((htauu _).pow k))
  have hP : ∏ k ∈ Ico 1 m, lam k = U * Q := by
    rw [hU, hQ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k hk => hpair k ?_)
    rw [Finset.mem_Ico] at hk; omega
  have hfinal : (A.det : ℤ_[p]) = (lam 0 * lam m * U) * Q ^ 2 := by
    rw [hprod, hsplit, hP]; ring
  have hne' : lam 0 * lam m * U * Q ^ 2 ≠ 0 := hfinal ▸ hA0
  have hl0 : lam 0 ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hlm : lam m ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hQ0 : Q ≠ 0 := by
    intro h; apply hne'; rw [h]; ring
  have hu0 : IsUnit (lam 0) := by
    have h : lam 0 = ((∑ t, g t : ℤ) : ℤ_[p]) := by
      simp [lam]
    rw [h] at hl0 ⊢
    exact sum_unit g (fun t => chi_abs _) hl0
  have htm : ∀ t : (ZMod p)ˣ, tau p t ^ m = (chi (t : ZMod p) : ℤ_[p]) := by
    intro t
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hcard : Fintype.card (ZMod p) / 2 = m := by rw [ZMod.card]; omega
    have heu : (chi (t : ZMod p) : ZMod p) = (t : ZMod p) ^ m := by
      have := quadraticChar_eq_pow_of_char_ne_two' hchar (t : ZMod p)
      rw [hcard] at this
      exact this
    rcases quadraticChar_dichotomy (t.ne_zero) with h | h
    · have h' : chi (t : ZMod p) = 1 := h
      rw [h'] at heu ⊢
      have : t ^ m = 1 := by
        ext; push_cast; rw [← heu]; simp
      rw [← map_pow, this, map_one]; simp
    · have h' : chi (t : ZMod p) = -1 := h
      rw [h'] at heu ⊢
      have hsq1 : (tau p t ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← hm, tau_pow_card]
      rcases sq_eq_one_iff.mp hsq1 with h1 | h1
      · exfalso
        have : t ^ m = 1 := by
          apply tau_inj
          rw [map_pow, h1, map_one]
        have h2 : (t : ZMod p) ^ m = 1 := by
          rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
        rw [h2] at heu
        push_cast at heu
        exact Ring.neg_one_ne_one_of_char_ne_two hchar heu
      · rw [h1]; simp
  have hum : IsUnit (lam m) := by
    have h : lam m = ((∑ t : (ZMod p)ˣ, g t * chi (t : ZMod p) : ℤ) : ℤ_[p]) := by
      simp only [lam, htm]
      push_cast; rfl
    rw [h] at hlm ⊢
    refine sum_unit _ (fun t => ?_) hlm
    rw [abs_mul]
    exact mul_le_one₀ (chi_abs _) (abs_nonneg _) (chi_abs _)
  have hunit : IsUnit (lam 0 * lam m * U) := (hu0.mul hum).mul hUu
  have hval : ∀ u : ℤ_[p], IsUnit u → u.valuation = 0 := by
    intro u hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hu0' : u ≠ 0 := left_ne_zero_of_mul_eq_one hv
    have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one hv
    have := congrArg PadicInt.valuation hv
    rw [PadicInt.valuation_mul hu0' hv0, PadicInt.valuation_one] at this
    omega
  have hv : (A.det : ℤ_[p]).valuation = 2 * Q.valuation := by
    rw [hfinal, PadicInt.valuation_mul hunit.ne_zero (pow_ne_zero _ hQ0), hval _ hunit,
      PadicInt.valuation_pow, zero_add]
  have hconv : (A.det : ℤ_[p]).valuation = padicValInt p A.det := by
    have h := Padic.valuation_intCast (p := p) A.det
    rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
    exact_mod_cast h
  rw [hdet]
  exact ⟨Q.valuation, by omega⟩
