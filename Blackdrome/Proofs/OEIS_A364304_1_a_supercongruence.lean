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

public import Blackdrome.Statements.OEIS_A364304_1
import Blackdrome.Statements.OEIS_A364304_1

open Finset

namespace Sol

def S (p b : ℕ) : Finset ℕ := (range (b * p)).filter (fun i => ¬ p ∣ i)

lemma mem_S {p b i : ℕ} : i ∈ S p b ↔ i < b * p ∧ ¬ p ∣ i := by
  simp [S]

lemma unit_of_not_dvd {p M i : ℕ} (hp : p.Prime) (h : ¬ p ∣ i) :
    (i : ZMod (p ^ M)) * (i : ZMod (p ^ M))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one i (Nat.Coprime.pow_right M ((hp.coprime_iff_not_dvd.2 h).symm))

lemma prod_split (p b : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ i ∈ range (b * p), f (1 + i) = (∏ i ∈ S p b, f i) * ∏ j ∈ range b, f (p * (1 + j)) := by
  have h1 : ∏ i ∈ range (b * p), f (1 + i) = ∏ i ∈ Ico 1 (b * p + 1), f i := by
    rw [prod_Ico_eq_prod_range]; simp
  rw [h1, ← prod_filter_mul_prod_filter_not (Ico 1 (b * p + 1)) (fun i => ¬ p ∣ i)]
  congr 1
  · apply prod_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_filter, mem_Ico, mem_S]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h3⟩
      rcases Nat.lt_or_ge i (b * p) with h | h
      · exact h
      · have : i = b * p := by omega
        exact absurd (this ▸ dvd_mul_left p b) h3
    · rintro ⟨h2, h3⟩
      refine ⟨⟨?_, by omega⟩, h3⟩
      rcases Nat.eq_zero_or_pos i with h | h
      · exact absurd (h ▸ dvd_zero p) h3
      · exact h
  · symm
    refine prod_bij (fun j _ => p * (1 + j)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [mem_range] at hj
      simp only [mem_filter, mem_Ico, not_not]
      have : p * (1 + j) ≤ p * b := Nat.mul_le_mul_left p (by omega)
      have : 0 < p * (1 + j) := Nat.mul_pos hp (by omega)
      refine ⟨⟨by omega, by rw [Nat.mul_comm b p]; omega⟩, dvd_mul_right _ _⟩
    · intro j _ k _ h
      have := Nat.eq_of_mul_eq_mul_left hp h
      omega
    · intro i hi
      simp only [mem_filter, mem_Ico, not_not] at hi
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hi
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      have hkb : k ≤ b := by
        have : p * k ≤ p * b := by rw [Nat.mul_comm p b]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      refine ⟨k - 1, mem_range.2 (by omega), ?_⟩
      congr 1; omega

lemma choose_identity (p b d : ℕ) (hp : 0 < p) :
    Nat.choose ((b + d) * p) (b * p) * ∏ i ∈ S p b, i
      = Nat.choose (b + d) b * ∏ i ∈ S p b, (d * p + i) := by
  have key : ∀ m k : ℕ, ∏ i ∈ range k, (m + (1 + i)) = k.factorial * Nat.choose (m + k) k := by
    intro m k
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => by ring)
  have h1 := key (d * p) (b * p)
  have h2 := key 0 (b * p)
  have h3 := key d b
  have h4 := key 0 b
  rw [prod_split p b hp (fun i => d * p + i)] at h1
  rw [prod_split p b hp (fun i => 0 + i)] at h2
  simp only [zero_add, Nat.choose_self, mul_one] at h2 h4
  have e1 : ∏ j ∈ range b, (d * p + p * (1 + j)) = p ^ b * ∏ j ∈ range b, (d + (1 + j)) := by
    rw [show p ^ b = ∏ _j ∈ range b, p by simp, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => by ring)
  have e2 : ∏ j ∈ range b, (p * (1 + j)) = p ^ b * b.factorial := by
    rw [← h4, show p ^ b = ∏ _j ∈ range b, p by simp, ← prod_mul_distrib]
  rw [e1, h3] at h1
  rw [e2] at h2
  have c1 : d * p + b * p = (b + d) * p := by ring
  have c2 : d + b = b + d := by ring
  rw [c1, c2, ← h2] at h1
  have hne : p ^ b * b.factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne') (Nat.factorial_ne_zero _)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
  calc p ^ b * b.factorial * (Nat.choose ((b + d) * p) (b * p) * ∏ i ∈ S p b, i)
      = (∏ i ∈ S p b, i) * (p ^ b * b.factorial) * Nat.choose ((b + d) * p) (b * p) := by ring
    _ = (∏ i ∈ S p b, (d * p + i)) * (p ^ b * (b.factorial * Nat.choose (b + d) b)) := h1.symm
    _ = _ := by ring

lemma sum_units_sq (p e : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) [NeZero (p ^ e)] :
    ∑ u : (ZMod (p ^ e))ˣ, ((u : ZMod (p ^ e))) ^ 2 = 0 := by
  have cop : ∀ k : ℕ, 0 < k → k < p → IsUnit (k : ZMod (p ^ e)) := by
    intro k hk hkp
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right e
      ((hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hk hkp)).symm)
  obtain ⟨two, h2⟩ := cop 2 (by omega) (by omega)
  have h3 := cop 3 (by omega) (by omega)
  set T := ∑ u : (ZMod (p ^ e))ˣ, ((u : ZMod (p ^ e))) ^ 2 with hT
  have : T = 4 * T := by
    conv_lhs => rw [hT, ← Equiv.sum_comp (Equiv.mulLeft two)]
    rw [hT, mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    simp only [Equiv.coe_mulLeft, Units.val_mul, h2]
    push_cast; ring
  have : ((3 : ℕ) : ZMod (p ^ e)) * T = 0 := by
    push_cast
    linear_combination -this
  exact h3.mul_right_eq_zero.1 this

lemma sum_block (p e : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (he : 1 ≤ e) (m : ℕ) :
    ∑ i ∈ (range (m * p ^ e)).filter (fun i => ¬ p ∣ i),
      ((i : ZMod (p ^ e))⁻¹) ^ 2 = 0 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have base : ∑ i ∈ range (p ^ e), (if ¬ p ∣ i then ((i : ZMod (p ^ e))⁻¹) ^ 2 else 0) = 0 := by
    rw [← sum_filter, ← sum_units_sq p e hp h5]
    symm
    have cop : ∀ i : ℕ, ¬ p ∣ i → Nat.Coprime i (p ^ e) := fun i h =>
      Nat.Coprime.pow_right e ((hp.coprime_iff_not_dvd.2 h).symm)
    refine sum_bij (fun u _ => ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).val) ?_ ?_ ?_ ?_
    · intro u _
      rw [mem_filter, mem_range]
      refine ⟨ZMod.val_lt _, fun h => ?_⟩
      have c := ZMod.val_coe_unit_coprime u⁻¹
      have := Nat.Coprime.coprime_dvd_left h c
      have := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : e ≠ 0)) this
      exact hp.one_lt.ne' ((Nat.coprime_self p).1 this)
    · intro u _ v _ h
      have := ZMod.val_injective _ h
      exact inv_injective (Units.ext this)
    · intro i hi
      rw [mem_filter, mem_range] at hi
      refine ⟨(ZMod.unitOfCoprime i (cop i hi.2))⁻¹, mem_univ _, ?_⟩
      simp only [inv_inv, ZMod.coe_unitOfCoprime]
      exact ZMod.val_cast_of_lt hi.1
    · intro u _
      simp only [ZMod.natCast_zmod_val, ZMod.inv_coe_unit, inv_inv]
  rw [sum_filter]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, zero_add]
    refine Eq.trans (sum_congr rfl (fun i _ => ?_)) base
    have hd : p ∣ m * p ^ e := Dvd.dvd.mul_left (dvd_pow_self p (by omega : e ≠ 0)) m
    have hc : ((m * p ^ e + i : ℕ) : ZMod (p ^ e)) = (i : ZMod (p ^ e)) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    simp only [Nat.dvd_add_right hd, hc]

lemma prod_one_add {R ι : Type*} [CommRing R] (X : R) (hX : X * X = 0) (t : ι → R)
    (s : Finset ι) : ∏ i ∈ s, (1 + X * t i) = 1 + X * ∑ i ∈ s, t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (t a * ∑ i ∈ s, t i) * hX

lemma core (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (b d α β γ m : ℕ)
    (hα : p ^ α ∣ b + d) (hb : b = m * p ^ β) (hγ : p ^ γ ∣ d) (hβγ : β ≤ γ) :
    ((∏ i ∈ S p b, (d * p + i) : ℕ) : ZMod (p ^ (3 + α + β + γ)))
      = ((∏ i ∈ S p b, i : ℕ) : ZMod (p ^ (3 + α + β + γ))) := by
  set M := 3 + α + β + γ with hM
  haveI : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set c : ZMod (p ^ M) := ((d * p : ℕ) : ZMod (p ^ M)) with hc
  set inv : ℕ → ZMod (p ^ M) := fun i => (i : ZMod (p ^ M))⁻¹ with hinv
  set P := ∏ i ∈ S p b, (1 + c * inv i) with hP
  have hRQ : ((∏ i ∈ S p b, (d * p + i) : ℕ) : ZMod (p ^ M))
      = ((∏ i ∈ S p b, i : ℕ) : ZMod (p ^ M)) * P := by
    rw [hP, Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl (fun i hi => ?_)
    have u := unit_of_not_dvd (M := M) hp (mem_S.1 hi).2
    rw [Nat.cast_add, ← hc]
    simp only [hinv]
    linear_combination (-c) * u
  have hrefl : ∀ i ∈ S p b, b * p - i ∈ S p b := by
    intro i hi
    rw [mem_S] at hi ⊢
    have hi0 : 0 < i := Nat.pos_of_ne_zero (fun h => hi.2 (h ▸ dvd_zero p))
    refine ⟨by omega, fun h => hi.2 ?_⟩
    have := Nat.dvd_sub (dvd_mul_left p b) h
    rwa [Nat.sub_sub_self hi.1.le] at this
  have hP' : P = ∏ i ∈ S p b, (1 + c * inv (b * p - i)) := by
    rw [hP]
    refine prod_nbij' (fun i => b * p - i) (fun i => b * p - i) hrefl hrefl ?_ ?_ ?_
    · intro i hi
      have := (mem_S.1 hi).1
      omega
    · intro i hi
      have := (mem_S.1 hi).1
      omega
    · intro i hi
      have := (mem_S.1 hi).1
      simp only [Nat.sub_sub_self this.le]
  set X : ZMod (p ^ M) := ((d * p * ((b + d) * p) : ℕ) : ZMod (p ^ M)) with hXdef
  have hXdvd : p ^ (2 + α + γ) ∣ d * p * ((b + d) * p) := by
    have : p ^ (2 + α + γ) = p ^ γ * p * (p ^ α * p) := by ring
    rw [this]
    exact mul_dvd_mul (mul_dvd_mul hγ dvd_rfl) (mul_dvd_mul hα dvd_rfl)
  have hXX : X * X = 0 := by
    rw [hXdef, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine dvd_trans ?_ (mul_dvd_mul hXdvd hXdvd)
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  set t : ℕ → ZMod (p ^ M) := fun i => inv i * inv (b * p - i) with ht
  have hsq : P * P = 1 + X * ∑ i ∈ S p b, t i := by
    rw [← prod_one_add X hXX]
    nth_rewrite 2 [hP']
    rw [hP, ← prod_mul_distrib]
    refine prod_congr rfl (fun i hi => ?_)
    have u := unit_of_not_dvd (M := M) hp (mem_S.1 hi).2
    have v := unit_of_not_dvd (M := M) hp (mem_S.1 (hrefl i hi)).2
    have hsum : (i : ZMod (p ^ M)) + ((b * p - i : ℕ) : ZMod (p ^ M))
        = (b : ZMod (p ^ M)) * p := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (mem_S.1 hi).1.le, Nat.cast_mul]
    have hX' : X = c * (c + (b : ZMod (p ^ M)) * p) := by
      rw [hXdef, hc]; push_cast; ring
    simp only [ht, hinv]
    rw [hX', ← hsum]
    set x : ZMod (p ^ M) := (i : ZMod (p ^ M))
    set y : ZMod (p ^ M) := ((b * p - i : ℕ) : ZMod (p ^ M))
    linear_combination (-(c * y⁻¹)) * u + (-(c * x⁻¹)) * v
  have hXT : X * ∑ i ∈ S p b, t i = 0 := by
    have hle : β + 1 ≤ M := by omega
    have hdv : p ^ (β + 1) ∣ p ^ M := pow_dvd_pow p hle
    let φ := ZMod.castHom hdv (ZMod (p ^ (β + 1)))
    set T := ∑ i ∈ S p b, t i with hT
    have hφinv : ∀ i : ℕ, ¬ p ∣ i → φ (inv i) = (i : ZMod (p ^ (β + 1)))⁻¹ := by
      intro i hi
      have u := congrArg φ (unit_of_not_dvd (M := M) hp hi)
      rw [map_mul, map_natCast, map_one] at u
      have w := unit_of_not_dvd (M := β + 1) hp hi
      simp only [hinv]
      linear_combination (-(φ ((i : ZMod (p ^ M))⁻¹))) * w + ((i : ZMod (p ^ (β + 1)))⁻¹) * u
    have hbp : ((b * p : ℕ) : ZMod (p ^ (β + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hb, pow_succ, mul_assoc]
      exact dvd_mul_left _ _
    have hφT : φ T = 0 := by
      have : φ T = - ∑ i ∈ S p b, ((i : ZMod (p ^ (β + 1)))⁻¹) ^ 2 := by
        rw [hT, map_sum, ← sum_neg_distrib]
        refine sum_congr rfl (fun i hi => ?_)
        have h1 := (mem_S.1 hi).2
        have h2 := (mem_S.1 (hrefl i hi)).2
        simp only [ht]
        rw [map_mul, hφinv _ h1, hφinv _ h2]
        have e : ((b * p - i : ℕ) : ZMod (p ^ (β + 1))) = -(i : ZMod (p ^ (β + 1))) := by
          rw [Nat.cast_sub (mem_S.1 hi).1.le, hbp, zero_sub]
        have w := unit_of_not_dvd (M := β + 1) hp h1
        have w2 := unit_of_not_dvd (M := β + 1) hp h2
        rw [e] at w2 ⊢
        have : (-(i : ZMod (p ^ (β + 1))))⁻¹ = -(i : ZMod (p ^ (β + 1)))⁻¹ := by
          linear_combination (-(-(i : ZMod (p ^ (β + 1))))⁻¹) * w
            + (-(i : ZMod (p ^ (β + 1)))⁻¹) * w2
        rw [this]; ring
      rw [this, neg_eq_zero]
      have hS : S p b = (range (m * p ^ (β + 1))).filter (fun i => ¬ p ∣ i) := by
        unfold S
        rw [hb, pow_succ, mul_assoc]
      rw [hS]
      exact sum_block p (β + 1) hp h5 (by omega) m
    have hTdvd : p ^ (β + 1) ∣ T.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : φ ((T.val : ℕ) : ZMod (p ^ M)) = ((T.val : ℕ) : ZMod (p ^ (β + 1))) :=
        map_natCast φ _
      rw [← this, ZMod.natCast_zmod_val, hφT]
    have : X * T = ((d * p * ((b + d) * p) * T.val : ℕ) : ZMod (p ^ M)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, hXdef]
    rw [this, ZMod.natCast_eq_zero_iff]
    refine dvd_trans ?_ (mul_dvd_mul hXdvd hTdvd)
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  have hP1 : P = 1 := by
    have hcn : IsNilpotent c := by
      refine ⟨M, ?_⟩
      rw [hc, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow]
      exact dvd_mul_left _ _
    have : ∃ K, P = 1 + c * K := by
      rw [hP]
      induction S p b using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨K, hK⟩ := ih
        refine ⟨K + inv a + c * inv a * K, ?_⟩
        rw [prod_insert ha, hK]; ring
    obtain ⟨K, hK⟩ := this
    have h2 : IsUnit (2 : ZMod (p ^ M)) := by
      have : IsUnit ((2 : ℕ) : ZMod (p ^ M)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.pow_right M ((hp.coprime_iff_not_dvd.2
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
      simpa using this
    have hu : IsUnit (P + 1) := by
      have : P + 1 = 2 + c * K := by rw [hK]; ring
      rw [this]
      have hn : IsNilpotent (c * K) := (Commute.all c K).isNilpotent_mul_right hcn
      exact hn.isUnit_add_left_of_commute h2 (Commute.all _ _)
    have : (P - 1) * (P + 1) = 0 := by
      linear_combination hsq + hXT
    have := hu.mul_left_eq_zero.1 this
    exact sub_eq_zero.1 this
  rw [hRQ, hP1, mul_one]

lemma jac0 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (b d α β γ m w : ℕ)
    (hα : p ^ α ∣ b + d) (hb : b = m * p ^ β) (hγ : p ^ γ ∣ d) (hβγ : β ≤ γ)
    (hw : p ^ w ∣ Nat.choose (b + d) b) :
    ((p : ℤ) ^ (3 + α + β + γ + w)) ∣
      (Nat.choose ((b + d) * p) (b * p) : ℤ) - (Nat.choose (b + d) b : ℤ) := by
  set M := 3 + α + β + γ with hM
  have hc := core p hp h5 b d α β γ m hα hb hγ hβγ
  rw [← hM] at hc
  have hid := choose_identity p b d hp.pos
  set Q := ∏ i ∈ S p b, i with hQ
  set R := ∏ i ∈ S p b, (d * p + i) with hR
  have hRQ : ((p : ℤ) ^ M) ∣ (R : ℤ) - (Q : ℤ) := by
    have h0 : (((R : ℤ) - (Q : ℤ) : ℤ) : ZMod (p ^ M)) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hc, sub_self]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    exact_mod_cast this
  have hQc : IsCoprime ((p : ℤ) ^ (M + w)) (Q : ℤ) := by
    have : Nat.Coprime p Q := by
      rw [hQ]
      exact Nat.Coprime.prod_right (fun i hi => hp.coprime_iff_not_dvd.2 (mem_S.1 hi).2)
    exact_mod_cast (Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left (M + w) this))
  refine hQc.dvd_of_dvd_mul_right ?_
  have e : ((Nat.choose ((b + d) * p) (b * p) : ℤ) - (Nat.choose (b + d) b : ℤ)) * (Q : ℤ)
      = (Nat.choose (b + d) b : ℤ) * ((R : ℤ) - (Q : ℤ)) := by
    have : (Nat.choose ((b + d) * p) (b * p) : ℤ) * (Q : ℤ)
        = (Nat.choose (b + d) b : ℤ) * (R : ℤ) := by exact_mod_cast hid
    linear_combination this
  rw [e, add_comm M w, pow_add]
  exact mul_dvd_mul (by exact_mod_cast hw) hRQ

lemma jac (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (b d α β γ w : ℕ)
    (hα : p ^ α ∣ b + d) (hβ : p ^ β ∣ b) (hγ : p ^ γ ∣ d)
    (hw : p ^ w ∣ Nat.choose (b + d) b) :
    ((p : ℤ) ^ (3 + α + β + γ + w)) ∣
      (Nat.choose ((b + d) * p) (b * p) : ℤ) - (Nat.choose (b + d) b : ℤ) := by
  rcases Nat.eq_zero_or_pos b with h | hb0
  · subst h; simp
  rcases Nat.eq_zero_or_pos d with h | hd0
  · subst h; simp
  obtain ⟨vb, mb, hmb, eb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0.ne' p hp.ne_one
  obtain ⟨vd, md, hmd, ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' p hp.ne_one
  have le : ∀ k v m x : ℕ, ¬ p ∣ m → x = p ^ v * m → p ^ k ∣ x → k ≤ v := by
    intro k v m x hm hx hk
    by_contra h
    have : p ^ (v + 1) ∣ p ^ v * m := hx ▸ dvd_trans (pow_dvd_pow p (by omega)) hk
    rw [pow_succ] at this
    exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos v) this)
  have h1 := le β vb mb b hmb eb hβ
  have h2 := le γ vd md d hmd ed hγ
  have db : p ^ vb ∣ b := ⟨mb, eb⟩
  have dd : p ^ vd ∣ d := ⟨md, ed⟩
  rcases le_total vb vd with h | h
  · have := jac0 p hp h5 b d α vb vd mb w hα (by rw [mul_comm]; exact eb) dd h hw
    exact dvd_trans (pow_dvd_pow _ (by omega)) this
  · have hα' : p ^ α ∣ d + b := by rwa [add_comm]
    have hw' : p ^ w ∣ Nat.choose (d + b) d := by
      rw [add_comm, ← Nat.choose_symm_add]; exact hw
    have := jac0 p hp h5 d b α vd vb md w hα' (by rw [mul_comm]; exact ed) db h hw'
    have s1 : Nat.choose ((d + b) * p) (d * p) = Nat.choose ((b + d) * p) (b * p) := by
      rw [add_comm d b, add_mul, ← Nat.choose_symm_add]
    have s2 : Nat.choose (d + b) d = Nat.choose (b + d) b := by
      rw [add_comm d b, ← Nat.choose_symm_add]
    rw [s1, s2] at this
    exact dvd_trans (pow_dvd_pow _ (by omega)) this

lemma dvd_of_mul (p : ℕ) (hp : p.Prime) (e s m k C D : ℕ) (hm : ¬ p ∣ m) (hk : k = p ^ s * m)
    (h : k * C = p ^ e * D) : p ^ (e - s) ∣ C := by
  rcases le_total e s with hes | hes
  · simp [Nat.sub_eq_zero_of_le hes]
  have h' : p ^ s * (m * C) = p ^ s * (p ^ (e - s) * D) := by
    rw [← mul_assoc, ← hk, h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hes]
  have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos s) h'
  have hc : Nat.Coprime (p ^ (e - s)) m :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm)
  exact hc.dvd_of_dvd_mul_left ⟨D, this⟩

lemma dvd_choose_low (p : ℕ) (hp : p.Prime) (e s m n k : ℕ) (hm : ¬ p ∣ m) (hk : k = p ^ s * m)
    (hn : p ^ e ∣ n) : p ^ (e - s) ∣ Nat.choose n k := by
  have hk0 : 0 < k := by
    rw [hk]
    exact Nat.mul_pos (pow_pos hp.pos s) (Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero p)))
  obtain ⟨q, hq⟩ := hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, Nat.choose_eq_zero_of_lt hk0]; exact dvd_zero _
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine dvd_of_mul p hp e s m (k' + 1) _ (q * Nat.choose n' k') hm hk ?_
  rw [mul_comm, ← Nat.add_one_mul_choose_eq, hq, mul_assoc]

lemma dvd_choose_rising (p : ℕ) (hp : p.Prime) (e s u m k : ℕ) (hu : ¬ p ∣ u) (hk : k = p ^ s * u)
    (hm : p ^ e ∣ m) : p ^ (e - s) ∣ Nat.choose (m + k - 1) k := by
  have hk0 : 0 < k := by
    rw [hk]
    exact Nat.mul_pos (pow_pos hp.pos s) (Nat.pos_of_ne_zero (fun h => hu (h ▸ dvd_zero p)))
  obtain ⟨q, hq⟩ := hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _
  refine dvd_of_mul p hp e s u k _ (q * Nat.choose (m + k - 1) (k - 1)) hu hk ?_
  have h := Nat.choose_succ_right_eq (m + k - 1) (k - 1)
  have e1 : k - 1 + 1 = k := by omega
  have e2 : m + k - 1 - (k - 1) = m := by omega
  rw [e1, e2] at h
  rw [mul_comm, h, hq]; ring

def term (N k : ℕ) : ℕ := (Nat.choose (7 * N) (N - k)) ^ 2 * Nat.choose (5 * N + k - 1) k

lemma term_nondvd (p : ℕ) (hp : p.Prime) (r N k : ℕ) (hr : 1 ≤ r) (hN : p ^ r ∣ N)
    (hk : ¬ p ∣ k) (hkN : k ≤ N) : p ^ (3 * r) ∣ term N k := by
  have hpN : p ∣ N := dvd_trans (dvd_pow_self p (by omega : r ≠ 0)) hN
  have h1 : p ^ r ∣ Nat.choose (7 * N) (N - k) := by
    have hnd : ¬ p ∣ N - k := by
      intro h
      have := Nat.dvd_sub hpN h
      rw [Nat.sub_sub_self hkN] at this
      exact hk this
    have := dvd_choose_low p hp r 0 (N - k) (7 * N) (N - k) hnd (by simp) (hN.mul_left 7)
    simpa using this
  have h2 : p ^ r ∣ Nat.choose (5 * N + k - 1) k := by
    have := dvd_choose_rising p hp r 0 k (5 * N) k hk (by simp) (hN.mul_left 5)
    simpa using this
  have : p ^ (3 * r) = (p ^ r) ^ 2 * p ^ r := by ring
  rw [this]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd h1 2) h2

lemma term_dvd (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (t N j : ℕ) (hN : p ^ t ∣ N)
    (hN0 : 0 < N) (hjN : j ≤ N) :
    ((p : ℤ) ^ (3 * (t + 1))) ∣ (term (N * p) (j * p) : ℤ) - (term N j : ℤ) := by
  obtain ⟨s, hst, hsj, hlow1, hlow2⟩ : ∃ s, s ≤ t ∧ p ^ s ∣ j ∧
      p ^ (t - s) ∣ Nat.choose (7 * N) (N - j) ∧
      p ^ (t - s) ∣ Nat.choose (5 * N + j - 1) j := by
    by_cases h : p ^ t ∣ j
    · exact ⟨t, le_rfl, h, by simp, by simp⟩
    have hj0 : j ≠ 0 := fun e => h (e ▸ dvd_zero _)
    obtain ⟨s, u, hu, ej⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj0 p hp.ne_one
    have hst : s < t := by
      by_contra hc
      exact h (ej ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) u)
    refine ⟨s, hst.le, ⟨u, ej⟩, ?_, ?_⟩
    · obtain ⟨q, hq⟩ : p ^ (s + 1) ∣ N := dvd_trans (pow_dvd_pow p (by omega)) hN
      have hq' : N = p ^ s * (p * q) := by rw [hq, pow_succ, mul_assoc]
      have e : N - j = p ^ s * (p * q - u) := by
        rw [Nat.mul_sub, ← hq', ← ej]
      have hnd : ¬ p ∣ p * q - u := by
        intro hd
        have hle : u ≤ p * q := by
          have : p ^ s * u ≤ p ^ s * (p * q) := by omega
          exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos s)
        have := Nat.dvd_sub (dvd_mul_right p q) hd
        rw [Nat.sub_sub_self hle] at this
        exact hu this
      exact dvd_choose_low p hp t s _ (7 * N) (N - j) hnd e (hN.mul_left 7)
    · exact dvd_choose_rising p hp t s u (5 * N) j hu ej (hN.mul_left 5)
  have hsN : p ^ s ∣ N := dvd_trans (pow_dvd_pow p hst) hN

  have J1 : ((p : ℤ) ^ (3 + t + s + s + (t - s))) ∣
      (Nat.choose (7 * (N * p)) (N * p - j * p) : ℤ) - (Nat.choose (7 * N) (N - j) : ℤ) := by
    have e1 : (N - j) + (6 * N + j) = 7 * N := by omega
    have := jac p hp h5 (N - j) (6 * N + j) t s s (t - s)
      (e1 ▸ hN.mul_left 7) (Nat.dvd_sub hsN hsj) (dvd_add (hsN.mul_left 6) hsj)
      (e1 ▸ hlow1)
    rw [e1] at this
    have e2 : 7 * N * p = 7 * (N * p) := by ring
    rw [e2, Nat.sub_mul] at this
    exact this
  have hA : p ^ (t - s) ∣ Nat.choose (7 * (N * p)) (N * p - j * p) := by
    have h1 : ((p : ℤ) ^ (t - s)) ∣ (Nat.choose (7 * N) (N - j) : ℤ) := by exact_mod_cast hlow1
    have h2 := dvd_add (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) J1) h1
    rw [sub_add_cancel] at h2
    exact_mod_cast h2

  have J2 : ((p : ℤ) ^ (3 * (t + 1) - 2 * (t - s))) ∣
      (Nat.choose (5 * (N * p) + j * p - 1) (j * p) : ℤ)
        - (Nat.choose (5 * N + j - 1) j : ℤ) := by
    rcases Nat.eq_zero_or_pos j with h0 | hj0
    · subst h0; simp

    have rel : ∀ m k : ℕ, 0 < m → (m + k) * Nat.choose (m + k - 1) k = m * Nat.choose (m + k) k := by
      intro m k hm
      have h := Nat.choose_mul_succ_eq (m + k - 1) k
      have e1 : m + k - 1 + 1 = m + k := by omega
      have e2 : m + k - k = m := by omega
      rw [e1, e2] at h
      rw [mul_comm, h, mul_comm]
    have r1 := rel (5 * N) j (by omega)
    have r2 := rel (5 * (N * p)) (j * p) (by have := Nat.mul_pos hN0 hp.pos; omega)
    obtain ⟨v, u, hu, ev⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show 5 * N + j ≠ 0 by omega) p hp.ne_one
    have hsv : p ^ s ∣ 5 * N + j := dvd_add (hsN.mul_left 5) hsj
    have J := jac p hp h5 j (5 * N) v s t 0 (by rw [add_comm, ev]; exact dvd_mul_right _ _) hsj
      (hN.mul_left 5) (by simp)
    have e3 : (j + 5 * N) * p = 5 * (N * p) + j * p := by ring
    have e4 : j + 5 * N = 5 * N + j := add_comm _ _
    rw [e3, e4] at J
    set C' := Nat.choose (5 * (N * p) + j * p - 1) (j * p) with hC'
    set D' := Nat.choose (5 * N + j - 1) j with hD'
    set E' := Nat.choose (5 * (N * p) + j * p) (j * p) with hE'
    set E := Nat.choose (5 * N + j) j with hE
    have r3 : (5 * N + j) * C' = 5 * N * E' := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      calc (5 * N + j) * C' * p = (5 * (N * p) + j * p) * C' := by ring
        _ = 5 * (N * p) * E' := r2
        _ = 5 * N * E' * p := by ring
    have key : ((p : ℤ) ^ v) * ((u : ℤ) * ((C' : ℤ) - (D' : ℤ)))
        = ((5 * N : ℕ) : ℤ) * ((E' : ℤ) - (E : ℤ)) := by
      have x1 : ((5 * N + j : ℕ) : ℤ) * (C' : ℤ) = ((5 * N : ℕ) : ℤ) * (E' : ℤ) := by
        exact_mod_cast r3
      have x2 : ((5 * N + j : ℕ) : ℤ) * (D' : ℤ) = ((5 * N : ℕ) : ℤ) * (E : ℤ) := by
        exact_mod_cast r1
      have x3 : ((5 * N + j : ℕ) : ℤ) = (p : ℤ) ^ v * (u : ℤ) := by exact_mod_cast ev
      rw [x3] at x1 x2
      linear_combination x1 - x2
    have big : ((p : ℤ) ^ v) * (p : ℤ) ^ (3 + s + t + t)
        ∣ ((p : ℤ) ^ v) * ((u : ℤ) * ((C' : ℤ) - (D' : ℤ))) := by
      rw [key, ← pow_add]
      have hN5 : (p : ℤ) ^ t ∣ ((5 * N : ℕ) : ℤ) := by exact_mod_cast hN.mul_left 5
      refine dvd_trans ?_ (mul_dvd_mul hN5 J)
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    have hp0 : (p : ℤ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have h6 := (mul_dvd_mul_iff_left hp0).1 big
    have hcu : IsCoprime ((p : ℤ) ^ (3 + s + t + t)) (u : ℤ) := by
      exact_mod_cast (Nat.isCoprime_iff_coprime.2
        (Nat.Coprime.pow_left (3 + s + t + t) (hp.coprime_iff_not_dvd.2 hu)))
    exact dvd_trans (pow_dvd_pow _ (by omega)) (hcu.dvd_of_dvd_mul_left h6)
  have hD : ((p : ℤ) ^ (t - s)) ∣ (Nat.choose (5 * N + j - 1) j : ℤ) := by exact_mod_cast hlow2
  have hB : ((p : ℤ) ^ (t - s)) ∣ (Nat.choose (7 * N) (N - j) : ℤ) := by exact_mod_cast hlow1
  have hA' : ((p : ℤ) ^ (t - s)) ∣ (Nat.choose (7 * (N * p)) (N * p - j * p) : ℤ) := by
    exact_mod_cast hA
  unfold term
  push_cast
  set A : ℤ := (Nat.choose (7 * (N * p)) (N * p - j * p) : ℤ)
  set B : ℤ := (Nat.choose (7 * N) (N - j) : ℤ)
  set C : ℤ := (Nat.choose (5 * (N * p) + j * p - 1) (j * p) : ℤ)
  set D : ℤ := (Nat.choose (5 * N + j - 1) j : ℤ)
  have e : A ^ 2 * C - B ^ 2 * D = A * A * (C - D) + D * ((A + B) * (A - B)) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · refine dvd_trans ?_ (mul_dvd_mul (mul_dvd_mul hA' hA') J2)
    rw [← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  · refine dvd_trans ?_ (mul_dvd_mul hD (mul_dvd_mul (dvd_add hA' hB) J1))
    rw [← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by omega)

end Sol

public theorem solution : type_of% @_root_.OeisA364304.a_supercongruence := by
  intro p n r hp h5 hn hr
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set N := n * p ^ t with hNdef
  have hN : n * p ^ (t + 1) = N * p := by rw [hNdef, pow_succ, mul_assoc]
  rw [hN]
  have hN0 : 0 < N := Nat.mul_pos hn (pow_pos hp.pos t)
  have ha : ∀ M, OeisA364304.a M = ∑ k ∈ range (M + 1), Sol.term M k := fun M => rfl
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd, ha, ha]
  have split : ∑ k ∈ range (N * p + 1), Sol.term (N * p) k
      = (∑ k ∈ (range (N * p + 1)).filter (fun k => ¬ p ∣ k), Sol.term (N * p) k)
        + ∑ j ∈ range (N + 1), Sol.term (N * p) (j * p) := by
    rw [← sum_filter_not_add_sum_filter (range (N * p + 1)) (fun k => p ∣ k)]
    congr 1
    symm
    refine sum_bij (fun j _ => j * p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_range]
      have : j * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
      exact ⟨by omega, dvd_mul_left _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro k hk
      rw [mem_filter, mem_range] at hk
      obtain ⟨hk1, j, rfl⟩ := hk
      have : p * j ≤ p * N := by rw [mul_comm p N]; omega
      have := Nat.le_of_mul_le_mul_left this hp.pos
      exact ⟨j, mem_range.2 (by omega), mul_comm _ _⟩
  rw [split]
  push_cast
  rw [add_sub_assoc, ← sum_sub_distrib]
  refine dvd_add (dvd_sum (fun k hk => ?_)) (dvd_sum (fun j hj => ?_))
  · rw [mem_filter, mem_range] at hk
    have hd : p ^ (t + 1) ∣ N * p := by
      rw [← hN]; exact dvd_mul_left _ _
    exact_mod_cast Sol.term_nondvd p hp (t + 1) (N * p) k (by omega) hd hk.2 (by omega)
  · rw [mem_range] at hj
    exact Sol.term_dvd p hp h5 t N j (dvd_mul_left _ _) hN0 (by omega)
