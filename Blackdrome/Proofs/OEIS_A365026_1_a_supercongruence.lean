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

import Blackdrome.Statements.OEIS_A365026_1
public import Blackdrome.Statements.OEIS_A365026_1

open Finset

namespace Sol365

variable (p : ℕ)

def S (c : ℕ) : Finset ℕ := (range (p * c)).filter (fun i => ¬ p ∣ i)

def F (c : ℕ) : ℕ := ∏ i ∈ S p c, i

lemma prod_split (hp : 0 < p) (g : ℕ → ℕ) (c : ℕ) :
    ∏ i ∈ range (p * c), g i
      = (∏ k ∈ range c, g (p * k)) * ∏ i ∈ S p c, g i := by
  rw [← Finset.prod_filter_mul_prod_filter_not (range (p * c)) (fun i => p ∣ i)]
  congr 1
  symm
  refine Finset.prod_bij (fun k _ => p * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨Nat.mul_lt_mul_of_pos_left hk hp, dvd_mul_right _ _⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨h1, k, rfl⟩ := hi
    exact ⟨k, mem_range.2 (Nat.lt_of_mul_lt_mul_left h1), rfl⟩
  · intros; rfl

lemma fact_eq (hp : 0 < p) (c : ℕ) : (p * c).factorial = p ^ c * c.factorial * F p c := by
  induction c with
  | zero => simp [F, S]
  | succ c ih =>
    have h1 : ∀ m, ∏ i ∈ S p m, i = F p m := fun m => rfl
    have key : ∀ m, (p*m).factorial = (∏ i ∈ range (p*m), (i+1)) := fun m =>
      (Finset.prod_range_add_one_eq_factorial _).symm

    have h2 : ∀ m, (p*m).factorial = p^m * m.factorial * F p m := by
      intro m
      have a1 : ∏ i ∈ range (p*m), (if i + 1 = p*m + 1 then 1 else (i+1)) = (p*m).factorial := by
        rw [key]
        refine prod_congr rfl (fun i hi => ?_)
        have := mem_range.1 hi
        rw [if_neg (by omega)]

      have a2 : ∀ N, (∏ i ∈ range N, (if i = 0 then 1 else i)) * (if N = 0 then 1 else N) = N.factorial := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [prod_range_succ, ihN, if_neg (Nat.succ_ne_zero N), Nat.factorial_succ, mul_comm]
      have a3 := a2 (p*m)
      rw [prod_split p hp] at a3
      have a4 : ∏ i ∈ S p m, (if i = 0 then 1 else i) = F p m := by
        refine prod_congr rfl (fun i hi => ?_)
        have : i ≠ 0 := by
          rintro rfl
          simp [S] at hi
        rw [if_neg this]
      have a5 : (∏ k ∈ range m, (if p * k = 0 then 1 else p * k)) * (if p * m = 0 then 1 else p*m)
          = p^m * m.factorial := by
        clear a3 a1 a4
        induction m with
        | zero => simp
        | succ m ihm =>
          have hne : p * (m+1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          rw [prod_range_succ, ihm, if_neg hne, Nat.factorial_succ, pow_succ]
          ring
      rw [a4] at a3
      rw [← a3, ← a5]
      ring
    exact h2 (c+1)

lemma choose_F (hp : 0 < p) (b c : ℕ) :
    (p*(b+c)).choose (p*b) * (F p b * F p c) = (b+c).choose b * F p (b+c) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (p*b) (p*c)
  rw [← mul_add] at h1
  have h2 := Nat.add_choose_mul_factorial_mul_factorial b c
  have e1 : (p*(b+c)).choose (p*c) = (p*(b+c)).choose (p*b) := by
    rw [mul_add]; exact (Nat.choose_symm_add).symm
  have e2 : (b+c).choose c = (b+c).choose b := (Nat.choose_symm_add).symm
  try rw [e1] at h1
  try rw [e2] at h2
  rw [fact_eq p hp, fact_eq p hp, fact_eq p hp, ← h2] at h1
  have pos : 0 < p^(b+c) * b.factorial * c.factorial := by
    have := Nat.factorial_pos b
    have := Nat.factorial_pos c
    positivity
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [pow_add] at h1 ⊢
  linear_combination h1

lemma coprime_F (hp : p.Prime) (c : ℕ) : Nat.Coprime (F p c) p := by
  apply Nat.Coprime.prod_left
  intro i hi
  simp only [S, mem_filter] at hi
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hi.2)

lemma sum_sq_units (hp : p.Prime) (h5 : 5 ≤ p) (e : ℕ) [NeZero (p^e)] :
    ∑ u : (ZMod (p^e))ˣ, ((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2 = 0 := by
  have cop : ∀ m, 0 < m → m < p → Nat.Coprime m (p^e) := by
    intro m h0 h1
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => by have := Nat.le_of_dvd h0 h; omega))
  set T := ∑ u : (ZMod (p^e))ˣ, ((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2 with hT
  let t : (ZMod (p^e))ˣ := ZMod.unitOfCoprime 2 (cop 2 (by omega) (by omega))
  have h : T = ((t⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2 * T := by
    rw [hT, mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun u => ?_)).symm
    simp [mul_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (4 : ZMod (p^e)) * T = T := by
    have ht : (t : ZMod (p^e)) = 2 := by simp [t]
    have : (t : ZMod (p^e))^2 * ((t⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    calc (4 : ZMod (p^e)) * T = (t : ZMod (p^e))^2 * T := by rw [ht]; norm_num
      _ = (t : ZMod (p^e))^2 * (((t⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2 * T) := by rw [← h]
      _ = T := by rw [← mul_assoc, this, one_mul]
  have u3 : IsUnit ((3 : ℕ) : ZMod (p^e)) :=
    (ZMod.isUnit_iff_coprime 3 (p^e)).2 (cop 3 (by omega) (by omega))
  have : ((3 : ℕ) : ZMod (p^e)) * T = 0 := by
    push_cast
    linear_combination h4
  exact (IsUnit.mul_right_eq_zero u3).1 this

lemma sum_inv_sq (hp : p.Prime) (h5 : 5 ≤ p) (e c : ℕ) (he : 1 ≤ e) (hd : p^e ∣ p * c) :
    ∑ i ∈ S p c, (Ring.inverse (i : ZMod (p^e)))^2 = 0 := by
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨m, hm⟩ := hd
  set q := p^e with hq
  set f : ℕ → ZMod q := fun i => (Ring.inverse (i : ZMod q))^2 with hf
  have unit_iff : ∀ i : ℕ, IsUnit (i : ZMod q) ↔ ¬ p ∣ i := by
    intro i
    rw [ZMod.isUnit_iff_coprime, hq, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp]
  have h1 : ∑ i ∈ S p c, f i = ∑ i ∈ range (q * m), f i := by
    rw [S, hm]
    refine sum_filter_of_ne (fun i _ h hdv => h ?_)
    have : ¬ IsUnit (i : ZMod q) := fun hu => (unit_iff i).1 hu hdv
    simp [hf, Ring.inverse_non_unit _ this]
  have h2 : ∀ m, ∑ i ∈ range (q * m), f i = m • ∑ i ∈ range q, f i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, sum_range_add, ih, succ_nsmul]
      congr 1
      refine sum_congr rfl (fun x _ => ?_)
      simp [hf]
  have h3 : ∑ i ∈ range q, f i = ∑ x : ZMod q, (Ring.inverse x)^2 := by
    refine sum_bij (fun i _ => (i : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x hx y hy h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (mem_range.1 hx), ZMod.val_natCast_of_lt (mem_range.1 hy)] at this
    · intro x _
      exact ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  have h4 : ∑ x : ZMod q, (Ring.inverse x)^2
      = ∑ u : (ZMod q)ˣ, ((u⁻¹ : (ZMod q)ˣ) : ZMod q)^2 := by
    symm
    refine sum_bij_ne_zero (fun u _ _ => (u : ZMod q)) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · intro x _ _ y _ _ h
      exact Units.ext h
    · intro x _ hx
      have hu : IsUnit x := by
        by_contra hu
        simp [Ring.inverse_non_unit _ hu] at hx
      obtain ⟨u, rfl⟩ := hu
      refine ⟨u, mem_univ _, ?_, rfl⟩
      rwa [Ring.inverse_unit] at hx
    · intro u _ _
      rw [Ring.inverse_unit]
  change ∑ i ∈ S p c, f i = 0
  rw [h1, h2, h3, h4, sum_sq_units p hp h5 e, smul_zero]

lemma prod_one_add {R : Type*} [CommRing R] (x : R) (hx : x^2 = 0) (w : ℕ → R) (s : Finset ℕ) :
    ∏ i ∈ s, (1 + x * w i) = 1 + x * ∑ i ∈ s, w i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih]
    linear_combination (w a * ∑ i ∈ s, w i) * hx

lemma F_add (hp : p.Prime) (b c : ℕ) :
    F p (b + c) = F p b * ∏ i ∈ S p c, (p * b + i) := by
  unfold F S
  rw [mul_add]
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, prod_range_add]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  have : p ∣ p * b + i ↔ p ∣ i := Nat.dvd_add_right (dvd_mul_right _ _)
  simp only [this]

lemma key_cong (hp : p.Prime) (h5 : 5 ≤ p) (b c vb vc vs : ℕ)
    (hb : p^vb ∣ b) (hc : p^vc ∣ c) (hs : p^vs ∣ b + c) (hle : vc ≤ vb) :
    ((F p (b+c) : ℕ) : ZMod (p^(3+vb+vc+vs))) = (F p b : ZMod (p^(3+vb+vc+vs))) * F p c := by
  set K := 3+vb+vc+vs with hK
  have : NeZero (p^K) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [F_add p hp, Nat.cast_mul]
  congr 1
  set G : ℕ := ∏ i ∈ S p c, (p * b + i) with hG
  have unit_of : ∀ i : ℕ, ¬ p ∣ i → IsUnit (i : ZMod (p^K)) := by
    intro i hi
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp]
    exact hi
  have mem : ∀ i ∈ S p c, i < p * c ∧ ¬ p ∣ i := by
    intro i hi; simpa [S] using hi
  have refl_mem : ∀ i ∈ S p c, p*c - i ∈ S p c := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem i hi
    have h0 : i ≠ 0 := fun h => h2 (h ▸ dvd_zero _)
    simp only [S, mem_filter, mem_range]
    refine ⟨by omega, fun h => h2 ?_⟩
    have := Nat.dvd_sub (dvd_mul_right p c) h
    rwa [Nat.sub_sub_self h1.le] at this
  have reflect : ∀ g : ℕ → ZMod (p^K), ∏ i ∈ S p c, g (p*c - i) = ∏ i ∈ S p c, g i := by
    intro g
    refine prod_bij' (fun i _ => p*c - i) (fun i _ => p*c - i) refl_mem refl_mem ?_ ?_ (fun _ _ => rfl)
    · intro i hi; have := (mem i hi).1; omega
    · intro i hi; have := (mem i hi).1; omega
  set x : ZMod (p^K) := ((p^2 * (b * (b+c)) : ℕ) : ZMod (p^K)) with hx
  set d : ℕ → ZMod (p^K) := fun i => (i : ZMod (p^K)) * ((p*c - i : ℕ) : ZMod (p^K)) with hd
  set w : ℕ → ZMod (p^K) := fun i => Ring.inverse (d i) with hw
  have hdu : ∀ i ∈ S p c, IsUnit (d i) := fun i hi =>
    (unit_of i (mem i hi).2).mul (unit_of _ (mem _ (refl_mem i hi)).2)
  have hxd : p^(2+vb+vs) ∣ p^2 * (b * (b+c)) := by
    rw [pow_add, pow_add, mul_assoc]
    exact mul_dvd_mul_left _ (mul_dvd_mul hb hs)
  have hx2 : x^2 = 0 := by
    rw [hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine dvd_trans (pow_dvd_pow p (show K ≤ (2+vb+vs)*2 by omega)) ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hxd 2
  have hxsum : x * ∑ i ∈ S p c, w i = 0 := by
    set e := vc + 1 with he
    have heK : p^e ∣ p^K := pow_dvd_pow p (by omega)
    have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
    set φ := ZMod.castHom heK (ZMod (p^e)) with hφ
    have hpc : p^e ∣ p * c := by
      rw [he, pow_succ']; exact mul_dvd_mul_left _ hc
    have hz : φ (∑ i ∈ S p c, w i) = 0 := by
      rw [map_sum]
      have : ∀ i ∈ S p c, φ (w i) = - (Ring.inverse (i : ZMod (p^e)))^2 := by
        intro i hi
        have hiu : IsUnit (i : ZMod (p^e)) := by
          have := (unit_of i (mem i hi).2).map φ
          rwa [map_natCast] at this
        have e1 : φ (d i) = - (i : ZMod (p^e))^2 := by
          have : ((p*c - i : ℕ) : ZMod (p^e)) = - (i : ZMod (p^e)) := by
            rw [Nat.cast_sub (mem i hi).1.le, (ZMod.natCast_eq_zero_iff _ _).2 hpc, zero_sub]
          simp only [hd, map_mul, map_natCast, this]
          ring
        have e2 : φ (d i) * φ (w i) = 1 := by
          rw [← map_mul, hw]
          simp only [Ring.mul_inverse_cancel _ (hdu i hi), map_one]
        obtain ⟨u, hu⟩ := hiu
        rw [e1, ← hu] at e2
        rw [← hu, Ring.inverse_unit]
        have h3 : ((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e)) * (u : ZMod (p^e)) = 1 := Units.inv_mul u
        linear_combination (-(((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e))^2)) * e2
          - (φ (w i)) * (((u⁻¹ : (ZMod (p^e))ˣ) : ZMod (p^e)) * (u : ZMod (p^e)) + 1) * h3
      rw [sum_congr rfl this, sum_neg_distrib, sum_inv_sq p hp h5 e c (by omega) hpc, neg_zero]
    set s := ∑ i ∈ S p c, w i with hs'
    have hsv : p^e ∣ s.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← map_natCast φ, ZMod.natCast_zmod_val]
      exact hz
    rw [← ZMod.natCast_zmod_val s, hx, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine dvd_trans (pow_dvd_pow p (show K ≤ (2+vb+vs) + e by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul hxd hsv
  have hsq : (G : ZMod (p^K))^2 = (F p c : ZMod (p^K))^2 := by
    have hGc : (G : ZMod (p^K)) = ∏ i ∈ S p c, ((p*b + i : ℕ) : ZMod (p^K)) := by
      rw [hG, Nat.cast_prod]
    have hFc : (F p c : ZMod (p^K)) = ∏ i ∈ S p c, (i : ZMod (p^K)) := by
      rw [F, Nat.cast_prod]
    have l : (G : ZMod (p^K))^2 = ∏ i ∈ S p c, (d i * (1 + x * w i)) := by
      rw [sq]
      nth_rewrite 2 [hGc]
      rw [← reflect (fun i => ((p*b + i : ℕ) : ZMod (p^K))), hGc, ← prod_mul_distrib]
      refine prod_congr rfl (fun i hi => ?_)
      have h1 : d i * w i = 1 := Ring.mul_inverse_cancel _ (hdu i hi)
      have h2 : d i * (1 + x * w i) = d i + x := by linear_combination x * h1
      rw [h2]
      simp only [hd, hx]
      push_cast [Nat.cast_sub (mem i hi).1.le]
      ring
    rw [l, prod_mul_distrib, prod_one_add x hx2, hxsum, add_zero, mul_one, sq]
    nth_rewrite 2 [hFc]
    rw [← reflect (fun i => (i : ZMod (p^K))), hFc, ← prod_mul_distrib]
  have hplus : IsUnit ((G + F p c : ℕ) : ZMod (p^K)) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm,
      Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hmod : (G : ZMod p) = (F p c : ZMod p) := by
      rw [hG, F, Nat.cast_prod, Nat.cast_prod]
      refine prod_congr rfl (fun i _ => ?_)
      simp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hmod, ← two_mul] at h
    have : Fact p.Prime := ⟨hp⟩
    rcases mul_eq_zero.1 h with h2 | h2
    · have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [ZMod.natCast_eq_zero_iff] at h2
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 (coprime_F p hp c).symm h2
  have : ((G : ZMod (p^K)) - F p c) * ((G + F p c : ℕ) : ZMod (p^K)) = 0 := by
    push_cast
    linear_combination hsq
  exact sub_eq_zero.1 ((IsUnit.mul_left_eq_zero hplus).1 this)

lemma jac (hp : p.Prime) (h5 : 5 ≤ p) (b c vb vc vs t : ℕ)
    (hb : p^vb ∣ b) (hc : p^vc ∣ c) (hs : p^vs ∣ b + c) (ht : p^t ∣ (b+c).choose b) :
    (p:ℤ)^(t+(3+vb+vc+vs)) ∣ (((p*(b+c)).choose (p*b) : ℕ) : ℤ) - (((b+c).choose b : ℕ) : ℤ) := by
  set K := 3+vb+vc+vs with hK
  have hF : (p:ℤ)^K ∣ (F p (b+c) : ℤ) - (F p b : ℤ) * F p c := by
    have h : ((F p (b+c) : ℕ) : ZMod (p^K)) = ((F p b * F p c : ℕ) : ZMod (p^K)) := by
      rw [Nat.cast_mul]
      rcases le_total vc vb with h | h
      · exact key_cong p hp h5 b c vb vc vs hb hc hs h
      · have := key_cong p hp h5 c b vc vb vs hc hb (by rwa [add_comm]) h
        have e : 3 + vc + vb + vs = K := by omega
        rw [e, add_comm c b] at this
        rw [this, mul_comm]
    rw [ZMod.natCast_eq_natCast_iff] at h
    have := (Nat.modEq_iff_dvd.1 h.symm)
    push_cast at this
    exact this
  have hmain : ((((p*(b+c)).choose (p*b) : ℕ) : ℤ) - (((b+c).choose b : ℕ) : ℤ)) * ((F p b : ℤ) * F p c)
      = (((b+c).choose b : ℕ) : ℤ) * ((F p (b+c) : ℤ) - (F p b : ℤ) * F p c) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) (choose_F p hp.pos b c)
    simp only [Nat.cast_mul] at this
    linear_combination this
  have hd : (p:ℤ)^(t+K) ∣ ((((p*(b+c)).choose (p*b) : ℕ) : ℤ) - (((b+c).choose b : ℕ) : ℤ)) * ((F p b : ℤ) * F p c) := by
    rw [hmain, pow_add]
    exact mul_dvd_mul (by exact_mod_cast ht) hF
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hd
  apply IsCoprime.pow_left
  have : Nat.Coprime p (F p b * F p c) :=
    Nat.Coprime.mul_right (coprime_F p hp b).symm (coprime_F p hp c).symm
  have := Nat.isCoprime_iff_coprime.2 this
  push_cast at this
  exact this

lemma cancel_pow (hp : p.Prime) (x y s m : ℕ) (hy : y ≠ 0) (hys : ¬ p^(s+1) ∣ y)
    (h : p^m ∣ x * y) : p^(m-s) ∣ x := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact dvd_zero _
  rw [padicValNat_dvd_iff_le (mul_ne_zero hx hy), padicValNat.mul hx hy] at h
  rw [padicValNat_dvd_iff_le hy] at hys
  rw [padicValNat_dvd_iff_le hx]
  omega

lemma term (hp : p.Prime) (h5 : 5 ≤ p) (M m k : ℕ) (hM : 1 ≤ M) (hm : p^m ∣ M) (hk : k ≤ 2*M) :
    (p:ℤ)^(3*m+3) ∣
      ((Nat.choose (5*(p*M)) (2*(p*M) - p*k))^2 * Nat.choose (p*M + p*k - 1) (p*k) : ℕ)
      - (((Nat.choose (5*M) (2*M - k))^2 * Nat.choose (M + k - 1) k : ℕ) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set b := 2*M - k with hb
  set c := 3*M + k with hc
  have hbc : b + c = 5*M := by omega
  have e1 : 5*(p*M) = p*(b+c) := by rw [hbc]; ring
  have e2 : 2*(p*M) - p*k = p*b := by
    rw [hb, Nat.mul_sub]; congr 1; ring
  rw [e1, e2, ← hbc]
  set A := (p*(b+c)).choose (p*b) with hA
  set A' := (b+c).choose b with hA'
  set B := Nat.choose (p*M + p*k - 1) (p*k) with hB
  set B' := Nat.choose (M + k - 1) k with hB'

  have rel : ∀ N j : ℕ, 1 ≤ N → (N+j-1).choose j * (N+j) = (j+N).choose j * N := by
    intro N j hN
    have := Nat.choose_mul_succ_eq (N+j-1) j
    have e : N+j-1+1 = N+j := by omega
    rw [e] at this
    have e' : N+j-j = N := by omega
    rw [e', add_comm N j] at this
    rw [add_comm N j]; exact this
  have BB : ∀ vk vs : ℕ, 0 < k → p^vk ∣ k → p^vs ∣ M+k →
      (p:ℤ)^(m + (3+vk+m+vs)) ∣ ((B:ℤ) - B') * ((M+k : ℕ):ℤ) := by
    intro vk vs _ h1 h2
    have r1 := rel (p*M) (p*k) (Nat.mul_pos hp.pos hM)
    have r2 := rel M k hM
    rw [← hB, ← mul_add p k M] at r1
    rw [← hB'] at r2
    have r1' : B * (M+k) = (p*(k+M)).choose (p*k) * M := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc p * (B * (M+k)) = B * (p*M + p*k) := by ring
        _ = _ := r1
        _ = _ := by ring
    have id : ((B:ℤ) - B') * ((M+k : ℕ):ℤ)
        = (M:ℤ) * ((((p*(k+M)).choose (p*k) : ℕ):ℤ) - (((k+M).choose k : ℕ):ℤ)) := by
      have c1 := congrArg (fun n : ℕ => (n : ℤ)) r1'
      have c2 := congrArg (fun n : ℕ => (n : ℤ)) r2
      simp only [Nat.cast_mul] at c1 c2
      linear_combination c1 - c2
    rw [id, pow_add]
    refine mul_dvd_mul (by exact_mod_cast hm) ?_
    have := jac p hp h5 k M vk m vs 0 h1 hm (by rwa [add_comm]) (by simp)
    rwa [zero_add] at this
  have goal_id : (((A^2 * B : ℕ)) : ℤ) - ((A'^2 * B' : ℕ) : ℤ)
      = ((A:ℤ) - A') * ((A:ℤ) + A') * B + (A':ℤ)^2 * ((B:ℤ) - B') := by
    push_cast; ring
  rw [goal_id]
  by_cases hcase : k = 0 ∨ p^m ∣ k
  · have hkm : p^m ∣ k := by
      rcases hcase with h | h
      · rw [h]; exact dvd_zero _
      · exact h
    have dA : (p:ℤ)^(3*m+3) ∣ (A:ℤ) - A' := by
      have h2M : p^m ∣ 2*M := dvd_mul_of_dvd_right hm 2
      have := jac p hp h5 b c m m m 0 (Nat.dvd_sub h2M hkm)
        (dvd_add (dvd_mul_of_dvd_right hm 3) hkm)
        (by rw [hbc]; exact dvd_mul_of_dvd_right hm 5) (by simp)
      have e : 0 + (3+m+m+m) = 3*m+3 := by omega
      rwa [e] at this
    have dB : (p:ℤ)^(3*m+3) ∣ (B:ℤ) - B' := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · have : B = B' := by simp [hB, hB', h0]
        rw [this, sub_self]; exact dvd_zero _
      have hMk : M + k ≠ 0 := by omega
      set vs := padicValNat p (M+k) with hvs
      have h1 := BB m vs h0 hkm pow_padicValNat_dvd
      rcases eq_or_ne ((B:ℤ) - B') 0 with hz | hz
      · rw [hz]; exact dvd_zero _
      have h2 : p^(m + (3+m+m+vs)) ∣ ((B:ℤ) - B').natAbs * (M+k) := by
        have := Int.natAbs_dvd_natAbs.2 h1
        rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have h3 := cancel_pow p hp _ _ vs _ hMk (pow_succ_padicValNat_not_dvd hMk) h2
      have h4 : p^(3*m+3) ∣ ((B:ℤ) - B').natAbs := dvd_trans (pow_dvd_pow p (by omega)) h3
      exact_mod_cast Int.natCast_dvd.2 h4
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dA _) _) (dvd_mul_of_dvd_right dB _)
  · push Not at hcase
    obtain ⟨hk0, hkm⟩ := hcase
    set s := padicValNat p k with hs
    have hsk : p^s ∣ k := pow_padicValNat_dvd
    have hsm : s < m := by
      by_contra h
      exact hkm (dvd_trans (pow_dvd_pow p (by omega)) hsk)
    have hsM : p^s ∣ M := dvd_trans (pow_dvd_pow p hsm.le) hm
    have hnk : ¬ p^(s+1) ∣ k := pow_succ_padicValNat_not_dvd hk0
    have hsM1 : p^(s+1) ∣ M := dvd_trans (pow_dvd_pow p hsm) hm
    have hb0 : b ≠ 0 := by
      intro h
      have : k = 2*M := by omega
      exact hkm (this ▸ dvd_mul_of_dvd_right hm 2)
    have hnb : ¬ p^(s+1) ∣ b := by
      intro h
      have h2 : p^(s+1) ∣ 2*M := dvd_mul_of_dvd_right hsM1 2
      have := Nat.dvd_sub h2 h
      have e : 2*M - b = k := by omega
      exact hnk (e ▸ this)
    have dA' : p^(m-s) ∣ A' := by
      apply cancel_pow p hp A' b s m hb0 hnb
      have h1 := Nat.add_one_mul_choose_eq (b+c-1) (b-1)
      have e3 : b+c-1+1 = b+c := by omega
      have e4 : b-1+1 = b := by omega
      rw [e3, e4] at h1
      rw [hA', ← h1, hbc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm 5) _
    have dA : (p:ℤ)^((m-s)+(3+s+s+m)) ∣ (A:ℤ) - A' := by
      exact jac p hp h5 b c s s m (m-s) (Nat.dvd_sub (dvd_mul_of_dvd_right hsM 2) hsk)
        (dvd_add (dvd_mul_of_dvd_right hsM 3) hsk)
        (by rw [hbc]; exact dvd_mul_of_dvd_right hm 5) dA'
    have dA'z : (p:ℤ)^(m-s) ∣ (A':ℤ) := by exact_mod_cast dA'
    have dsum : (p:ℤ)^(m-s) ∣ (A:ℤ) + A' := by
      have h1 : (p:ℤ)^(m-s) ∣ (A:ℤ) - A' := dvd_trans (pow_dvd_pow _ (by omega)) dA
      have : (A:ℤ) + A' = ((A:ℤ) - A') + 2 * A' := by ring
      rw [this]
      exact dvd_add h1 (dvd_mul_of_dvd_right dA'z 2)
    have dB : (p:ℤ)^(3+s+2*m) ∣ (B:ℤ) - B' := by
      have hMk : M + k ≠ 0 := by omega
      have hnMk : ¬ p^(s+1) ∣ M+k := fun h => hnk ((Nat.dvd_add_right hsM1).1 h)
      have h1 := BB s s (Nat.pos_of_ne_zero hk0) hsk (dvd_add hsM hsk)
      have h2 : p^(m + (3+s+m+s)) ∣ ((B:ℤ) - B').natAbs * (M+k) := by
        have := Int.natAbs_dvd_natAbs.2 h1
        rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have h3 := cancel_pow p hp _ _ s _ hMk hnMk h2
      have h4 : p^(3+s+2*m) ∣ ((B:ℤ) - B').natAbs := dvd_trans (pow_dvd_pow p (by omega)) h3
      exact_mod_cast Int.natCast_dvd.2 h4
    refine dvd_add (dvd_mul_of_dvd_left ?_ _) ?_
    · refine dvd_trans (pow_dvd_pow _ (show 3*m+3 ≤ ((m-s)+(3+s+s+m)) + (m-s) by omega)) ?_
      rw [pow_add]; exact mul_dvd_mul dA dsum
    · refine dvd_trans (pow_dvd_pow _ (show 3*m+3 ≤ (m-s)*2 + (3+s+2*m) by omega)) ?_
      rw [pow_add, pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd dA'z 2) dB

end Sol365

public theorem solution : type_of% @_root_.OeisA365026.a_supercongruence := by
  intro p n r hp h5 hn hr
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r-1, by omega⟩
  rw [Nat.add_sub_cancel]
  set M := n * p^m with hMdef
  have hM : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hm : p^m ∣ M := dvd_mul_left _ _
  have hN : n * p^(m+1) = p * M := by rw [hMdef, pow_succ]; ring
  rw [hN]
  have e3 : 3*(m+1) = 3*m+3 := by ring
  rw [e3]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  push_cast [-Nat.cast_pow]
  unfold OeisA365026.a
  set f : ℕ → ℕ := fun j => (Nat.choose (5 * (p*M)) (2 * (p*M) - j)) ^ 2 * Nat.choose (p*M + j - 1) j with hf
  set g : ℕ → ℕ := fun k => (Nat.choose (5 * M) (2 * M - k)) ^ 2 * Nat.choose (M + k - 1) k with hg
  change (p:ℤ)^(3*m+3) ∣ ((∑ j ∈ range (2*(p*M)+1), f j : ℕ) : ℤ) - ((∑ k ∈ range (2*M+1), g k : ℕ) : ℤ)
  have split : ∑ j ∈ range (2*(p*M)+1), f j
      = (∑ k ∈ range (2*M+1), f (p*k))
        + ∑ j ∈ (range (2*(p*M)+1)).filter (fun j => ¬ p ∣ j), f j := by
    rw [← sum_filter_add_sum_filter_not (range (2*(p*M)+1)) (fun j => p ∣ j)]
    congr 1
    symm
    refine sum_bij (fun k _ => p * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      refine ⟨?_, dvd_mul_right _ _⟩
      have : p * k ≤ p * (2*M) := Nat.mul_le_mul_left _ (by omega)
      have e : p * (2*M) = 2*(p*M) := by ring
      omega
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro i hi
      simp only [mem_filter, mem_range] at hi
      obtain ⟨h1, k, rfl⟩ := hi
      refine ⟨k, mem_range.2 ?_, rfl⟩
      have e : 2*(p*M) = p * (2*M) := by ring
      have : p * k ≤ p * (2*M) := by omega
      have := Nat.le_of_mul_le_mul_left this hp.pos
      omega
  have rest : p^(3*m+3) ∣ ∑ j ∈ (range (2*(p*M)+1)).filter (fun j => ¬ p ∣ j), f j := by
    refine dvd_sum (fun j hj => ?_)
    simp only [mem_filter, mem_range] at hj
    obtain ⟨hj1, hj2⟩ := hj
    have hj0 : j ≠ 0 := fun h => hj2 (h ▸ dvd_zero _)
    have hpN : p^(m+1) ∣ p*M := by rw [pow_succ']; exact mul_dvd_mul_left _ hm
    have cop : ∀ y, ¬ p ∣ y → Nat.Coprime (p^(m+1)) y := fun y hy =>
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hy)
    have h2 : p^(m+1) ∣ Nat.choose (p*M + j - 1) j := by
      have h := Nat.choose_mul_succ_eq (p*M+j-1) j
      have e1 : p*M+j-1+1 = p*M+j := by omega
      have e2 : p*M+j-j = p*M := by omega
      rw [e1, e2] at h
      have : p^(m+1) ∣ Nat.choose (p*M + j - 1) j * (p*M+j) := by
        rw [h]; exact dvd_mul_of_dvd_right hpN _
      refine (cop _ ?_).dvd_of_dvd_mul_right this
      intro hd
      exact hj2 ((Nat.dvd_add_right (dvd_mul_right p M)).1 hd)
    have h1 : p^(m+1) ∣ Nat.choose (5*(p*M)) (2*(p*M) - j) := by
      set t := 2*(p*M) - j with ht
      have ht0 : t ≠ 0 := by
        intro h
        have : j = p * (2*M) := by
          have e : 2*(p*M) = p * (2*M) := by ring
          omega
        exact hj2 (this ▸ dvd_mul_right _ _)
      have hpt : ¬ p ∣ t := by
        intro hd
        have h2N : p ∣ 2*(p*M) := dvd_mul_of_dvd_right (dvd_mul_right p M) 2
        have := Nat.dvd_sub h2N hd
        have e : 2*(p*M) - t = j := by omega
        exact hj2 (e ▸ this)
      have h := Nat.add_one_mul_choose_eq (5*(p*M)-1) (t-1)
      have hpos : 0 < p*M := Nat.mul_pos hp.pos hM
      have e1 : 5*(p*M)-1+1 = 5*(p*M) := by omega
      have e2 : t-1+1 = t := by omega
      rw [e1, e2] at h
      have : p^(m+1) ∣ Nat.choose (5*(p*M)) t * t := by
        rw [← h]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpN 5) _
      exact (cop _ hpt).dvd_of_dvd_mul_right this
    have e : 3*m+3 = (m+1)*2 + (m+1) := by ring
    rw [e, pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h1 2) h2
  rw [split]
  have main : (p:ℤ)^(3*m+3) ∣ ∑ k ∈ range (2*M+1), ((f (p*k) : ℤ) - (g k : ℤ)) := by
    refine dvd_sum (fun k hk => ?_)
    have hk' : k ≤ 2*M := by have := mem_range.1 hk; omega
    exact Sol365.term p hp h5 M m k hM hm hk'
  have restz : (p:ℤ)^(3*m+3) ∣ ((∑ j ∈ (range (2*(p*M)+1)).filter (fun j => ¬ p ∣ j), f j : ℕ) : ℤ) := by
    exact_mod_cast rest
  have := dvd_add main restz
  rw [sum_sub_distrib] at this
  rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum (range (2*M+1)) g, add_sub_right_comm]
  exact this
