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

public import Blackdrome.Statements.OEIS_A303562_1
import Blackdrome.Statements.OEIS_A303562_1

open PowerSeries OeisA303562

namespace Sol

lemma deriv_zpow {R : Type*} [CommRing R] (u : R⟦X⟧ˣ) (e : ℤ) :
    d⁄dX R ((u ^ e : R⟦X⟧ˣ) : R⟦X⟧) * (u : R⟦X⟧)
      = (e : R⟦X⟧) * ((u ^ e : R⟦X⟧ˣ) : R⟦X⟧) * d⁄dX R (u : R⟦X⟧) := by
  induction e using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    push_cast at ih ⊢
    linear_combination (u : R⟦X⟧) * ih
  | pred i ih =>
    have h : u ^ (-(i:ℤ)) = u ^ (-(i:ℤ) - 1) * u := by
      rw [← zpow_add_one]; congr 1; ring
    rw [h, Units.val_mul, Derivation.leibniz] at ih
    simp only [smul_eq_mul] at ih
    apply (Units.mul_left_inj u).mp
    push_cast at ih ⊢
    linear_combination ih

noncomputable def ser (B : List ℤ) : ℤ⟦X⟧ := PowerSeries.mk fun i => B.getD i 0

lemma miller (B : List ℤ) (u : ℤ⟦X⟧ˣ) (hu : (u : ℤ⟦X⟧) = ser B) (h0 : B.getD 0 0 = 1)
    (e : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
        coeff (k + 1 - i) ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))
      = ((k + 1 : ℕ) : ℤ) * coeff (k+1) ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  set Q : ℤ⟦X⟧ := ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hQ
  have hd := deriv_zpow u e
  rw [← hQ, hu] at hd
  have hX : ser B * (X * d⁄dX ℤ Q) = C e * ((X * d⁄dX ℤ (ser B)) * Q) := by
    have : (C e : ℤ⟦X⟧) = (e : ℤ⟦X⟧) := by simp
    rw [this]
    linear_combination (X : ℤ⟦X⟧) * hd
  have hc : ∀ (f : ℤ⟦X⟧) (n : ℕ), coeff n (X * d⁄dX ℤ f) = (n:ℤ) * coeff n f := by
    intro f n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have := congrArg (coeff (k+1)) hX
  rw [coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simp only [hc] at this
  simp only [ser, coeff_mk] at this
  rw [Finset.mul_sum] at this
  have h2 : ∑ i ∈ Finset.range (k+1+1),
      (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * coeff (k + 1 - i) Q = 0 := by
    rw [Finset.sum_congr rfl (g := fun (i:ℕ) => e * ((i:ℤ) * B.getD i 0 * coeff (k+1-i) Q)
        - B.getD i 0 * (((k+1-i:ℕ):ℤ) * coeff (k+1-i) Q)) (fun (i:ℕ) _ => by ring),
      Finset.sum_sub_distrib, sub_eq_zero]
    exact this.symm
  have h3 : Finset.range (k+1+1) = insert 0 (Finset.Icc 1 (k+1)) := by
    ext i; simp; omega
  rw [h3, Finset.sum_insert (by simp)] at h2
  rw [h0] at h2
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.sub_zero, mul_one] at h2
  linear_combination h2

lemma powCoeffZ_eq (B : List ℤ) (u : ℤ⟦X⟧ˣ) (hu : (u : ℤ⟦X⟧) = ser B) (h0 : B.getD 0 0 = 1)
    (e : ℤ) (d : ℕ) :
    powCoeffZ B e d = coeff d ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  set Q : ℤ⟦X⟧ := ((u ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hQ
  have hu1 : constantCoeff (u : ℤ⟦X⟧) = 1 := by
    rw [hu, ← coeff_zero_eq_constantCoeff_apply]; simp [ser, ← List.getD_eq_getElem?_getD, h0]
  have hQ0 : coeff 0 Q = 1 := by
    have : Units.map (constantCoeff (R := ℤ)).toMonoidHom u = 1 := by
      ext1; simpa using hu1
    have h : Units.map (constantCoeff (R := ℤ)).toMonoidHom (u ^ e) = 1 := by
      rw [map_zpow, this, one_zpow]
    rw [coeff_zero_eq_constantCoeff_apply]
    exact congrArg Units.val h
  have key : ∀ m, ((List.range m).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (e * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]) = (List.range (m+1)).map (fun j => coeff j Q) := by
    intro m
    induction m with
    | zero => simp [← coeff_zero_eq_constantCoeff_apply, hQ0]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      conv_rhs => rw [List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have hs : (∑ i ∈ Finset.Icc 1 (m + 1),
          (e * (i : ℤ) - ((m + 1 - i : ℕ) : ℤ)) * B.getD i 0 *
            ((List.range (m+1)).map (fun j => coeff j Q)).getD (m + 1 - i) 0)
          = ((m + 1 : ℕ) : ℤ) * coeff (m+1) Q := by
        rw [← miller B u hu h0 e m]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hlt : m + 1 - i < m + 1 := by omega
        congr 1
        rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
        simp [hQ]
      rw [hs]
      exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold powCoeffZ
  rw [key d, List.getD_eq_getElem _ _ (by simp)]
  simp

lemma dvd_coeff (u : ℤ⟦X⟧ˣ) (E k : ℕ) (hk : 1 ≤ k) (hc : Nat.Coprime E k) :
    (E:ℤ) ∣ coeff k ((u ^ (-(E:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have hd := deriv_zpow u (-(E:ℤ))
  set Q : ℤ⟦X⟧ := ((u ^ (-(E:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hQ
  have h1 : d⁄dX ℤ Q = C (-(E:ℤ)) * (Q * d⁄dX ℤ (u:ℤ⟦X⟧) * ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
    have : (C (-(E:ℤ)) : ℤ⟦X⟧) = ((-(E:ℤ) : ℤ) : ℤ⟦X⟧) := by simp
    rw [this]
    have h2 := congrArg (fun t => t * ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) hd
    simp only [mul_assoc, Units.mul_inv, mul_one] at h2
    rw [h2]; ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have h3 := congrArg (coeff j) h1
  rw [coeff_derivative, coeff_C_mul] at h3
  have h4 : (E:ℤ) ∣ coeff (j+1) Q * ((j+1 : ℕ) : ℤ) := by
    push_cast
    rw [h3]
    exact Dvd.dvd.mul_right (dvd_neg.mpr dvd_rfl) _
  exact (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_right h4

lemma coeff_mul_of_dvd {R : Type*} [CommRing R] (D p : R⟦X⟧) (k : ℕ) (h : X ^ k ∣ D) :
    coeff k (D * p) = coeff k D * constantCoeff p := by
  obtain ⟨D', rfl⟩ := h
  have : ∀ f : R⟦X⟧, coeff k (X ^ k * f) = constantCoeff f := by
    intro f
    have := coeff_X_pow_mul f k 0
    simpa using this
  rw [mul_assoc, this, this, map_mul]

lemma coeff_pow_diff {R : Type*} [CommRing R] (p q : R⟦X⟧) (k : ℕ)
    (hp : constantCoeff p = 1) (hq : constantCoeff q = 1) (h : X ^ k ∣ p - q) (n : ℕ) :
    X ^ k ∣ p ^ n - q ^ n ∧ coeff k (p^n) - coeff k (q^n) = n * coeff k (p - q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : p ^ (n+1) - q ^ (n+1) = (p^n - q^n) * p + (p - q) * q ^ n := by ring
    refine ⟨?_, ?_⟩
    · rw [e]; exact dvd_add (ih.1.mul_right _) (h.mul_right _)
    · rw [← map_sub, e, map_add, coeff_mul_of_dvd _ _ _ ih.1, coeff_mul_of_dvd _ _ _ h,
        hp, map_pow, hq, map_sub, ih.2]
      push_cast; ring

lemma coeff_neg_pow (u v : (ZMod 2)⟦X⟧ˣ) (k : ℕ)
    (hu : constantCoeff (u : (ZMod 2)⟦X⟧) = 1) (hv : constantCoeff (v : (ZMod 2)⟦X⟧) = 1)
    (h : X ^ k ∣ (u : (ZMod 2)⟦X⟧) - (v : (ZMod 2)⟦X⟧)) (E : ℕ) :
    coeff k ((u ^ (-(E:ℤ)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
      - coeff k ((v ^ (-(E:ℤ)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
      = -(E * coeff k ((u : (ZMod 2)⟦X⟧) - (v : (ZMod 2)⟦X⟧))) := by
  have inv1 : ∀ w : (ZMod 2)⟦X⟧ˣ, constantCoeff (w : (ZMod 2)⟦X⟧) = 1 →
      constantCoeff ((w⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) = 1 := by
    intro w hw
    have := congrArg (constantCoeff (R := ZMod 2)) w.mul_inv
    rwa [map_mul, hw, one_mul, map_one] at this
  have e : ((u⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) - ((v⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
      = -(((u : (ZMod 2)⟦X⟧) - v) * (((u⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) * ((v⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧))) := by
    linear_combination ((v⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) * u.mul_inv
      - ((u⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) * v.mul_inv
  have hd : X ^ k ∣ ((u⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) - ((v⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) := by
    rw [e]; exact (h.mul_right _).neg_right
  have := (coeff_pow_diff _ _ k (inv1 u hu) (inv1 v hv) hd E).2
  have conv : ∀ w : (ZMod 2)⟦X⟧ˣ, ((w ^ (-(E:ℤ)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
      = ((w⁻¹ : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) ^ E := by
    intro w
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [conv, conv, this, e, map_neg, coeff_mul_of_dvd _ _ _ h, map_mul, inv1 u hu, inv1 v hv]
  ring

noncomputable def F : (ZMod 2)⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n => if ∃ k : ℕ, 3 * n + 1 = 4 ^ k then 1 else 0

lemma F_eq : F = 1 + X * F ^ 4 := by
  classical
  have sq : ∀ f : (ZMod 2)⟦X⟧, f ^ 2 = expand 2 two_ne_zero f := by
    intro f
    have := MvPowerSeries.map_frobenius_expand (p := 2) two_ne_zero (f := f)
    rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at this
    exact this.symm
  have h4 : ∀ n, coeff n (F ^ 4) = if 4 ∣ n then coeff (n/4) F else 0 := by
    intro n
    have : F ^ 4 = expand 2 two_ne_zero (expand 2 two_ne_zero F) := by
      rw [← sq, ← sq, ← pow_mul]
    rw [this, ← expand_mul, coeff_expand]
  ext n
  cases n with
  | zero =>
    have : ∃ k : ℕ, 3 * 0 + 1 = 4 ^ k := ⟨0, rfl⟩
    rw [map_add, coeff_zero_X_mul, add_zero, coeff_one, if_pos rfl]
    simp only [F, coeff_mk]
    exact if_pos this
  | succ n =>
    rw [map_add, coeff_succ_X_mul, h4]
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add]
    have iff : (∃ k : ℕ, 3 * (n+1) + 1 = 4 ^ k) ↔ 4 ∣ n ∧ ∃ k : ℕ, 3 * (n/4) + 1 = 4 ^ k := by
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          rw [pow_succ] at hk
          have h1 : 4 ∣ n := by omega
          refine ⟨h1, k, by omega⟩
      · rintro ⟨h1, k, hk⟩
        refine ⟨k+1, ?_⟩
        rw [pow_succ]; omega
    simp only [F, coeff_mk, iff]
    by_cases h : 4 ∣ n <;> simp [h]

lemma F_const : constantCoeff F = 1 := by
  rw [F_eq]; simp

noncomputable def Fu : (ZMod 2)⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (by rw [F_const]; exact isUnit_one) : IsUnit F).unit

lemma Fu_val : (Fu : (ZMod 2)⟦X⟧) = F := rfl

noncomputable def Wu : (ZMod 2)⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X : (ZMod 2)⟦X⟧)).unit

lemma Wu_val : (Wu : (ZMod 2)⟦X⟧) = 1 + X := rfl

lemma const_zpow (u : (ZMod 2)⟦X⟧ˣ) (s : ℤ) :
    coeff 0 ((u ^ s : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  have h : Units.map (constantCoeff (R := ZMod 2)).toMonoidHom (u ^ s) = 1 :=
    Subsingleton.elim _ _
  exact congrArg Units.val h

lemma four_choose (m : ℕ) : ((Nat.choose (4*(m+1)) (m+1) : ℕ) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  have h := Nat.add_one_mul_choose_eq (4*m+3) m
  have e : 4*m+3+1 = 4*(m+1) := by ring
  rw [e] at h
  have : Nat.choose (4*(m+1)) (m+1) = 4 * Nat.choose (4*m+3) m := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
    rw [Nat.succ_eq_add_one, ← h]; ring
  rw [this]
  exact Dvd.dvd.mul_right (by norm_num) _

lemma lagr (m : ℕ) : ∀ s : ℤ, coeff m ((Fu ^ s : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
    = coeff m ((Wu ^ (4*(m:ℤ) + s) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) := by
  induction m with
  | zero => intro s; rw [const_zpow, const_zpow]
  | succ m ih =>
    let D : ℤ → ZMod 2 := fun s =>
      coeff (m+1) ((Fu ^ s : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
      - coeff (m+1) ((Wu ^ (4*((m+1 : ℕ):ℤ) + s) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
    have step : ∀ s, D (s+1) = D s := by
      intro s
      have hF : ((Fu ^ (s+1) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
          = ((Fu ^ s : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
            + X * ((Fu ^ (s+4) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) := by
        have h4 : Fu ^ (s+4) = Fu ^ s * Fu ^ 4 := by
          rw [zpow_add]; norm_cast
        rw [zpow_add_one, h4, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Fu_val]
        linear_combination ((Fu ^ s : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) * F_eq
      have hW : ((Wu ^ (4*((m+1 : ℕ):ℤ) + (s+1)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
          = ((Wu ^ (4*((m+1 : ℕ):ℤ) + s) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧)
            + X * ((Wu ^ (4*((m+1 : ℕ):ℤ) + s) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) := by
        rw [← add_assoc, zpow_add_one, Units.val_mul, Wu_val]; ring
      have e : 4 * (m:ℤ) + (s+4) = 4*((m+1 : ℕ):ℤ) + s := by push_cast; ring
      simp only [D]
      rw [hF, hW, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih (s+4), e]
      ring
    have D0 : D 0 = 0 := by
      have e : 4*((m+1 : ℕ):ℤ) + 0 = ((4*(m+1) : ℕ) : ℤ) := by push_cast; ring
      simp only [D]
      rw [e, zpow_natCast, zpow_zero, Units.val_pow_eq_pow_val, Wu_val, Units.val_one,
        ← binomialSeries_nat (R := ℤ) (A := ZMod 2)]
      simp only [binomialSeries_coeff, Ring.choose_natCast, coeff_one, Nat.succ_ne_zero, if_false]
      simp [four_choose]
    have all : ∀ s, D s = 0 := by
      intro s
      induction s using Int.induction_on with
      | zero => exact D0
      | succ i h => rw [step]; exact h
      | pred i h =>
        have := step (-(i:ℤ) - 1)
        rw [sub_add_cancel] at this
        rw [← this]; exact h
    intro s
    exact sub_eq_zero.mp (all s)

lemma even_ch (k : ℕ) (hk : 2 ≤ k) : 2 ∣ Nat.choose (k*k) k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (j+2)*(j+2) = N + 2 := ⟨j*j+4*j+2, by ring⟩
  have h1 := Nat.add_one_mul_choose_eq (N+1) (j+1)
  have a1 : Nat.choose ((j+2)*(j+2)) (j+2) = (j+2) * Nat.choose (N+1) (j+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < j+2 by omega)
    rw [hN]
    have : N+1+1 = N+2 := rfl
    have : j+1+1 = j+2 := rfl
    simp only [*] at h1
    rw [← h1, ← hN]; ring
  rcases Nat.even_or_odd j with he | ho
  · rcases Nat.even_or_odd (j+2) with he2 | ho2
    · rw [a1]; exact Dvd.dvd.mul_right he2.two_dvd _
    · exact absurd (he.add even_two) (Nat.not_even_iff_odd.mpr ho2)
  · have h2 := Nat.add_one_mul_choose_eq N j
    have a2 : Nat.choose (N+1) (j+1) = (j+3) * Nat.choose N j := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
      rw [← h2]
      have : N + 1 = (j+3)*(j+1) := by nlinarith
      rw [this]; ring
    rw [a1, a2]
    have : 2 ∣ j + 3 := by
      obtain ⟨t, ht⟩ := ho
      exact ⟨t+2, by omega⟩
    exact Dvd.dvd.mul_left (this.mul_right _) _

lemma F_vanish (k : ℕ) (hk : 2 ≤ k) :
    coeff k ((Fu ^ (-(((k^2+3*k+1 : ℕ)) : ℤ)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M, k * k = M + k := ⟨k*k - k, by
    have : k ≤ k * k := Nat.le_mul_self k
    omega⟩
  rw [lagr]
  have e : 4 * (k:ℤ) + -(((k^2+3*k+1 : ℕ)) : ℤ) = -(((M+1 : ℕ)) : ℤ) := by
    have : (k:ℤ) * k = M + k := by exact_mod_cast hM
    push_cast; linear_combination -this
  have u : Wu ^ (M+1) = (invOneSubPow (ZMod 2) (M+1))⁻¹ := by
    ext1
    rw [Units.val_pow_eq_pow_val, Wu_val]
    change _ = (invOneSubPow (ZMod 2) (M+1)).inv
    rw [invOneSubPow_inv_eq_one_sub_pow]
    have : (1 + X : (ZMod 2)⟦X⟧) = 1 - X := by
      have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
        have := congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
        rwa [map_ofNat, map_zero] at this
      linear_combination (X : (ZMod 2)⟦X⟧) * h2
    rw [this]
  rw [e, zpow_neg, zpow_natCast, u, inv_inv, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
    Nat.choose_symm_add, ← hM, ZMod.natCast_eq_zero_iff]
  exact even_ch k hk

abbrev L (m : ℕ) : List ℤ := step^[m] [1, 1]

lemma L_succ (m : ℕ) : L (m+1) = step (L m) := Function.iterate_succ_apply' _ _ _

lemma L_len (m : ℕ) : (L m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ]; simp [step, ih]

lemma L_get (m i : ℕ) (hi : i < m + 2) : (L m).getD i 0 = a i := by
  induction m with
  | zero =>
    interval_cases i
    · decide +kernel
    · decide +kernel
  | succ m ih =>
    by_cases h : i < m + 2
    · rw [← ih h, L_succ]
      unfold step
      simp only
      rw [List.getD_append _ _ _ _ (by rw [L_len]; exact h)]
    · have : i = m + 2 := by omega
      subst this
      rfl

lemma main (n : ℕ) : (a n : ZMod 2) = coeff n F := by
  classical
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 2
    · have : coeff k F = 1 := by
        interval_cases k
        · have : ∃ j : ℕ, 3 * 0 + 1 = 4 ^ j := ⟨0, rfl⟩
          simp only [F, coeff_mk]
          exact if_pos this
        · have : ∃ j : ℕ, 3 * 1 + 1 = 4 ^ j := ⟨1, rfl⟩
          simp only [F, coeff_mk]
          exact if_pos this
      rw [this]
      interval_cases k
      · rw [a_0]; rfl
      · rw [a_1]; rfl
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k-2, by omega⟩
      set k := m + 2 with hkdef
      set E : ℕ := k^2+3*k+1 with hE
      set B : List ℤ := L m ++ [0] with hB
      have hlen : (L m).length = k := L_len m
      have hBlt : ∀ i < k, B.getD i 0 = a i := by
        intro i hi
        rw [hB, List.getD_append _ _ _ _ (by omega)]
        exact L_get m i hi
      have hBk : B.getD k 0 = 0 := by
        rw [hB, List.getD_append_right _ _ _ _ (by omega), hlen]
        simp
      have h0 : B.getD 0 0 = 1 := by rw [hBlt 0 (by omega), a_0]
      have hunit : IsUnit (ser B) := by
        rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
        simp only [ser, coeff_mk, h0, isUnit_one]
      set u := hunit.unit with hu
      have huv : (u : ℤ⟦X⟧) = ser B := rfl
      set c := coeff k ((u ^ (-(E:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) with hc
      have hak : a k = c / (E:ℤ) := by
        have h1 : a k = (L (m+1)).getD k 0 := (L_get (m+1) k (by omega)).symm
        rw [h1, L_succ]
        unfold step
        simp only [hlen]
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp only [List.getD_cons_zero]
        rw [← hB, ← hE, powCoeffZ_eq B u huv h0]
      have hcop : Nat.Coprime E k := by
        have : E = 1 + k * (k + 3) := by rw [hE]; ring
        rw [this, Nat.coprime_add_mul_left_left]
        exact Nat.coprime_one_left _
      have hdvd := dvd_coeff u E k (by omega) hcop
      rw [← hc] at hdvd
      have hmul : (E:ℤ) * a k = c := by rw [hak]; exact Int.mul_ediv_cancel' hdvd
      have hEodd : (E : ZMod 2) = 1 := by
        have : Odd E := by
          have h1 : Even (k * (k+3)) := by
            rcases Nat.even_or_odd k with h | h
            · exact h.mul_right _
            · exact (h.add_odd (by decide)).mul_left _
          have : E = k*(k+3) + 1 := by rw [hE]; ring
          rw [this]; exact h1.add_one
        obtain ⟨t, ht⟩ := this
        have two : (2 : ZMod 2) = 0 := by decide
        rw [ht]; push_cast; rw [two]; ring
      set φ := PowerSeries.map (Int.castRingHom (ZMod 2)) with hφ
      set v : (ZMod 2)⟦X⟧ˣ := Units.map φ.toMonoidHom u with hv
      have hvv : (v : (ZMod 2)⟦X⟧) = φ (ser B) := rfl
      have hcv : (c : ZMod 2) = coeff k ((v ^ (-(E:ℤ)) : (ZMod 2)⟦X⟧ˣ) : (ZMod 2)⟦X⟧) := by
        rw [hv, ← map_zpow]
        change _ = coeff k (φ ((u ^ (-(E:ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))
        rw [hφ, coeff_map, ← hc, eq_intCast]
      have hcoeff : ∀ i, coeff i (v : (ZMod 2)⟦X⟧) = ((B.getD i 0 : ℤ) : ZMod 2) := by
        intro i
        rw [hvv, hφ, coeff_map]
        simp only [ser, coeff_mk, eq_intCast]
      have hv0 : constantCoeff (v : (ZMod 2)⟦X⟧) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hcoeff, h0, Int.cast_one]
      have hdiv : X ^ k ∣ (v : (ZMod 2)⟦X⟧) - (Fu : (ZMod 2)⟦X⟧) := by
        rw [X_pow_dvd_iff]
        intro i hi
        rw [map_sub, hcoeff, Fu_val, hBlt i hi, ih i hi, sub_self]
      have hF0 : constantCoeff (Fu : (ZMod 2)⟦X⟧) = 1 := F_const
      have := coeff_neg_pow v Fu k hv0 hF0 hdiv E
      rw [← hcv, F_vanish k (by omega), sub_zero, map_sub, hcoeff, hBk, Fu_val, Int.cast_zero,
        hEodd] at this
      have h5 := congrArg (fun z : ℤ => (z : ZMod 2)) hmul
      simp only [Int.cast_mul, Int.cast_natCast, hEodd, one_mul] at h5
      rw [h5, this]; ring

end Sol

public theorem solution : type_of% @_root_.OeisA303562.a_odd_iff := by
  intro n
  classical
  have h := Sol.main n
  have h2 : a n % 2 = 1 ↔ (a n : ZMod 2) = 1 := by
    have : ((1:ℤ) : ZMod 2) = 1 := Int.cast_one
    rw [← this, ZMod.intCast_eq_intCast_iff']
    norm_num
  rw [h2, h]
  simp only [Sol.F, coeff_mk]
  by_cases hp : ∃ k : ℕ, 3 * n + 1 = 4 ^ k
  · simp [hp]
  · simp [hp]
