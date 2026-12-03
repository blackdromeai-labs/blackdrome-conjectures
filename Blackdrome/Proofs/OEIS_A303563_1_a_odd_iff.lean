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
import Blackdrome.Statements.OEIS_A303563_1

open PowerSeries OeisA303563

namespace Sol

lemma coeff_X_deriv {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * d⁄dX R f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

lemma deriv_pow_inv (B V : ℤ⟦X⟧) (h : B * V = 1) (E : ℕ) (hE : 1 ≤ E) :
    d⁄dX ℤ (V ^ E) = - (E : ℤ⟦X⟧) * (V ^ (E + 1) * d⁄dX ℤ B) := by
  have h1 : B * d⁄dX ℤ V + V * d⁄dX ℤ B = 0 := by
    have := congrArg (d⁄dX ℤ) h
    simpa [Derivation.leibniz, smul_eq_mul] using this
  have h2 : d⁄dX ℤ V = -(V ^ 2 * d⁄dX ℤ B) := by
    linear_combination V * h1 - d⁄dX ℤ V * h
  obtain ⟨m, rfl⟩ : ∃ m, E = m + 1 := ⟨E - 1, by omega⟩
  rw [derivative_pow, h2, Nat.add_sub_cancel]
  ring

lemma recur (B V : ℤ⟦X⟧) (h : B * V = 1) (h0 : coeff 0 B = 1) (E : ℕ) (hE : 1 ≤ E) (n : ℕ) :
    (n : ℤ) * coeff n (V ^ E) = ∑ i ∈ Finset.Icc 1 n,
      ((-(E:ℤ)) * (i : ℤ) - ((n - i : ℕ) : ℤ)) * coeff i B * coeff (n - i) (V ^ E) := by
  set Q := V ^ E with hQ
  have key : B * (X * d⁄dX ℤ Q) = C (-(E:ℤ)) * ((X * d⁄dX ℤ B) * Q) := by
    rw [hQ, deriv_pow_inv B V h E hE]
    have : C (-(E:ℤ)) = -(E : ℤ⟦X⟧) := by simp
    rw [this]
    linear_combination (-(E : ℤ⟦X⟧) * X * d⁄dX ℤ B * V ^ E) * h
  have := congrArg (coeff n) key
  rw [coeff_C_mul, coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simp only [coeff_X_deriv] at this
  have e : Finset.range n.succ = insert 0 (Finset.Icc 1 n) := by
    ext x; simp; omega
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0] at this
  simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Nat.sub_zero] at this
  rw [Finset.mul_sum] at this
  rw [eq_sub_of_add_eq this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma powCoeff_eq (L : List ℤ) (V : ℤ⟦X⟧) (h : (mk fun i => L.getD i 0) * V = 1)
    (h0 : L.getD 0 0 = 1) (E : ℕ) (hE : 1 ≤ E) (d : ℕ) :
    powCoeffZ L (-(E:ℤ)) d = coeff d (V ^ E) := by
  have hc : constantCoeff V = 1 := by
    have := congrArg constantCoeff h
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0] at this
    simpa using this
  have main : ∀ d, ((List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        ((-(E:ℤ)) * (i : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * L.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1]) = (List.range (d+1)).map (fun j => coeff j (V ^ E)) := by
    intro d
    induction d with
    | zero => simp [hc]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.range_succ (n := d+1), List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have r := recur _ V h (by rw [coeff_mk]; exact h0) E hE (d+1)
      have : (∑ i ∈ Finset.Icc 1 (d + 1),
        ((-(E:ℤ)) * (i : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * L.getD i 0 *
          ((List.range (d+1)).map (fun j => coeff j (V ^ E))).getD (d + 1 - i) 0)
          = ((d+1 : ℕ) : ℤ) * coeff (d+1) (V ^ E) := by
        rw [r]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        rw [coeff_mk]
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [this, Int.mul_ediv_cancel_left]
      positivity
  unfold powCoeffZ
  rw [main d]
  simp [List.getD_eq_getElem?_getD]

noncomputable def c (n : ℕ) : ZMod 2 := by
  classical exact if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

noncomputable def F : (ZMod 2)⟦X⟧ := mk c
noncomputable def y : (ZMod 2)⟦X⟧ := X * F
noncomputable def G : (ZMod 2)⟦X⟧ := 1 + y

lemma two0 : (2 : (ZMod 2)⟦X⟧) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  have h := congrArg (C (R := ZMod 2)) this
  rwa [map_ofNat, map_zero] at h

lemma coeff_sq (f : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n/2) f else 0 := by
  have hz : ∀ z : ZMod 2, z * z = z := by decide
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [sq, coeff_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal n) (fun p => p.1 = p.2)]
  have off : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      coeff p.1 f * coeff p.2 f = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [mul_comm (coeff p.2 f)]
      exact h2 _
    · intro p hp _ he
      simp only [Finset.mem_filter] at hp
      exact hp.2 (congrArg Prod.snd he)
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨by omega, fun e => hp.2 e.symm⟩
    · intro p _
      simp
  rw [off, add_zero]
  split_ifs with he
  · obtain ⟨m, hm⟩ := he
    have : (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 = p.2) = {(m, m)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [this, Finset.sum_singleton, show n / 2 = m by omega]
    exact hz _
  · apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact absurd ⟨p.1, by omega⟩ he

lemma F_eq : F = 1 + X * F ^ 2 := by
  classical
  ext n
  cases n with
  | zero =>
    have : c 0 = 1 := by
      unfold c; rw [if_pos ⟨0, rfl⟩]
    simp [F, this]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_sq]
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, F, coeff_mk]
    have key : (∃ k, n + 1 + 1 = 2 ^ k) ↔ (Even n ∧ ∃ k, n / 2 + 1 = 2 ^ k) := by
      constructor
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k =>
          rw [pow_succ] at hk
          refine ⟨⟨2 ^ k - 1, by omega⟩, k, by omega⟩
      · rintro ⟨⟨m, hm⟩, k, hk⟩
        exact ⟨k+1, by rw [pow_succ]; omega⟩
    unfold c
    by_cases he : Even n
    · rw [if_pos he]
      simp only [key, he, true_and]
    · rw [if_neg he, if_neg (fun h => he (key.1 h).1)]

lemma FG : F * G = 1 := by
  unfold G y
  linear_combination F_eq + (X * F ^ 2) * two0

lemma G_sq : G ^ 2 = G + X := by
  unfold G y
  linear_combination (X : (ZMod 2)⟦X⟧) * F_eq + (X ^ 2 * F ^ 2) * two0

lemma y_sq : y ^ 2 = y + X := by
  unfold y
  linear_combination (-X : (ZMod 2)⟦X⟧) * F_eq - X * two0

lemma S_coeff (n : ℕ) : ∀ j, n < 2 * j → coeff j (G ^ n + y ^ n) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j _
    rw [pow_zero, pow_zero, one_add_one_eq_two, two0, map_zero]
  | one =>
    intro j hj
    have : G ^ 1 + y ^ 1 = 1 := by
      unfold G
      linear_combination y * two0
    rw [this, coeff_one, if_neg (by omega)]
  | more n ih1 ih2 =>
    intro j hj
    have : G ^ (n+2) + y ^ (n+2) = (G ^ (n+1) + y ^ (n+1)) + X * (G ^ n + y ^ n) := by
      rw [pow_add G, pow_add y, G_sq, y_sq]; ring
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [this, map_add, coeff_succ_X_mul, ih2 _ (by omega), ih1 _ (by omega), add_zero]

lemma diag (k : ℕ) : coeff k (G ^ k) = 1 := by
  have hy : coeff k (y ^ k) = 1 := by
    unfold y
    rw [mul_pow]
    have := coeff_X_pow_mul (F ^ k) k 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, map_pow]
    have : constantCoeff F = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, F, coeff_mk]
      unfold c; rw [if_pos ⟨0, rfl⟩]
    rw [this, one_pow]
  cases k with
  | zero => simp
  | succ k =>
    have := S_coeff (k+1) (k+1) (by omega)
    rw [map_add, hy] at this
    have h2 : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
    exact h2 _ this

lemma main_coeff (k : ℕ) : ∀ m, coeff k (G ^ (m + k + 1)) = (Nat.choose m k : ZMod 2) := by
  have rec2 : ∀ n, G ^ (n+2) = G ^ (n+1) + X * G ^ n := by
    intro n; rw [pow_add, G_sq]; ring
  induction k with
  | zero =>
    intro m
    have : constantCoeff G = 1 := by simp [G, y]
    simp [this]
  | succ k ih =>
    intro m
    induction m with
    | zero =>
      rw [show 0 + (k+1) + 1 = k + 2 by omega, rec2, map_add, coeff_succ_X_mul, diag, diag,
        Nat.choose_zero_succ]
      decide
    | succ m ihm =>
      rw [show m + 1 + (k+1) + 1 = (m + k + 1) + 2 by omega, rec2, map_add, coeff_succ_X_mul,
        show m + k + 1 + 1 = m + (k+1) + 1 by omega, ihm, ih, Nat.choose_succ_succ']
      push_cast; ring

lemma even_ch (k : ℕ) (hk : 2 ≤ k) : Even (Nat.choose (k^2) k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (j+2)^2 = N + 2 := ⟨j^2 + 4*j + 2, by ring⟩
  have h1 := Nat.add_one_mul_choose_eq (N+1) (j+1)
  have h2 := Nat.add_one_mul_choose_eq N j
  have hN1 : N + 1 = (j+1) * (j+3) := by nlinarith
  have h3 : (N+1).choose (j+1) = (j+3) * N.choose j := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < j+1 by omega)
    rw [← h2, hN1]; ring
  have h4 : (N+2).choose (j+2) = (j+2) * ((j+3) * N.choose j) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < j+2 by omega)
    have hN' : N + 1 + 1 = (j+1+1)^2 := hN.symm
    rw [show N + 2 = N + 1 + 1 from rfl, show j + 2 = j + 1 + 1 from rfl, ← h1, h3, hN']
    ring
  rw [hN, h4, ← mul_assoc]
  exact (Nat.even_mul_succ_self (j+2)).mul_right _

def L (m : ℕ) : List ℤ := step^[m] [1, 1]

lemma L_succ (m : ℕ) : L (m+1) = step (L m) := by
  unfold L; rw [Function.iterate_succ_apply']

lemma L_len (m : ℕ) : (L m).length = m + 2 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [L_succ]; simp [step, ih]

lemma L_eq (m : ℕ) : L m = (List.range (m+2)).map a := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    have hs : ∃ v, L (m+1) = L m ++ [v] := ⟨_, by rw [L_succ]; rfl⟩
    obtain ⟨v, hv⟩ := hs
    have : a (m+2) = v := by
      show (L (m+2-1)).getD (m+2) 0 = v
      rw [show m + 2 - 1 = m + 1 by omega, hv]
      simp [List.getD_eq_getElem?_getD, L_len]
    rw [List.range_succ, List.map_append, hv, ih]
    simp [this]

lemma parity (k : ℕ) : (a k : ZMod 2) = c k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 2
    · interval_cases k
      · rw [a_0]; unfold c; rw [if_pos ⟨0, rfl⟩]; simp
      · rw [a_1]; unfold c; rw [if_pos ⟨1, rfl⟩]; simp
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    set k := m + 2 with hkm
    set E : ℕ := k^2 + k + 1 with hE
    set Bl := L m ++ [0] with hBl
    set B : ℤ⟦X⟧ := mk fun i => Bl.getD i 0 with hB
    have hget : ∀ i, i < k → Bl.getD i 0 = a i := by
      intro i hi
      rw [hBl, L_eq, ← hkm]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    have hgetk : Bl.getD k 0 = 0 := by
      rw [hBl]
      simp [List.getD_eq_getElem?_getD, L_len, ← hkm]
    have h0 : Bl.getD 0 0 = 1 := by rw [hget 0 (by omega), a_0]
    have hB0 : constantCoeff B = ((1 : ℤˣ) : ℤ) := by
      rw [← coeff_zero_eq_constantCoeff_apply, hB, coeff_mk, h0]; rfl
    set V := invOfUnit B 1 with hV
    have hBV : B * V = 1 := mul_invOfUnit B 1 hB0
    have hak : a k = powCoeffZ Bl (-(E:ℤ)) k / (E:ℤ) := by
      show (L (k-1)).getD k 0 = _
      rw [show k - 1 = m + 1 by omega, L_succ]
      unfold step
      simp only [L_len, ← hkm]
      simp [List.getD_eq_getElem?_getD, L_len, ← hkm, hE, hBl]
    rw [powCoeff_eq Bl V hBV h0 E (by omega)] at hak
    have hdvd : (E:ℤ) ∣ coeff k (V^E) := by
      have h1 : (k:ℤ) * coeff k (V^E) = (E:ℤ) * (- coeff k (X * (V^(E+1) * d⁄dX ℤ B))) := by
        rw [← coeff_X_deriv, deriv_pow_inv B V hBV E (by omega)]
        have : X * (-(E : ℤ⟦X⟧) * (V ^ (E + 1) * d⁄dX ℤ B))
            = C (-(E:ℤ)) * (X * (V ^ (E + 1) * d⁄dX ℤ B)) := by
          have : C (-(E:ℤ)) = -(E : ℤ⟦X⟧) := by simp
          rw [this]; ring
        rw [this, coeff_C_mul]; ring
      have cop : IsCoprime (E:ℤ) (k:ℤ) := by
        refine ⟨1, -((k:ℤ)+1), ?_⟩
        rw [hE]; push_cast; ring
      exact cop.dvd_of_dvd_mul_left ⟨_, h1⟩
    have hmul : a k * (E:ℤ) = coeff k (V^E) := by
      rw [hak, Int.ediv_mul_cancel hdvd]
    have hEodd : (E : ZMod 2) = 1 := by
      have : Odd E := by
        rw [hE, sq, show k * k + k = k * (k+1) by ring]
        exact (Nat.even_mul_succ_self k).add_one
      obtain ⟨t, ht⟩ := this
      have two : (2 : ZMod 2) = 0 := by decide
      rw [ht]; push_cast; rw [two]; ring
    set φ := Int.castRingHom (ZMod 2) with hφ
    set B2 := map φ B with hB2
    set V2 := map φ V with hV2
    have h12 : B2 * V2 = 1 := by rw [hB2, hV2, ← map_mul, hBV, map_one]
    set D := F - B2 with hD
    have hDlow : ∀ i, i < k → coeff i D = 0 := by
      intro i hi
      rw [hD, map_sub, hB2, coeff_map, hB, coeff_mk, hget i hi, F, coeff_mk, hφ]
      simp [ih i hi]
    have hDk : coeff k D = c k := by
      rw [hD, map_sub, hB2, coeff_map, hB, coeff_mk, hgetk, F, coeff_mk]
      simp
    have hVG : V2 - G = D * (V2 * G) := by
      rw [hD]
      linear_combination (-V2) * FG + G * h12
    have lead : ∀ S : (ZMod 2)⟦X⟧, coeff k (D * S) = c k * constantCoeff S := by
      intro S
      rw [coeff_mul, Finset.sum_eq_single (k, 0)]
      · simp [hDk]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have : p.1 < k := by
          rcases lt_or_ge p.1 k with h | h
          · exact h
          · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
        rw [hDlow _ this, zero_mul]
      · intro h; simp at h
    have cG : constantCoeff G = 1 := by simp [G, y]
    have cF : constantCoeff F = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, F, coeff_mk]
      unfold c; rw [if_pos ⟨0, rfl⟩]
    have cB : constantCoeff B2 = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hB2, coeff_map, hB, coeff_mk, h0, map_one]
    have cV : constantCoeff V2 = 1 := by
      have := congrArg constantCoeff h12
      rwa [map_mul, cB, one_mul, map_one] at this
    have hpow : V2^E - G^E = D * (V2 * G * ∑ i ∈ Finset.range E, V2^i * G^(E-1-i)) := by
      rw [← geom_sum₂_mul, hVG]; ring
    have hfin : coeff k (V2^E) = c k := by
      have := congrArg (coeff k) hpow
      rw [map_sub, lead] at this
      have hG : coeff k (G^E) = 0 := by
        rw [hE, main_coeff, ZMod.natCast_eq_zero_iff_even]
        exact even_ch k (by omega)
      rw [hG, sub_zero] at this
      rw [this]
      simp [cV, cG, hEodd]
    have := congrArg φ hmul
    rw [map_mul, map_natCast, hEodd, mul_one, ← coeff_map, map_pow, ← hV2, hfin] at this
    simpa [hφ] using this

end Sol

public theorem solution : type_of% @_root_.OeisA303563.a_odd_iff := by
  intro n
  have h := Sol.parity n
  have e : (a n % 2 = 1) ↔ (a n : ZMod 2) = 1 := by
    have := ZMod.intCast_eq_intCast_iff' (a n) 1 2
    simpa using this.symm
  rw [e, h]
  unfold Sol.c
  split_ifs with hn
  · simp [hn]
  · simp [hn]
