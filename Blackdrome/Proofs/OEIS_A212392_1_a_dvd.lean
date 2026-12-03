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
import Blackdrome.Statements.OEIS_A212392_1

open Polynomial OeisA212392

namespace BdA

noncomputable def T (D : ℕ) (l : List ℤ) : ℤ[X] :=
  ∑ i ∈ Finset.range (D + 1), C (l.getD i 0) * X ^ i

lemma coeff_T (D : ℕ) (l : List ℤ) (k : ℕ) :
    (T D l).coeff k = if k < D + 1 then l.getD k 0 else 0 := by
  simp only [T, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

lemma dvdT {D : ℕ} {p q : ℤ[X]} (h : ∀ k < D + 1, p.coeff k = q.coeff k) :
    X ^ (D + 1) ∣ p - q := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, h k hk, sub_self]

lemma mulT_spec (D : ℕ) (p q : List ℤ) :
    X ^ (D + 1) ∣ T D (mulT D p q) - T D p * T D q := by
  apply dvdT
  intro k hk
  rw [coeff_T, if_pos hk, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (T D p).coeff i * (T D q).coeff j)]
  have : (mulT D p q).getD k 0 = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
    unfold mulT
    simp [List.getD_eq_getElem?_getD, hk]
  rw [this]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coeff_T, coeff_T, if_pos (by omega), if_pos (by omega)]

lemma mulT_length (D : ℕ) (p q : List ℤ) : (mulT D p q).length = D + 1 := by
  simp [mulT]

lemma T_modify (D i : ℕ) (c : ℤ) (l : List ℤ) (hl : l.length = D + 1) (hi : i < D + 1) :
    T D (l.modify i (· + c)) = T D l + C c * X ^ i := by
  ext k
  rw [coeff_add, coeff_T, coeff_T, coeff_C_mul_X_pow]
  by_cases hk : k < D + 1
  · rw [if_pos hk, if_pos hk]
    have hk' : k < l.length := by omega
    by_cases h : i = k
    · subst h
      simp [List.getD_eq_getElem?_getD, List.getElem?_modify, hk']
    · have h' : k ≠ i := Ne.symm h
      simp [List.getD_eq_getElem?_getD, List.getElem?_modify, h, h']
  · rw [if_neg hk, if_neg hk, if_neg (by omega), add_zero]

noncomputable def hp (l : List ℤ) : ℤ[X] := l.foldr (fun c p => C c + X * p) 0

lemma coeff_hp (l : List ℤ) (k : ℕ) : (hp l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [hp]
  | cons c l ih =>
    have : hp (c :: l) = C c + X * hp l := rfl
    rw [this, coeff_add]
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_C, if_neg (Nat.succ_ne_zero k), zero_add, coeff_X_mul, ih]
      simp

lemma compT_spec (D : ℕ) (P Q : List ℤ) :
    (compT D P Q).length = D + 1 ∧
    X ^ (D + 1) ∣ T D (compT D P Q) - (hp P).comp (T D Q) := by
  induction P with
  | nil =>
    refine ⟨by simp [compT], ?_⟩
    have : T D (compT D [] Q) = 0 := by
      ext k
      rw [coeff_T]
      simp [compT, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      intro h
      simp [h]
    rw [this]
    simp [hp]
  | cons c P ih =>
    have e : compT D (c :: P) Q = (mulT D Q (compT D P Q)).modify 0 (· + c) := rfl
    have e' : hp (c :: P) = C c + X * hp P := rfl
    refine ⟨by rw [e]; simp [mulT_length], ?_⟩
    rw [e, e', T_modify D 0 c _ (mulT_length _ _ _) (by omega)]
    have h1 := mulT_spec D Q (compT D P Q)
    have h2 := dvd_mul_of_dvd_right ih.2 (T D Q)
    have := dvd_add h1 h2
    convert this using 1
    simp only [add_comp, mul_comp, C_comp, X_comp, pow_zero, mul_one]
    ring

noncomputable def Φ (A : ℤ[X]) : ℤ[X] := (X + A.comp A) ^ 2

lemma stepT_spec (D : ℕ) (hD : 1 < D + 1) (A : List ℤ)
    (h : X ∣ T D A) :
    X ^ (D + 1) ∣ T D (stepT D A) - Φ (T D A) := by
  set B := (compT D A A).modify 1 (· + 1) with hB
  have e : stepT D A = mulT D B B := by
    simp [stepT, hB]
  have hc := compT_spec D A A
  have hA : X ^ (D + 1) ∣ hp A - T D A := by
    apply dvdT
    intro k hk
    rw [coeff_hp, coeff_T, if_pos hk]
  have hA' : X ^ (D + 1) ∣ (hp A).comp (T D A) - (T D A).comp (T D A) := by
    obtain ⟨r, hr⟩ := hA
    rw [← sub_comp, hr, mul_comp, X_pow_comp]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h _) _
  have hBd : X ^ (D + 1) ∣ T D B - (X + (T D A).comp (T D A)) := by
    rw [hB, T_modify D 1 1 _ hc.1 hD]
    have := dvd_add hc.2 hA'
    convert this using 1
    simp only [map_one, one_mul, pow_one]
    ring
  rw [e]
  have h1 := mulT_spec D B B
  have h2 := dvd_mul_of_dvd_left hBd (T D B + (X + (T D A).comp (T D A)))
  have := dvd_add h1 h2
  convert this using 1
  unfold Φ
  ring

lemma X_dvd_comp (A B : ℤ[X]) (hA : X ∣ A) (hB : X ∣ B) : X ∣ A.comp B := by
  obtain ⟨r, rfl⟩ := hA
  rw [mul_comp, X_comp]
  exact dvd_mul_of_dvd_left hB _

lemma X_dvd_inner (A : ℤ[X]) (hA : X ∣ A) : X ∣ X + A.comp A :=
  dvd_add dvd_rfl (X_dvd_comp A A hA hA)

lemma Φ_contract (m : ℕ) (A A' : ℤ[X]) (hA : X ∣ A) (hA' : X ∣ A') (h : X ^ m ∣ A - A') :
    X ^ (m + 1) ∣ Φ A - Φ A' := by
  have h1 : X ^ m ∣ A.comp A - A'.comp A' := by
    have e : A.comp A - A'.comp A' = (A.comp A - A.comp A') + (A - A').comp A' := by
      rw [sub_comp]; ring
    rw [e]
    apply dvd_add
    · exact h.trans (by
        have := sub_dvd_eval_sub A A' (A.map C)
        rw [eval_map, eval_map] at this
        exact this)
    · obtain ⟨r, hr⟩ := h
      rw [hr, mul_comp, X_pow_comp]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hA' _) _
  have e : Φ A - Φ A' = (A.comp A - A'.comp A') * ((X + A.comp A) + (X + A'.comp A')) := by
    unfold Φ; ring
  rw [e, pow_succ]
  exact mul_dvd_mul h1 (dvd_add (X_dvd_inner A hA) (X_dvd_inner A' hA'))

lemma fixed (D : ℕ) (hD : 1 < D + 1) :
    ∃ A : ℤ[X], A = T D ((stepT D)^[D + 1] (List.replicate (D + 1) 0)) ∧ X ∣ A ∧
      X ^ (D + 1) ∣ A - Φ A := by
  set u : ℕ → List ℤ := fun m => (stepT D)^[m] (List.replicate (D + 1) 0) with hu
  have hs : ∀ m, u (m + 1) = stepT D (u m) := fun m => by
    simp only [hu, Function.iterate_succ_apply']
  have hX1 : (X : ℤ[X]) ∣ X ^ (D + 1) := dvd_pow_self X (by omega)
  have hX : ∀ m, X ∣ T D (u m) := by
    intro m
    induction m with
    | zero =>
      have : T D (u 0) = 0 := by
        ext k
        rw [coeff_T]
        simp [hu, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        intro h
        simp [h]
      rw [this]; exact dvd_zero _
    | succ m ih =>
      have h1 := hX1.trans (stepT_spec D hD (u m) ih)
      have h2 : X ∣ Φ (T D (u m)) := dvd_pow (X_dvd_inner _ ih) two_ne_zero
      have := dvd_add h1 h2
      rw [sub_add_cancel] at this
      rwa [hs]
  have hc : ∀ m, m ≤ D + 1 → X ^ m ∣ T D (u (m + 1)) - T D (u m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h0 := ih (by omega)
      have p : (X : ℤ[X]) ^ (m + 1) ∣ X ^ (D + 1) := pow_dvd_pow X hm
      have h1 := p.trans (stepT_spec D hD (u (m + 1)) (hX _))
      have h2 := p.trans (stepT_spec D hD (u m) (hX _))
      have h3 := Φ_contract m _ _ (hX (m + 1)) (hX m) h0
      have := dvd_add (dvd_sub h1 h2) h3
      rw [hs (m + 1)]
      nth_rewrite 2 [hs m]
      convert this using 1
      ring
  refine ⟨T D (u (D + 1)), rfl, hX _, ?_⟩
  have h1 := hc (D + 1) le_rfl
  have h2 := stepT_spec D hD (u (D + 1)) (hX _)
  rw [← hs] at h2
  have := dvd_sub h2 h1
  convert this using 1
  ring

lemma core (D : ℕ) (hD : 1 ≤ D) (A : ℤ[X]) (hdeg : A.natDegree ≤ D) (hX : X ∣ A)
    (hfix : X ^ (D + 1) ∣ A - Φ A) :
    ∃ z : ℤ, 3 * (A.coeff D : ℚ) / (D + 1) = z := by
  set f : ℤ →+* ℚ := Int.castRingHom ℚ with hf
  set P : ℚ[X] := A.map f with hP
  set F : ℚ[X] := ∑ i ∈ Finset.range (D + 1),
    C (3 * (A.coeff i : ℚ) / (i + 1)) * X ^ (i + 1) with hF
  have hFc : ∀ k, F.coeff (k + 1) = 3 * (A.coeff k : ℚ) / (k + 1) := by
    intro k
    rw [hF, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Nat.add_right_cancel_iff]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k)]
      simp
  have hF0 : F.coeff 0 = 0 := by
    rw [hF, finsetSum_coeff]
    simp [coeff_C_mul_X_pow]
  have hF' : derivative F = 3 * P := by
    ext k
    rw [coeff_derivative, hFc, show (3 : ℚ[X]) = C 3 by simp [map_ofNat], coeff_C_mul, hP,
      coeff_map]
    have : (k : ℚ) + 1 ≠ 0 := by positivity
    simp [hf]
    field_simp
  set G : ℤ[X] := (X + A.comp A) ^ 3 - 3 * A * A.comp A with hG
  set H : ℚ[X] := G.map f + F.comp P with hH
  have hdvd : X ^ (D + 1) ∣ derivative (F - H) := by
    have key : derivative (F - H) =
        ((A - Φ A).map f) * (3 * (1 + derivative (P.comp P))) := by
      have hm : (A - Φ A).map f = P - (X + P.comp P) ^ 2 := by
        simp [Φ, hP, Polynomial.map_comp]
      have hGm : G.map f = (X + P.comp P) ^ 3 - 3 * P * P.comp P := by
        simp [hG, hP, Polynomial.map_comp]
      rw [hm, hH, hGm]
      simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_comp F,
        hF', derivative_X, derivative_ofNat, mul_comp, ofNat_comp, Nat.cast_ofNat, map_ofNat]
      ring
    rw [key]
    apply dvd_mul_of_dvd_left
    have := Polynomial.map_dvd f hfix
    simpa using this
  have hcoef : ∀ N, N ≤ D + 1 → F.coeff N = H.coeff N := by
    intro N hN
    cases N with
    | zero =>
      have hA0 : A.coeff 0 = 0 := X_dvd_iff.mp hX
      have hP0 : P.eval 0 = 0 := by
        rw [← coeff_zero_eq_eval_zero, hP, coeff_map, hA0, map_zero]
      have hG0 : G.coeff 0 = 0 := by
        apply X_dvd_iff.mp
        exact dvd_sub (dvd_pow (X_dvd_inner A hX) three_ne_zero)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hX _) _)
      rw [hH, coeff_add, coeff_map, hG0, map_zero, zero_add, coeff_zero_eq_eval_zero (F.comp P),
        eval_comp, hP0, ← coeff_zero_eq_eval_zero]
    | succ k =>
      have := (X_pow_dvd_iff.mp hdvd) k (by omega)
      rw [coeff_derivative, coeff_sub] at this
      have h' : (k : ℚ) + 1 ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h')
  have hX2 : X ^ 2 ∣ A := by
    have p : (X : ℤ[X]) ^ 2 ∣ X ^ (D + 1) := pow_dvd_pow X (by omega)
    have h2 : X ^ 2 ∣ Φ A := pow_dvd_pow_of_dvd (X_dvd_inner A hX) 2
    have := dvd_add (p.trans hfix) h2
    rwa [sub_add_cancel] at this
  have hint : ∀ N, N ≤ D + 1 → ∃ z : ℤ, F.coeff N = z := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · exact ⟨0, by simp [h0, hF0]⟩
      have hterm : ∀ e, ∃ z : ℤ, F.coeff e * (P ^ e).coeff N = z := by
        intro e
        by_cases he : e < N
        · obtain ⟨z, hz⟩ := ih e he (by omega)
          refine ⟨z * (A ^ e).coeff N, ?_⟩
          rw [hz, hP, ← Polynomial.map_pow, coeff_map]
          simp [hf]
        · refine ⟨0, ?_⟩
          have : (A ^ e).coeff N = 0 := by
            have h1 : X ^ (2 * e) ∣ A ^ e := by
              rw [pow_mul]; exact pow_dvd_pow_of_dvd hX2 e
            exact X_pow_dvd_iff.mp h1 N (by omega)
          rw [hP, ← Polynomial.map_pow, coeff_map, this]
          simp
      choose g hg using hterm
      refine ⟨G.coeff N + ∑ e ∈ F.support, g e, ?_⟩
      rw [hcoef N hN, hH, coeff_add, coeff_map, comp_eq_sum_left, Polynomial.sum_def,
        finsetSum_coeff]
      push_cast
      simp only [coeff_C_mul, hg]
      simp [hf]
  obtain ⟨z, hz⟩ := hint (D + 1) le_rfl
  exact ⟨z, by rw [← hFc]; exact hz⟩

end BdA

public theorem solution : type_of% @_root_.OeisA212392.a_dvd := by
  intro n hn
  obtain ⟨A, hA, hX, hfix⟩ := BdA.fixed (3 * n - 1) (by omega)
  have hdeg : A.natDegree ≤ 3 * n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hA, BdA.coeff_T, if_neg (by omega)]
  obtain ⟨z, hz⟩ := BdA.core (3 * n - 1) (by omega) A hdeg hX hfix
  have hc : A.coeff (3 * n - 1) = a n := by
    rw [hA, BdA.coeff_T, if_pos (by omega)]
    rfl
  rw [hc] at hz
  have e : ((3 * n - 1 : ℕ) : ℚ) + 1 = 3 * n := by
    have : 3 * n - 1 + 1 = 3 * n := by omega
    exact_mod_cast this
  rw [e] at hz
  have hn' : (n : ℚ) ≠ 0 := by positivity
  refine ⟨z, ?_⟩
  have : (a n : ℚ) = (n : ℚ) * z := by
    rw [← hz]; field_simp
  exact_mod_cast this
