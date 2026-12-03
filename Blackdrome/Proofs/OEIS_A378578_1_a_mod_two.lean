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
import Blackdrome.Statements.OEIS_A378578_1

open OeisA378578 PowerSeries

namespace Sol378578

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma rem3_parity : ∀ f m : ℕ, ((rem3 f m : ℕ) : ZMod 2) = (m : ZMod 2) := by
  intro f
  induction f with
  | zero => intro m; rfl
  | succ f ih =>
    intro m
    rw [rem3]
    split_ifs with h
    · rw [ih]
      have h3 : m = 3 * (m / 3) := by omega
      conv_rhs => rw [h3]
      rw [Nat.cast_mul]
      have : ((3 : ℕ) : ZMod 2) = 1 := by decide
      rw [this, one_mul]
    · rfl

noncomputable def G : (ZMod 2)⟦X⟧ := mk fun n => (a n : ZMod 2)

lemma getD_app_lt (l : List ℕ) (x i : ℕ) (h : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_eq (l : List ℕ) (x i : ℕ) (h : i = l.length) :
    (l ++ [x]).getD i 0 = x := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma cv_cast (x y : List ℕ) (n : ℕ) (f g : (ZMod 2)⟦X⟧)
    (hx : ∀ i ≤ n, ((x.getD i 0 : ℕ) : ZMod 2) = coeff i f)
    (hy : ∀ i ≤ n, ((y.getD i 0 : ℕ) : ZMod 2) = coeff i g) :
    ((cv x y n : ℕ) : ZMod 2) = coeff n (f * g) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.cast_mul, hx i (by omega), hy (n - i) (by omega)]

lemma inv (k : ℕ) :
    let s := (step^[k]) ([1], [1], [1])
    s.1.length = k + 1 ∧ s.2.1.length = k + 1 ∧ s.2.2.length = k + 1 ∧
    (∀ i ≤ k, s.1.getD i 0 = a i) ∧
    (∀ i ≤ k, ((s.2.1.getD i 0 : ℕ) : ZMod 2) = coeff i (G * G)) ∧
    (∀ i ≤ k, ((s.2.2.getD i 0 : ℕ) : ZMod 2) = coeff i (G * (G * G))) := by
  induction k with
  | zero =>
    have h0 : a 0 = 1 := by decide +kernel
    have hG : constantCoeff G = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [G, h0]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [h0]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [hG]
    · intro i hi
      obtain rfl : i = 0 := by omega
      simp [hG]
  | succ k ih =>
    intro s
    have hs : s = step ((step^[k]) ([1], [1], [1])) := Function.iterate_succ_apply' _ _ _
    have ha : s.1.getD (k + 1) 0 = a (k + 1) := rfl
    obtain ⟨l1, l2, l3, h1, h2, h3⟩ := ih
    generalize hu : (step^[k]) ([1], [1], [1]) = u at *
    obtain ⟨A, B, C⟩ := u
    simp only at l1 l2 l3 h1 h2 h3
    set x := rem3 (C.getD k 0) (C.getD k 0) with hx
    set A' := A ++ [x] with hA'
    set B' := B ++ [cv A' A' (k+1)] with hB'
    set C' := C ++ [cv A' B' (k+1)] with hC'
    have hs' : s = (A', B', C') := by
      rw [hs]
      simp only [step, l1, Nat.add_sub_cancel, hC', hB', hA', hx]
    rw [hs'] at ha ⊢
    simp only at ha ⊢
    have hA : ∀ i ≤ k + 1, A'.getD i 0 = a i := by
      intro i hi
      rcases Nat.lt_or_ge i (k+1) with h | h
      · rw [hA', getD_app_lt _ _ _ (by omega)]
        exact h1 i (by omega)
      · obtain rfl : i = k + 1 := by omega
        exact ha
    have hAG : ∀ i ≤ k + 1, ((A'.getD i 0 : ℕ) : ZMod 2) = coeff i G := by
      intro i hi
      rw [hA i hi]
      simp [G]
    have hB : ∀ i ≤ k + 1, ((B'.getD i 0 : ℕ) : ZMod 2) = coeff i (G * G) := by
      intro i hi
      rcases Nat.lt_or_ge i (k+1) with h | h
      · rw [hB', getD_app_lt _ _ _ (by omega)]
        exact h2 i (by omega)
      · obtain rfl : i = k + 1 := by omega
        rw [hB', getD_app_eq _ _ _ l2.symm]
        exact cv_cast _ _ _ _ _ hAG hAG
    have hC : ∀ i ≤ k + 1, ((C'.getD i 0 : ℕ) : ZMod 2) = coeff i (G * (G * G)) := by
      intro i hi
      rcases Nat.lt_or_ge i (k+1) with h | h
      · rw [hC', getD_app_lt _ _ _ (by omega)]
        exact h3 i (by omega)
      · obtain rfl : i = k + 1 := by omega
        rw [hC', getD_app_eq _ _ _ l3.symm]
        exact cv_cast _ _ _ _ _ hAG hB
    refine ⟨?_, ?_, ?_, hA, hB, hC⟩
    · simp [hA', l1]
    · simp [hB', l2]
    · simp [hC', l3]

lemma a_succ (k : ℕ) : (a (k+1) : ZMod 2) = coeff k (G * (G * G)) := by
  obtain ⟨l1, _, _, _, _, h3⟩ := inv k
  have : a (k+1) = rem3 (((step^[k]) ([1], [1], [1])).2.2.getD k 0)
      (((step^[k]) ([1], [1], [1])).2.2.getD k 0) := by
    unfold a
    rw [Function.iterate_succ_apply']
    generalize (step^[k]) ([1], [1], [1]) = u at *
    simp only [step]
    rw [getD_app_eq _ _ _ l1.symm, l1, Nat.add_sub_cancel]
  rw [this, rem3_parity]
  exact h3 k le_rfl

lemma G_eq : G = 1 + X * (G * (G * G)) := by
  ext n
  cases n with
  | zero =>
    have h0 : a 0 = 1 := by decide +kernel
    rw [map_add, coeff_zero_X_mul]
    simp [G, h0, -coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
      ← a_succ]
    simp [G]

noncomputable def F : (ZMod 2)⟦X⟧ := mk fun n => (Nat.choose (3 * n) n : ZMod 2)

lemma lucas (n k : ℕ) : (Nat.choose n k : ZMod 2)
    = (Nat.choose (n % 2) (k % 2) : ZMod 2) * (Nat.choose (n / 2) (k / 2) : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma c_even (m : ℕ) : (Nat.choose (3 * (2*m)) (2*m) : ZMod 2) = Nat.choose (3*m) m := by
  rw [lucas]
  have e1 : 3 * (2 * m) % 2 = 0 := by omega
  have e2 : 2 * m % 2 = 0 := by omega
  have e3 : 3 * (2 * m) / 2 = 3 * m := by omega
  have e4 : 2 * m / 2 = m := by omega
  rw [e1, e2, e3, e4]
  simp

lemma c_one (m : ℕ) : (Nat.choose (3 * (4*m+1)) (4*m+1) : ZMod 2) = Nat.choose (3*m) m := by
  rw [lucas]
  have e1 : 3 * (4 * m + 1) % 2 = 1 := by omega
  have e2 : (4 * m + 1) % 2 = 1 := by omega
  have e3 : 3 * (4 * m + 1) / 2 = 6 * m + 1 := by omega
  have e4 : (4 * m + 1) / 2 = 2 * m := by omega
  rw [e1, e2, e3, e4, lucas (6*m+1)]
  have f1 : (6 * m + 1) % 2 = 1 := by omega
  have f2 : (2 * m) % 2 = 0 := by omega
  have f3 : (6 * m + 1) / 2 = 3 * m := by omega
  have f4 : (2 * m) / 2 = m := by omega
  rw [f1, f2, f3, f4]
  simp

lemma c_three (m : ℕ) : (Nat.choose (3 * (4*m+3)) (4*m+3) : ZMod 2) = 0 := by
  rw [lucas]
  have e1 : 3 * (4 * m + 3) % 2 = 1 := by omega
  have e2 : (4 * m + 3) % 2 = 1 := by omega
  have e3 : 3 * (4 * m + 3) / 2 = 6 * m + 4 := by omega
  have e4 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
  rw [e1, e2, e3, e4, lucas (6*m+4)]
  have f1 : (6 * m + 4) % 2 = 0 := by omega
  have f2 : (2 * m + 1) % 2 = 1 := by omega
  rw [f1, f2]
  simp

lemma sq_eq (f : (ZMod 2)⟦X⟧) : f ^ 2 = expand 2 two_ne_zero f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 two_ne_zero (f := f)
  have e : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  rw [e, MvPowerSeries.map_id] at h
  exact h.symm

lemma F_eq : F = F ^ 2 + X * (F ^ 2) ^ 2 := by
  rw [sq_eq (F^2), sq_eq F]
  ext n
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h2 : coeff (2*m) (X * expand 2 two_ne_zero (expand 2 two_ne_zero F)) = 0 := by
      cases m with
      | zero => simp
      | succ j =>
        have : 2 * (j+1) = (2*j+1) + 1 := by omega
        rw [this, coeff_succ_X_mul, coeff_expand_of_not_dvd]
        omega
    rw [h2, add_zero, coeff_expand_mul]
    simp only [F, coeff_mk]
    exact c_even m
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2*m+1), zero_add, coeff_succ_X_mul,
      coeff_expand_mul]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [coeff_expand_mul]
      simp only [F, coeff_mk]
      have : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
      rw [this]
      exact c_one j
    · rw [coeff_expand_of_not_dvd _ _ _ (by omega : ¬ 2 ∣ 2*j+1)]
      simp only [F, coeff_mk]
      have : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by omega
      rw [this]
      exact c_three j

lemma F_eq' : F = 1 + X * (F * (F * F)) := by
  have hF : F ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [F, -coeff_zero_eq_constantCoeff] at this
  have h1 : F * 1 = F * (F + X * F ^ 3) := by
    rw [mul_one]
    conv_lhs => rw [F_eq]
    ring
  have h2 := mul_left_cancel₀ hF h1
  have c2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have h := congrArg (C (R := ZMod 2)) this
    rwa [map_ofNat, map_zero] at h
  linear_combination (-1 : (ZMod 2)⟦X⟧) * h2 + (-(X * F ^ 3)) * c2

lemma G_eq_F : G = F := by
  have h : (G - F) * (1 - X * (G^2 + G * F + F^2)) = 0 := by
    linear_combination G_eq - F_eq'
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have := congrArg (constantCoeff) h
    simp at this

lemma dvd_choose (n : ℕ) : (2 * n + 1) ∣ Nat.choose (3 * n) n := by
  have h := Nat.choose_mul_succ_eq (3 * n) n
  have e : 3 * n + 1 - n = 2 * n + 1 := by omega
  rw [e] at h
  have hc : Nat.Coprime (2 * n + 1) (3 * n + 1) := by
    have e2 : 3 * n + 1 = n + (2 * n + 1) := by omega
    rw [e2, Nat.coprime_add_self_right]
    have e3 : 2 * n + 1 = 1 + n * 2 := by omega
    rw [e3, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left n
  exact hc.dvd_of_dvd_mul_right ⟨_, h.trans (mul_comm _ _)⟩

end Sol378578

open Sol378578 in
theorem solution : type_of% @_root_.OeisA378578.a_mod_two := by
  intro n
  have h : (a n : ZMod 2) = ((Nat.choose (3 * n) n / (2 * n + 1) : ℕ) : ZMod 2) := by
    have h1 := congrArg (coeff n) G_eq_F
    simp only [G, F, coeff_mk] at h1
    rw [h1]
    conv_lhs => rw [← Nat.div_mul_cancel (dvd_choose n)]
    rw [Nat.cast_mul]
    have : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := by
      have t : (2 : ZMod 2) = 0 := by decide
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, t, zero_mul, zero_add, Nat.cast_one]
    rw [this, mul_one]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
