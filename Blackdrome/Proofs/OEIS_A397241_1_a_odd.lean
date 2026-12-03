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
import Blackdrome.Statements.OEIS_A397241_1

open PowerSeries OeisA397241

namespace BdrA

lemma miller (B : PowerSeries ℤ) (hB : coeff 0 B = 1) (e k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i B * coeff (k + 1 - i) (B ^ e))
      = ((k + 1 : ℕ) : ℤ) * coeff (k + 1) (B ^ e) := by
  have hd : (d⁄dX ℤ) (B ^ e) * B = (e : PowerSeries ℤ) * (d⁄dX ℤ) B * B ^ e := by
    have h := Derivation.leibniz_pow (d⁄dX ℤ) B e
    rw [h]
    cases e with
    | zero => simp
    | succ e =>
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, pow_succ]
      ring
  have hc := congrArg (coeff k) hd
  have e1 : coeff k ((d⁄dX ℤ) (B ^ e) * B)
      = ∑ i ∈ Finset.range (k + 1), coeff i B * (coeff (k - i + 1) (B ^ e) * ((k - i : ℕ) + 1 : ℤ)) := by
    rw [mul_comm, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i B * coeff j ((d⁄dX ℤ) (B ^ e)))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coeff_derivative]
  have e2 : coeff k ((e : PowerSeries ℤ) * (d⁄dX ℤ) B * B ^ e)
      = ∑ i ∈ Finset.range (k + 1), (e : ℤ) * (coeff (i + 1) B * ((i : ℤ) + 1)) * coeff (k - i) (B ^ e) := by
    rw [mul_assoc, ← map_natCast (C (R := ℤ)), coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i ((d⁄dX ℤ) B) * coeff j (B ^ e)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [coeff_derivative]
    ring
  rw [e1, e2] at hc
  have hs : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 (k + 1), f i = ∑ i ∈ Finset.range (k + 1), f (i + 1) := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (k + 1) 1]
    rfl
  have split : (∑ i ∈ Finset.Icc 1 (k + 1),
      (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * coeff i B * coeff (k + 1 - i) (B ^ e))
      = (∑ i ∈ Finset.Icc 1 (k + 1), ((e * i : ℕ) : ℤ) * coeff i B * coeff (k + 1 - i) (B ^ e))
        - ∑ i ∈ Finset.Icc 1 (k + 1), ((k + 1 - i : ℕ) : ℤ) * coeff i B * coeff (k + 1 - i) (B ^ e) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have p1 : (∑ i ∈ Finset.Icc 1 (k + 1), ((e * i : ℕ) : ℤ) * coeff i B * coeff (k + 1 - i) (B ^ e))
      = ∑ i ∈ Finset.range (k + 1), (e : ℤ) * (coeff (i + 1) B * ((i : ℤ) + 1)) * coeff (k - i) (B ^ e) := by
    rw [hs]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.add_sub_add_right]
    push_cast
    ring
  have p2 : (∑ i ∈ Finset.range (k + 1), coeff i B * (coeff (k - i + 1) (B ^ e) * ((k - i : ℕ) + 1 : ℤ)))
      = ((k + 1 : ℕ) : ℤ) * coeff (k + 1) (B ^ e)
        + ∑ i ∈ Finset.Icc 1 (k + 1), ((k + 1 - i : ℕ) : ℤ) * coeff i B * coeff (k + 1 - i) (B ^ e) := by
    rw [hs, Finset.sum_range_succ', Finset.sum_range_succ (fun i => ((k + 1 - (i+1) : ℕ) : ℤ) * coeff (i+1) B * coeff (k + 1 - (i+1)) (B ^ e))]
    have z : ((k + 1 - (k+1) : ℕ) : ℤ) = 0 := by simp
    rw [z, zero_mul, zero_mul, add_zero, add_comm]
    congr 1
    · rw [hB, Nat.sub_zero]
      push_cast
      ring
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < k := Finset.mem_range.mp hi
      have h1 : k - (i + 1) + 1 = k + 1 - (i + 1) := by omega
      have h2 : ((k - (i+1) : ℕ) : ℤ) + 1 = ((k + 1 - (i+1) : ℕ) : ℤ) := by exact_mod_cast h1
      rw [h1, h2]
      ring
  rw [split, p1, ← hc, p2]
  ring

lemma powCoeff_eq (B : List ℤ) (hB : B.getD 0 0 = 1) (e d : ℕ) :
    powCoeff B e d = coeff d ((PowerSeries.mk (fun i => B.getD i 0)) ^ e) := by
  set S : PowerSeries ℤ := PowerSeries.mk (fun i => B.getD i 0) with hS
  have h0 : coeff 0 S = 1 := by rw [hS, coeff_mk]; exact hB
  have key : ∀ d, (List.range d).foldl (fun (P : List ℤ) (k : ℕ) =>
      P ++ [(∑ i ∈ Finset.Icc 1 (k + 1),
        (((e * i : ℕ) : ℤ) - ((k + 1 - i : ℕ) : ℤ)) * B.getD i 0 * P.getD (k + 1 - i) 0)
        / ((k + 1 : ℕ) : ℤ)]) [1] = (List.range (d+1)).map (fun j => coeff j (S ^ e)) := by
    intro d
    induction d with
    | zero =>
      simp [coeff_zero_eq_constantCoeff, map_pow]
      rw [← coeff_zero_eq_constantCoeff_apply, h0, one_pow]
    | succ d ih =>
      rw [List.range_succ, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil]
      conv_rhs => rw [List.range_succ, List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have : (∑ i ∈ Finset.Icc 1 (d + 1),
          (((e * i : ℕ) : ℤ) - ((d + 1 - i : ℕ) : ℤ)) * B.getD i 0
            * ((List.range (d+1)).map (fun j => coeff j (S ^ e))).getD (d + 1 - i) 0)
          = ((d + 1 : ℕ) : ℤ) * coeff (d + 1) (S ^ e) := by
        rw [← miller S h0 e d]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_Icc] at hi
        have hlt : d + 1 - i < d + 1 := by omega
        have g : ((List.range (d+1)).map (fun j => coeff j (S ^ e))).getD (d + 1 - i) 0
            = coeff (d + 1 - i) (S ^ e) := by
          rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
          simp
        rw [g, hS, coeff_mk]
      rw [this]
      exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold powCoeff
  rw [key d, List.getD_eq_getElem _ _ (by simp)]
  simp

lemma coeff_trunc (m e : ℕ) (hm : 1 ≤ m) :
    coeff m ((mk 1 - X ^ m * mk 1 : PowerSeries (ZMod 2)) ^ e)
      = coeff m ((mk 1 : PowerSeries (ZMod 2)) ^ e) - (e : ZMod 2) := by
  set G : PowerSeries (ZMod 2) := mk 1 with hG
  have h : (X ^ (m+1) : PowerSeries (ZMod 2)) ∣
      (G - X ^ m * G) ^ e - (G ^ e - (e : PowerSeries (ZMod 2)) * (X ^ m * G ^ e)) := by
    have : (G - X ^ m * G) ^ e = G ^ e * (1 - X ^ m) ^ e := by
      rw [← mul_pow]; ring
    rw [this]
    have h2 : ∀ e : ℕ, (X ^ (m+1) : PowerSeries (ZMod 2)) ∣
        (1 - X ^ m) ^ e - (1 - (e : PowerSeries (ZMod 2)) * X ^ m) := by
      intro e
      induction e with
      | zero => simp
      | succ e ih =>
        have e3 : (1 - X ^ m : PowerSeries (ZMod 2)) ^ (e+1) - (1 - ((e+1 : ℕ) : PowerSeries (ZMod 2)) * X ^ m)
            = ((1 - X ^ m) ^ e - (1 - (e : PowerSeries (ZMod 2)) * X ^ m)) * (1 - X ^ m)
              + (e : PowerSeries (ZMod 2)) * (X ^ m * X ^ m) := by
          push_cast; ring
        rw [e3]
        refine dvd_add (ih.mul_right _) (Dvd.dvd.mul_left ?_ _)
        rw [← pow_add]
        exact pow_dvd_pow _ (by omega)
    have := (h2 e).mul_left (G ^ e)
    convert this using 1
    ring
  have := (X_pow_dvd_iff.mp h) m (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this, map_sub, ← map_natCast (C (R := ZMod 2)), coeff_C_mul]
  have : coeff m (X ^ m * G ^ e) = 1 := by
    have := coeff_X_pow_mul (G ^ e) m 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, map_pow]
    have : constantCoeff G = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hG, coeff_mk]; rfl
    rw [this, one_pow]
  rw [this, mul_one]

lemma step_odd (L : List ℤ) (hm : 2 ≤ L.length) (h0 : L.getD 0 0 = 1)
    (h : ∀ i < L.length, ((L.getD i 0 : ℤ) : ZMod 2) = 1) :
    ((((L.length : ℤ) - 1) * powCoeff (L ++ [0]) (L.length + 1) L.length
      - (L.length : ℤ) * powCoeff (L ++ [0]) L.length L.length : ℤ) : ZMod 2) = 1 := by
  set m := L.length with hmdef
  have hA0 : (L ++ [0]).getD 0 0 = 1 := by
    rw [List.getD_append _ _ _ _ (by omega)]; exact h0
  have hmap : PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.mk (fun i => (L ++ [0]).getD i 0))
      = (mk 1 - X ^ m * mk 1 : PowerSeries (ZMod 2)) := by
    ext i
    rw [coeff_map, coeff_mk, map_sub, coeff_X_pow_mul']
    by_cases hi : i < m
    · rw [if_neg (by omega), List.getD_append _ _ _ _ (by omega)]
      simpa using h i hi
    · rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega)]
      have : ([0] : List ℤ).getD (i - L.length) 0 = 0 := by
        cases (i - L.length) <;> simp
      rw [this]
      simp
  have hp : ∀ e, ((powCoeff (L ++ [0]) e m : ℤ) : ZMod 2)
      = coeff m ((mk 1 : PowerSeries (ZMod 2)) ^ e) - (e : ZMod 2) := by
    intro e
    rw [powCoeff_eq _ hA0, ← coeff_trunc m e (by omega), ← hmap, ← map_pow, coeff_map]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have c1 : coeff m ((mk 1 : PowerSeries (ZMod 2)) ^ (m+1)) = 0 := by
    rw [mk_one_pow_eq_mk_choose_add, coeff_mk]
    have : 2 ∣ Nat.choose (m + m) m := by
      have := Nat.two_dvd_centralBinom_of_one_le (n := m) (by omega)
      rwa [Nat.centralBinom_eq_two_mul_choose, two_mul] at this
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr this
  have c2 : (m : ZMod 2) * coeff m ((mk 1 : PowerSeries (ZMod 2)) ^ m) = 0 := by
    have e1 : (mk 1 : PowerSeries (ZMod 2)) ^ m = (mk 1) ^ ((k+1) + 1) := by rw [hk]
    rw [e1, mk_one_pow_eq_mk_choose_add, coeff_mk, ← Nat.cast_mul]
    refine (ZMod.natCast_eq_zero_iff _ 2).mpr ?_
    have hc : 2 ∣ Nat.choose (2*k+2) (k+1) := by
      have := Nat.two_dvd_centralBinom_of_one_le (n := k+1) (by omega)
      rwa [Nat.centralBinom_eq_two_mul_choose, show 2 * (k+1) = 2*k+2 by ring] at this
    have id := Nat.add_one_mul_choose_eq (2*k+2) (k+1)
    have s : Nat.choose (k+1+m) (k+1) = Nat.choose (2*k+2+1) (k+1+1) := by
      rw [show k+1+m = 2*k+2+1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [s, show m = k+1+1 by omega, mul_comm, ← id]
    exact hc.mul_left _
  push_cast
  rw [hp, hp, c1]
  have two : (2 : ZMod 2) = 0 := by decide
  push_cast
  linear_combination (-1 : ZMod 2) * c2 + ((m : ZMod 2)^2 - (m:ZMod 2)^2) * two
    + (0 : ZMod 2) * two

lemma inv (n : ℕ) : (step^[n] [1,1]).length = n + 2 ∧ (step^[n] [1,1]).getD 0 0 = 1 ∧
    ∀ i < n + 2, (((step^[n] [1,1]).getD i 0 : ℤ) : ZMod 2) = 1 := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    interval_cases i <;> simp
  | succ n ih =>
    obtain ⟨hl, h0, h⟩ := ih
    rw [Function.iterate_succ_apply']
    set L := step^[n] [1,1] with hL
    refine ⟨?_, ?_, ?_⟩
    · simp [step, hl]
    · unfold step
      rw [List.getD_append _ _ _ _ (by omega)]; exact h0
    · intro i hi
      unfold step
      by_cases hi' : i < L.length
      · rw [List.getD_append _ _ _ _ hi']
        exact h i (by omega)
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        have : i - L.length = 0 := by omega
        rw [this, List.getD_cons_zero]
        exact step_odd L (by omega) h0 (fun j hj => h j (by omega))

end BdrA

theorem solution : type_of% @_root_.OeisA397241.a_odd := by
  intro n
  have h := (BdrA.inv (n - 1)).2.2 n (by omega)
  change (((a n : ℤ)) : ZMod 2) = 1 at h
  have h2 : ((a n : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simpa using h
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  simpa using h2
