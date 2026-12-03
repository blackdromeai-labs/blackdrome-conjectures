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

public import Blackdrome.Statements.OEIS_A380708_1
import Blackdrome.Statements.OEIS_A380708_1

open OeisA380708 PowerSeries Finset

namespace BdrSol

abbrev St := List ℤ × List ℤ × List ℤ × List ℤ × List ℤ

def s (n : ℕ) : St := (step^[n]) ([1], [1], [1], [1], [1])

lemma s_succ (n : ℕ) : s (n+1) = step (s n) := by
  simp only [s, Function.iterate_succ_apply']

lemma getD_app_lt (l : List ℤ) (x : ℤ) (i : ℕ) (h : i < l.length) :
    (l ++ [x]).getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_eq (l : List ℤ) (x : ℤ) (i : ℕ) (h : i = l.length) :
    (l ++ [x]).getD i 0 = x := by
  subst h
  simp [List.getD_eq_getElem?_getD]

lemma cv_app (P : List ℤ) (x : ℤ) (m : ℕ) (h : m < P.length) :
    cv (P ++ [x]) (P ++ [x]) m = cv P P m := by
  unfold cv
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [getD_app_lt _ _ _ (by omega), getD_app_lt _ _ _ (by omega)]

structure Inv (N : ℕ) (t : St) : Prop where
  lA : t.1.length = N + 1
  lI : t.2.1.length = N + 1
  lP : t.2.2.1.length = N + 1
  lQ : t.2.2.2.1.length = N + 1
  A0 : t.1.getD 0 0 = 1
  I0 : t.2.1.getD 0 0 = 1
  hP : ∀ i ≤ N, t.2.2.1.getD i 0 = |t.2.1.getD i 0|
  hQ : ∀ m ≤ N, t.2.2.2.1.getD m 0 = cv t.2.2.1 t.2.2.1 m
  hinv : ∀ m ≤ N, 1 ≤ m → ∑ i ∈ range (m+1), t.1.getD i 0 * t.2.1.getD (m-i) 0 = 0
  hA : ∀ m < N, t.1.getD (m+1) 0 = t.2.2.2.1.getD m 0

lemma inv_all (N : ℕ) : Inv N (s N) := by
  induction N with
  | zero =>
    constructor <;> simp [s, cv]
  | succ N ih =>
    rw [s_succ]
    obtain ⟨lA, lI, lP, lQ, A0, I0, hP, hQ, hinv, hA⟩ := ih
    generalize s N = t at *
    obtain ⟨A, I, P, Q, R⟩ := t
    simp only at lA lI lP lQ A0 I0 hP hQ hinv hA
    simp only [step, lA, Nat.add_sub_cancel]
    set x := Q.getD N 0 with hx
    set y : ℤ := -∑ i ∈ range (N+1), (A ++ [x]).getD (i + 1) 0 * I.getD (N - i) 0 with hy
    set P' := P ++ [|y|] with hP'
    set z := cv P' P' (N+1) with hz
    constructor
    · simp [lA]
    · simp [lI]
    · simp [hP', lP]
    · simp [lQ]
    · simp only; rw [getD_app_lt _ _ _ (by omega)]; exact A0
    · simp only; rw [getD_app_lt _ _ _ (by omega)]; exact I0
    · intro i hi
      simp only
      rcases Nat.lt_or_ge i (N+1) with h | h
      · rw [hP', getD_app_lt _ _ _ (by omega), getD_app_lt _ _ _ (by omega)]
        exact hP i (by omega)
      · rw [hP', getD_app_eq _ _ _ (by omega), getD_app_eq _ _ _ (by omega)]
    · intro m hm
      simp only
      rcases Nat.lt_or_ge m (N+1) with h | h
      · rw [getD_app_lt _ _ _ (by omega), hP', cv_app _ _ _ (by omega)]
        exact hQ m (by omega)
      · have : m = N+1 := by omega
        subst this
        rw [getD_app_eq _ _ _ (by omega)]
    · intro m hm h1
      simp only
      rcases Nat.lt_or_ge m (N+1) with h | h
      · refine Eq.trans ?_ (hinv m (by omega) h1)
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [getD_app_lt _ _ _ (by omega), getD_app_lt _ _ _ (by omega)]
      · have : m = N+1 := by omega
        subst this
        rw [sum_range_succ']
        have e0 : (A ++ [x]).getD 0 0 = 1 := by
          rw [getD_app_lt _ _ _ (by omega)]; exact A0
        have e1 : (I ++ [y]).getD (N+1-0) 0 = y := getD_app_eq _ _ _ (by omega)
        rw [e0, e1, one_mul]
        have : ∑ k ∈ range (N + 1), (A ++ [x]).getD (k + 1) 0 * (I ++ [y]).getD (N + 1 - (k + 1)) 0
            = ∑ i ∈ range (N+1), (A ++ [x]).getD (i + 1) 0 * I.getD (N - i) 0 := by
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [Nat.add_sub_add_right, getD_app_lt I _ _ (by omega)]
        rw [this, hy]; ring
    · intro m hm
      simp only
      rcases Nat.lt_or_ge m N with h | h
      · rw [getD_app_lt _ _ _ (by omega), getD_app_lt _ _ _ (by omega)]
        exact hA m h
      · have : m = N := by omega
        subst this
        rw [getD_app_eq _ _ _ (by omega), getD_app_lt _ _ _ (by omega)]

lemma pref (N : ℕ) : ∀ m ≤ N, (s N).1.getD m 0 = a m ∧ (s N).2.1.getD m 0 = (s m).2.1.getD m 0 := by
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    exact ⟨rfl, rfl⟩
  | succ N ih =>
    intro m hm
    rcases Nat.lt_or_ge m (N+1) with h | h
    · have hI := inv_all N
      have e1 : (s (N+1)).1.getD m 0 = (s N).1.getD m 0 := by
        rw [s_succ]
        exact getD_app_lt _ _ _ (by rw [hI.lA]; omega)
      have e2 : (s (N+1)).2.1.getD m 0 = (s N).2.1.getD m 0 := by
        rw [s_succ]
        exact getD_app_lt _ _ _ (by rw [hI.lI]; omega)
      rw [e1, e2]
      exact ih m (by omega)
    · have : m = N+1 := by omega
      subst this
      exact ⟨rfl, rfl⟩

def b (n : ℕ) : ℤ := (s n).2.1.getD n 0

def As : PowerSeries (ZMod 2) := mk fun n => (a n : ZMod 2)
def Is : PowerSeries (ZMod 2) := mk fun n => (b n : ZMod 2)

lemma IA : As * Is = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 : a 0 = 1 := rfl
    have h2 : b 0 = 1 := rfl
    simp [As, Is, h1, h2]
  · have H := (inv_all n).hinv n le_rfl h
    have : ∑ i ∈ range (n+1), a i * b (n-i) = 0 := by
      rw [← H]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [(pref n i (by omega)).1, (pref n (n-i) (by omega)).2]
      rfl
    have := congrArg (fun z : ℤ => (z : ZMod 2)) this
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at this
    simp only [As, Is, coeff_mk, coeff_one, if_neg (Nat.pos_iff_ne_zero.mp h)]
    exact this

lemma abs2 (z : ℤ) : ((|z| : ℤ) : ZMod 2) = (z : ZMod 2) := by
  rcases abs_choice z with h | h
  · rw [h]
  · rw [h, Int.cast_neg, ZMod.neg_eq_self_mod_two]

lemma A_rec : As = 1 + X * Is^2 := by
  ext n
  cases n with
  | zero =>
    have h1 : a 0 = 1 := rfl
    simp [As, h1]
  | succ m =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hI := inv_all (m+1)
    have e : a (m+1) = cv (s (m+1)).2.2.1 (s (m+1)).2.2.1 m := by
      rw [← (pref (m+1) (m+1) le_rfl).1, hI.hA m (by omega), hI.hQ m (by omega)]
    simp only [As, Is, coeff_mk]
    rw [e, cv, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [Int.cast_mul, hI.hP i (by omega), hI.hP (m-i) (by omega), abs2, abs2,
      (pref (m+1) i (by omega)).2, (pref (m+1) (m-i) (by omega)).2]
    rfl

def Fb (f : ℕ) : Prop := f &&& (f >>> 1) = 0

instance : DecidablePred Fb := fun f => by unfold Fb; infer_instance

lemma Fb_iff (f : ℕ) : Fb f ↔ ∀ i, ¬ (f.testBit i = true ∧ f.testBit (i+1) = true) := by
  unfold Fb
  constructor
  · intro h i ⟨h1, h2⟩
    have := congrArg (fun z => Nat.testBit z i) h
    simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i, h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := h i
    simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm 1 i]
    simpa using this

lemma Fb_even (k : ℕ) : Fb (2*k) ↔ Fb k := by
  rw [Fb_iff, Fb_iff]
  constructor
  · intro h i
    have := h (i+1)
    simpa [Nat.testBit_succ] using this
  · intro h i
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_succ] using h i

lemma Fb_odd (k : ℕ) : Fb (2*k+1) ↔ k % 2 = 0 ∧ Fb k := by
  rw [Fb_iff, Fb_iff]
  have hd : (2*k+1)/2 = k := by omega
  constructor
  · intro h
    constructor
    · have := h 0
      simp [Nat.testBit_succ, hd] at this
      omega
    · intro i
      have := h (i+1)
      simpa [Nat.testBit_succ, hd] using this
  · rintro ⟨hk, h⟩ i
    cases i with
    | zero =>
      simp [Nat.testBit_succ, hd]
      omega
    | succ i => simpa [Nat.testBit_succ, hd] using h i

def F : PowerSeries (ZMod 2) := mk fun f => if Fb f then 1 else 0

lemma sq_eq (G : PowerSeries (ZMod 2)) : G^2 = expand 2 two_ne_zero G := by
  have h := MvPowerSeries.map_frobenius_expand (p := 2) two_ne_zero (f := (G : MvPowerSeries Unit (ZMod 2)))
  have : frobenius (ZMod 2) 2 = RingHom.id _ := ZMod.frobenius_zmod 2
  rw [this, MvPowerSeries.map_id] at h
  exact h.symm

lemma F_rec : F = F^2 + X * (F^2)^2 := by
  rw [sq_eq (F^2), sq_eq F]
  ext n
  rw [map_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h2 : coeff (2*k) (X * expand 2 two_ne_zero (expand 2 two_ne_zero F)) = 0 := by
      cases k with
      | zero => simp
      | succ j =>
        rw [show 2*(j+1) = (2*j+1)+1 by ring, coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]
    rw [h2, add_zero, coeff_expand_mul]
    simp only [F, coeff_mk, Fb_even]
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega), zero_add, coeff_succ_X_mul]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [coeff_expand_mul, coeff_expand_mul]
      have : Fb (2*(2*j)+1) ↔ Fb j := by
        rw [Fb_odd, Fb_even]; simp
      simp only [F, coeff_mk, this]
    · rw [coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]
      have : ¬ Fb (2*(2*j+1)+1) := by
        rw [Fb_odd]; rintro ⟨h, _⟩; omega
      simp only [F, coeff_mk, if_neg this]

lemma F_cube : F = 1 + X * F^3 := by
  have hne : F ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    have h0 : Fb 0 := by decide
    simp [F, h0] at this
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have : ((2 : ℕ) : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_natCast (C (R := ZMod 2)), ZMod.natCast_self, map_zero]
    simpa using this
  have h : F * (1 - F - X * F^3) = 0 := by
    linear_combination F_rec
  have h' := (mul_eq_zero.mp h).resolve_left hne
  linear_combination (-1 : PowerSeries (ZMod 2)) * h' - X * F^3 * h2 + (0 : PowerSeries (ZMod 2)) * h2

lemma A_eq : As = 1 + X * F^2 := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have : ((2 : ℕ) : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_natCast (C (R := ZMod 2)), ZMod.natCast_self, map_zero]
    simpa using this
  have hA : As^3 = As^2 + X := by
    have h1 := A_rec
    have h3 := IA
    linear_combination As^2 * h1 + X * (As * Is + 1) * h3
  set G : PowerSeries (ZMod 2) := 1 + X * F^2 with hG
  have hGc : G^3 = G^2 + X := by
    have e : F + X * F^3 = 1 := by
      linear_combination (-1 : PowerSeries (ZMod 2)) * F_cube + (F - 1) * h2
    have : G^2 * (X * F^2) = X := by
      have : G^2 * (X * F^2) = X * (F + X * F^3)^2 := by rw [hG]; ring
      rw [this, e]; ring
    have e2 : X * F^2 = G - 1 := by rw [hG]; ring
    rw [e2] at this
    linear_combination this
  have hprod : (As - G) * (As^2 + As * G + G^2 - As - G) = 0 := by
    linear_combination hA - hGc
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg (constantCoeff (R := ZMod 2)) h
    have cA : constantCoeff (R := ZMod 2) As = 1 := by
      have h1 : a 0 = 1 := rfl
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [As, h1]
    have cG : constantCoeff (R := ZMod 2) G = 1 := by simp [hG]
    simp only [map_sub, map_add, map_mul, map_pow, cA, cG, map_zero] at this
    revert this; decide

end BdrSol

public theorem solution : type_of% @_root_.OeisA380708.a_odd_iff := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (PowerSeries.coeff (m+1)) BdrSol.A_eq
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m),
    zero_add, BdrSol.sq_eq] at h
  simp only [BdrSol.As, PowerSeries.coeff_mk] at h
  have key : a (m+1) % 2 = 1 ↔ ((a (m+1) : ℤ) : ZMod 2) = 1 := by
    have e := ZMod.intCast_eq_intCast_iff' (a (m+1)) 1 2
    rw [Int.cast_one] at e
    rw [e]
    norm_num
  rw [key, h, PowerSeries.coeff_expand]
  constructor
  · intro h1
    by_cases hd : 2 ∣ m
    · obtain ⟨f, rfl⟩ := hd
      rw [if_pos (dvd_mul_right 2 f), Nat.mul_div_cancel_left f two_pos] at h1
      simp only [BdrSol.F, PowerSeries.coeff_mk] at h1
      by_cases hf : BdrSol.Fb f
      · exact ⟨f, hf, rfl⟩
      · rw [if_neg hf] at h1; exact absurd h1 (by decide)
    · rw [if_neg hd] at h1; exact absurd h1 (by decide)
  · rintro ⟨f, hf, e⟩
    have : m = 2 * f := by omega
    subst this
    rw [if_pos (dvd_mul_right 2 f), Nat.mul_div_cancel_left f two_pos]
    simp only [BdrSol.F, PowerSeries.coeff_mk]
    exact if_pos hf
