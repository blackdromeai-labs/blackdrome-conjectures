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
import Blackdrome.Statements.OEIS_A378258_2

open PowerSeries OeisA378258

namespace BdrSol

noncomputable def beta (m : ℕ) : ℤ := (Bser m).getD m 0

lemma Bser_succ (n : ℕ) (hn : 1 ≤ n) : Bser (n+1) = stepB (Bser n) := by
  unfold Bser
  have : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [this, Function.iterate_succ_apply']

lemma stepB_eq (b : List ℤ) : ∃ v, stepB b = b ++ [v] := ⟨_, rfl⟩

lemma Bser_length (n : ℕ) (hn : 1 ≤ n) : (Bser n).length = n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨v, hv⟩ := stepB_eq (Bser n)
    rw [Bser_succ n hn, hv]; simp [ih]

lemma Bser_getD (n m : ℕ) (h : m ≤ n) : (Bser n).getD m 0 = beta m := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n+1) with h' | h'
    · rw [← ih (by omega)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : m = 0 := by omega
        rfl
      · obtain ⟨v, hv⟩ := stepB_eq (Bser n)
        rw [Bser_succ n hn, hv, List.getD_append]
        rw [Bser_length n hn]; omega
    · obtain rfl : m = n+1 := by omega
      rfl

lemma beta0 : beta 0 = 0 := rfl
lemma beta1 : beta 1 = 1 := rfl

lemma getD_range_map (f : ℕ → ℤ) (N n : ℕ) (h : n ≤ N) :
    ((List.range (N+1)).map f).getD n 0 = f n := by
  have : n < N + 1 := by omega
  simp [List.getD_eq_getElem?_getD, this]

lemma powK_getD (bt : List ℤ) (N : ℕ) (G : PowerSeries ℤ)
    (h : ∀ i ≤ N, bt.getD i 0 = coeff i G) (k : ℕ) :
    ∀ n ≤ N, (powK bt N k).getD n 0 = coeff n (G^k) := by
  induction k with
  | zero =>
    intro n hn
    rw [powK, getD_range_map _ _ _ hn, pow_zero, coeff_one]
  | succ k ih =>
    intro n hn
    rw [powK, getD_range_map _ _ _ hn, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (G^k) * coeff j G)]
    unfold cv
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [ih i (by omega), h (n-i) (by omega)]

noncomputable def F : PowerSeries ℤ := mk beta

noncomputable def G (n : ℕ) : PowerSeries ℤ := mk (fun i => if i < n then beta i else 0)

noncomputable def tot (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 (n - 1), coeff k (G n) * coeff n ((G n)^k)

lemma beta_rec (n : ℕ) (hn : 2 ≤ n) :
    beta n = (-4 * ((Nat.centralBinom (n - 1) / n : ℕ) : ℤ) - tot n) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hl := Bser_length m hm
  unfold beta
  rw [Bser_succ m hm]
  unfold stepB
  simp only []
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp only [hl, Nat.sub_self, List.getD_cons_zero]
  congr 2
  unfold tot
  have hbt : ∀ i ≤ m+1, (Bser m ++ [0]).getD i 0 = coeff i (G (m+1)) := by
    intro i hi
    rw [G, coeff_mk]
    split
    · rw [List.getD_append _ _ _ _ (by omega), Bser_getD m i (by omega)]
    · obtain rfl : i = m+1 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  rw [hbt k (by omega), powK_getD _ _ _ hbt k (m+1) le_rfl]

lemma coeff_pow_congr (P Q : PowerSeries ℤ) (n : ℕ) (hP : constantCoeff P = 0)
    (hQ : constantCoeff Q = 0) (h : ∀ i < n, coeff i P = coeff i Q) (k : ℕ) (hk : 2 ≤ k) :
    coeff n (P^k) = coeff n (Q^k) := by
  have low : ∀ j, ∀ i < n, coeff i (P^j) = coeff i (Q^j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro i hi
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.1 (by omega), h p.2 (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.2 = 0
  · rw [h1, coeff_zero_eq_constantCoeff, hP, hQ, mul_zero, mul_zero]
  by_cases h2 : p.1 = 0
  · rw [h2, coeff_zero_eq_constantCoeff, map_pow, map_pow, hP, hQ,
      zero_pow (by omega), zero_mul, zero_mul]
  rw [low j p.1 (by omega), h p.2 (by omega)]

lemma F0 : constantCoeff F = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [F, beta0]

lemma G0 (n : ℕ) : constantCoeff (G n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]; simp [G, beta0]

lemma two_dvd_pow (P : PowerSeries ℤ) (n : ℕ)
    (h : ∀ i < n, ((coeff i P : ℤ) : ZMod 2) = ((coeff i (X : PowerSeries ℤ) : ℤ) : ZMod 2))
    (h0 : constantCoeff P = 0) (k : ℕ) (hk : 2 ≤ k) (hkn : k < n) :
    (2:ℤ) ∣ coeff n (P^k) := by
  set Q : PowerSeries ℤ := mk (fun i => if i < n then coeff i P else 0) with hQ
  have hQ0 : constantCoeff Q = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hQ, coeff_mk]; split <;> simp [h0]
  rw [coeff_pow_congr P Q n h0 hQ0 (fun i hi => by simp [hQ, hi]) k hk]
  have e : PowerSeries.map (Int.castRingHom (ZMod 2)) Q = X := by
    ext i
    rw [coeff_map, hQ, coeff_mk]
    split
    · rename_i hi
      simp only [eq_intCast]
      rw [h i hi, coeff_X, coeff_X]; split <;> simp
    · rw [map_zero, coeff_X, if_neg (by omega)]
  have : ((coeff n (Q^k) : ℤ) : ZMod 2) = 0 := by
    have := congrArg (coeff n) (congrArg (· ^ k) e)
    simp only [← map_pow, coeff_map, eq_intCast] at this
    rw [this, coeff_X_pow, if_neg (by omega)]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this

lemma beta_even_and (n : ℕ) (hn : 2 ≤ n) :
    (2:ℤ) ∣ beta n ∧ 2 * beta n = -4 * ((Nat.centralBinom (n - 1) / n : ℕ) : ℤ) - tot n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have htot : (4:ℤ) ∣ tot n := by
      refine Finset.dvd_sum (fun k hk => ?_)
      rw [Finset.mem_Icc] at hk
      rcases Nat.lt_or_ge k 2 with h1 | h2
      · obtain rfl : k = 1 := by omega
        have : coeff n ((G n)^1) = 0 := by simp [G]
        rw [this, mul_zero]; exact dvd_zero _
      · have hkn : k < n := by omega
        have a1 : (2:ℤ) ∣ coeff k (G n) := by
          rw [G, coeff_mk, if_pos hkn]; exact (ih k hkn h2).1
        have a2 : (2:ℤ) ∣ coeff n ((G n)^k) := by
          refine two_dvd_pow _ n (fun i hi => ?_) (G0 n) k h2 hkn
          rw [G, coeff_mk, if_pos hi, coeff_X]
          rcases Nat.lt_or_ge i 2 with hi2 | hi2
          · interval_cases i <;> simp [beta0, beta1]
          · rw [if_neg (by omega)]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (ih i hi hi2).1
        exact mul_dvd_mul a1 a2
    have hr := beta_rec n hn
    obtain ⟨t, ht⟩ := htot
    constructor <;> omega

lemma a_eq (n : ℕ) : a n = ∑ k ∈ Finset.Icc 1 n,
    ((Nat.centralBinom (k - 1) / k : ℕ) : ℤ) * 5 ^ (k - 1) * coeff n (F^k) := by
  unfold a
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [powK_getD (Bser n) n F (fun i hi => by rw [Bser_getD n i hi]; simp [F]) k n le_rfl]

noncomputable def C (R : Type) [CommRing R] : PowerSeries R :=
  mk (fun n => ((Nat.centralBinom (n - 1) / n : ℕ) : R))

lemma C_eq (R : Type) [CommRing R] :
    C R = X * PowerSeries.map (Nat.castRingHom R) catalanSeries := by
  ext n
  cases n with
  | zero => simp [C]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_map, catalanSeries_coeff, C, coeff_mk,
      catalan_eq_centralBinom_div]
    simp

lemma C0 (R : Type) [CommRing R] : constantCoeff (C R) = 0 := by
  rw [C_eq]; simp

lemma C_quad (R : Type) [CommRing R] : C R = X + (C R)^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [C_eq]
  linear_combination -(X : PowerSeries R) * h

lemma even_case (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1) : (2:ℤ) ∣ a n := by
  rw [a_eq]
  refine Finset.dvd_sum (fun k hk => ?_)
  rw [Finset.mem_Icc] at hk
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · obtain rfl : k = 1 := by omega
    have : coeff n (F^1) = beta n := by simp [F]
    rw [this]
    exact Dvd.dvd.mul_left (beta_even_and n (by omega)).1 _
  rcases eq_or_lt_of_le hk.2 with h3 | h3
  · subst h3
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right
    have h := congrArg (coeff k) (C_quad (ZMod 2))
    rw [map_add, coeff_X, if_neg (by omega), zero_add] at h
    have sq : (C (ZMod 2))^2 = PowerSeries.expand 2 two_ne_zero (C (ZMod 2)) := by
      have := MvPowerSeries.map_frobenius_expand (σ := Unit) 2 two_ne_zero (f := C (ZMod 2))
      have fr : frobenius (ZMod 2) 2 = RingHom.id _ :=
        RingHom.ext fun x => by
          rw [frobenius_def, RingHom.id_apply]; revert x; decide
      rw [fr, MvPowerSeries.map_id] at this
      exact this.symm
    rw [sq, PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)] at h
    rw [C, coeff_mk] at h
    have := (ZMod.natCast_eq_zero_iff _ 2).1 h
    exact_mod_cast this
  · apply Dvd.dvd.mul_left
    refine two_dvd_pow _ n (fun i hi => ?_) F0 k h2 h3
    rw [F, coeff_mk, coeff_X]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · interval_cases i <;> simp [beta0, beta1]
    · rw [if_neg (by omega)]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (beta_even_and i hi2).1

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
abbrev S := PowerSeries (ZMod 3)

noncomputable def f : S := PowerSeries.map (Int.castRingHom (ZMod 3)) F

lemma f0 : constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff, f, coeff_map]; simp [F, beta0]

lemma f1 : coeff 1 f = 1 := by
  rw [f, coeff_map]; simp [F, beta1]

lemma hs {u : S} (h : constantCoeff u = 0) : HasSubst u := HasSubst.of_constantCoeff_zero' h

lemma coeff_subst_sum (u v : S) (hu : constantCoeff u = 0) (n : ℕ) :
    coeff n (subst u v) = ∑ d ∈ Finset.range (n+1), coeff d v * coeff n (u^d) := by
  rw [coeff_subst' (hs hu)]
  have key : Function.support (fun d => coeff d v • coeff n (u^d)) ⊆ ↑(Finset.range (n+1)) := by
    intro d hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hd
    have : coeff n (u^d) = 0 := by
      have hx : (X : S) ∣ u := X_dvd_iff.2 hu
      exact (X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd hx d)) n (by omega)
    simp [this]
  rw [finsum_eq_sum_of_support_subset _ key]
  simp [smul_eq_mul]

lemma c0_subst (u v : S) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    constantCoeff (subst u v) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst_sum u v hu]
  simp [hv]

lemma three : (3 : S) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  have := congrArg (PowerSeries.C (R := ZMod 3)) h
  rwa [map_ofNat, map_zero] at this

noncomputable def g : S := -X - C (ZMod 3)

lemma g0 : constantCoeff g = 0 := by simp [g, C0]

lemma f_f : subst f f = g := by
  ext n
  rw [coeff_subst_sum f f f0]
  have key : ∀ d, coeff d f * coeff n (f^d)
      = ((coeff d F * coeff n (F^d) : ℤ) : ZMod 3) := by
    intro d
    simp [f, ← map_pow, coeff_map]
  simp_rw [key]
  rw [← Int.cast_sum]
  have hg : coeff n g = ((if n = 0 then 0 else if n = 1 then 1 else
      -4 * ((Nat.centralBinom (n - 1) / n : ℕ) : ℤ) : ℤ) : ZMod 3) := by
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [g, C]
      · simp [g, C]; decide
    · rw [if_neg (by omega), if_neg (by omega), g, map_sub, map_neg, coeff_X, if_neg (by omega),
        C, coeff_mk]
      have h4 : (-4 : ZMod 3) = -1 := by decide
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_ofNat, h4]; ring
  rw [hg]
  congr 1
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [F, beta0]
    · simp [Finset.sum_range_succ, F, beta0, beta1]
  rw [if_neg (by omega), if_neg (by omega)]
  have h2 := (beta_even_and n h).2
  have split : Finset.range (n+1) = insert 0 (insert n (Finset.Icc 1 (n-1))) := by
    ext x; simp; omega
  rw [split, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
  have e0 : coeff 0 F = 0 := by simp [F, beta0]
  have en : coeff n (F^n) = 1 := by
    obtain ⟨H, hH⟩ : (X : PowerSeries ℤ) ∣ F := X_dvd_iff.2 F0
    have : constantCoeff H = 1 := by
      have := congrArg (coeff 1) hH
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at this
      rw [← this]; simp [F, beta1]
    rw [hH, mul_pow]
    have := coeff_X_pow_mul (H^n) n 0
    rw [zero_add] at this
    rw [this, coeff_zero_eq_constantCoeff, map_pow, ‹constantCoeff H = 1›, one_pow]
  have et : ∑ k ∈ Finset.Icc 1 (n-1), coeff k F * coeff n (F^k)
      = tot n + beta n := by
    unfold tot
    have h1 : (1:ℕ) ∈ Finset.Icc 1 (n-1) := by simp; omega
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1]
    have a1 : coeff 1 F * coeff n (F^1) = beta n := by simp [F, beta1]
    have a2 : coeff 1 (G n) * coeff n ((G n)^1) = 0 := by simp [G]
    rw [a1, a2, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_erase, Finset.mem_Icc] at hk
    have c1 : coeff k F = coeff k (G n) := by
      rw [F, G, coeff_mk, coeff_mk, if_pos (by omega)]
    rw [c1, coeff_pow_congr F (G n) n F0 (G0 n)
      (fun i hi => by simp [F, G, hi]) k (by omega)]
  have fn : coeff n F = beta n := by simp [F]
  rw [e0, en, et, fn]
  linear_combination h2

lemma sqrt_unique (p q : S) (hp : constantCoeff p = 0) (hq : constantCoeff q = 0)
    (p1 : coeff 1 p = 1) (q1 : coeff 1 q = 1) (h : subst p p = subst q q) : p = q := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [hp, hq]
      · rw [p1, q1]
    have key : ∀ r : S, constantCoeff r = 0 → coeff 1 r = 1 → coeff n (subst r r)
        = 2 * coeff n r + ∑ d ∈ Finset.Ico 2 n, coeff d r * coeff n (r^d) := by
      intro r r0 r1
      rw [coeff_subst_sum r r r0, Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0+1 < n)]
      have en : coeff n (r^n) = 1 := by
        obtain ⟨H, hH⟩ : (X : S) ∣ r := X_dvd_iff.2 r0
        have h1 : constantCoeff H = 1 := by
          have := congrArg (coeff 1) hH
          rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at this
          rw [← this, r1]
        rw [hH, mul_pow]
        have := coeff_X_pow_mul (H^n) n 0
        rw [zero_add] at this
        rw [this, coeff_zero_eq_constantCoeff, map_pow, h1, one_pow]
      simp only [zero_add, r1, pow_one, one_mul, en, mul_one,
        coeff_zero_eq_constantCoeff, r0, zero_mul]
      norm_num
      ring
    have e := congrArg (coeff n) h
    rw [key p hp p1, key q hq q1] at e
    have es : ∑ d ∈ Finset.Ico 2 n, coeff d p * coeff n (p^d)
        = ∑ d ∈ Finset.Ico 2 n, coeff d q * coeff n (q^d) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.mem_Ico] at hd
      rw [ih d hd.2]
      congr 1
      have low : ∀ j, ∀ i < n, coeff i (p^j) = coeff i (q^j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          intro i hi
          rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          rw [ihj x.1 (by omega), ih x.2 (by omega)]
      obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d-1, by omega⟩
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : x.2 = 0
      · rw [h1, coeff_zero_eq_constantCoeff, hp, hq, mul_zero, mul_zero]
      by_cases h2 : x.1 = 0
      · rw [h2, coeff_zero_eq_constantCoeff, map_pow, map_pow, hp, hq,
          zero_pow (by omega), zero_mul, zero_mul]
      rw [low j x.1 (by omega), ih x.2 (by omega)]
    rw [es] at e
    have e' := add_right_cancel e
    have two : (2 : ZMod 3) ≠ 0 := by decide
    exact mul_left_cancel₀ two e'

lemma quad_unique (u v : S) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h : u - u^2 = v - v^2) : u = v := by
  have : (u - v) * (1 - u - v) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact sub_eq_zero.1 h1
  · have := congrArg constantCoeff h1
    simp [hu, hv] at this

lemma C_subst (u : S) (hu : constantCoeff u = 0) :
    subst u (C (ZMod 3)) = u + (subst u (C (ZMod 3)))^2 := by
  have h := congrArg (substAlgHom (hs hu)) (C_quad (ZMod 3))
  rw [map_add, map_pow, substAlgHom_X, coe_substAlgHom] at h
  exact h

noncomputable def sg : S := -X
lemma sg0 : constantCoeff sg = 0 := by simp [sg]

noncomputable def conj (u : S) : S := -(subst sg u)

lemma conj0 (u : S) (hu : constantCoeff u = 0) : constantCoeff (conj u) = 0 := by
  rw [conj, map_neg, c0_subst _ _ sg0 hu, neg_zero]

lemma sub_neg' (u v : S) (hu : constantCoeff u = 0) : subst u (-v) = -(subst u v) := by
  rw [← coe_substAlgHom (hs hu), map_neg]

lemma sub_sg (u : S) (hu : constantCoeff u = 0) : subst u sg = -u := by
  rw [sg, sub_neg' _ _ hu, subst_X (hs hu)]

lemma sub_assoc' (u v w : S) (hv : constantCoeff v = 0) (hw : constantCoeff w = 0) :
    subst w (subst v u) = subst (subst w v) u :=
  subst_comp_subst_apply (hs hv) (hs hw) u

lemma conj_comp (u v : S) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    subst (conj u) (conj v) = conj (subst u v) := by
  have hc := conj0 u hu
  unfold conj at *
  rw [sub_neg' _ _ hc, sub_assoc' v sg _ sg0 hc, sub_sg _ hc, neg_neg,
    sub_assoc' v u sg hu sg0]

lemma conj_X : conj X = X := by
  rw [conj, subst_X (hs sg0), sg, neg_neg]

lemma g_g1 : subst (conj g) g = X := by
  have h1 := conj0 g g0
  set D := subst sg (C (ZMod 3)) with hD
  have D0 : constantCoeff D = 0 := c0_subst _ _ sg0 (C0 _)
  have Dq : D = -X + D^2 := C_subst sg sg0
  have g1 : conj g = -D - D^2 := by
    have : subst sg g = -sg - D := by
      rw [g, ← coe_substAlgHom (hs sg0), map_sub, map_neg, substAlgHom_X, coe_substAlgHom]
    rw [conj, this, sg]
    linear_combination D * three - Dq
  have E : subst (conj g) (C (ZMod 3)) = -D := by
    refine quad_unique _ _ (c0_subst _ _ h1 (C0 _)) (by simp [D0]) ?_
    have := C_subst (conj g) h1
    linear_combination this + g1
  have : subst (conj g) g = -(conj g) - subst (conj g) (C (ZMod 3)) := by
    conv_lhs => arg 2; rw [g]
    rw [← coe_substAlgHom (hs h1), map_sub, map_neg, substAlgHom_X]
  rw [this, E, g1]
  linear_combination D * three - Dq

lemma odd_case (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) : (3:ℤ) ∣ a n := by
  have mf : constantCoeff (-f) = 0 := by simp [f0]
  set T := subst (-f) (C (ZMod 3)) with hT
  have T0 : constantCoeff T = 0 := c0_subst _ _ mf (C0 _)
  set A : S := -T with hA
  have A0 : constantCoeff A = 0 := by simp [hA, T0]
  have Tq : T = -f + T^2 := C_subst (-f) mf
  have fA : f = A + A^2 := by rw [hA]; linear_combination Tq

  have g0' := g0
  have Af : subst f A = C (ZMod 3) := by
    have mg : constantCoeff (-g) = 0 := by simp [g0]
    have e1 : subst f A = -(subst (-g) (C (ZMod 3))) := by
      rw [hA, sub_neg' _ _ f0, hT, sub_assoc' _ _ _ mf f0, sub_neg' _ _ f0, f_f]
    have e2 : subst (-g) (C (ZMod 3)) = -(C (ZMod 3)) := by
      refine quad_unique _ _ (c0_subst _ _ mg (C0 _)) (by simp [C0]) ?_
      have h1 := C_subst (-g) mg
      have h2 := C_quad (ZMod 3)
      have h3 : -g = X + C (ZMod 3) := by rw [g]; ring
      linear_combination h1 + h3 - h2 + (C (ZMod 3)) * three - (C (ZMod 3)) * (0:S)
    rw [e1, e2, neg_neg]
  set m : S := A - A^2 with hm
  have m0 : constantCoeff m = 0 := by simp [hm, A0]
  have mf1 : subst f m = X := by
    rw [hm, ← coe_substAlgHom (hs f0), map_sub, map_pow, coe_substAlgHom, Af]
    linear_combination C_quad (ZMod 3)
  have G1 := g_g1
  have g10 := conj0 g g0
  have g1_g : subst g (conj g) = X := by
    have := congrArg conj G1
    rw [← conj_comp _ _ g10 g0, conj_X] at this
    have cc : conj (conj g) = g := by
      unfold conj
      rw [sub_neg' _ _ sg0, neg_neg, sub_assoc' _ _ _ sg0 sg0, sub_sg _ sg0, sg, neg_neg,
        X_subst]
    rwa [cc] at this
  set e : S := subst (conj g) f with he'
  have e0 : constantCoeff e = 0 := c0_subst _ _ g10 f0
  have fe : subst e f = X := by
    rw [he', ← sub_assoc' _ _ _ f0 g10, f_f, G1]
  have me : m = e := by
    have := sub_assoc' m f e f0 e0
    rw [mf1, fe, subst_X (hs e0), X_subst] at this
    exact this.symm
  have ee0 : constantCoeff (subst e e) = 0 := c0_subst _ _ e0 e0
  have g_ee : subst (subst e e) g = X := by
    rw [← f_f, sub_assoc' f f _ f0 ee0]
    have s1 : subst (subst e e) f = e := by
      rw [← sub_assoc' _ _ _ e0 e0, fe, subst_X (hs e0)]
    rw [s1, fe]
  have ee : subst e e = conj g := by
    have h := sub_assoc' (conj g) g (subst e e) g0 ee0
    rw [g1_g, g_ee, subst_X (hs ee0), X_subst] at h
    exact h
  have ce : conj e = f := by
    refine sqrt_unique _ _ (conj0 e e0) f0 ?_ f1 ?_
    · have e1' : coeff 1 e = -1 → False := by
        intro h
        have := congrArg (coeff 1) fe
        rw [coeff_subst_sum e f e0] at this
        simp [Finset.sum_range_succ, f0, f1, h] at this
        exact absurd this (by decide)
      have e1 : coeff 1 e = 1 := by
        have := congrArg (coeff 1) fe
        rw [coeff_subst_sum e f e0] at this
        simpa [Finset.sum_range_succ, f0, f1] using this
      rw [conj, map_neg, coeff_subst_sum sg e sg0]
      simp [Finset.sum_range_succ, e0, e1, sg]
    · rw [conj_comp e e e0 e0, ee, f_f]
      have := congrArg conj G1
      rw [← conj_comp _ _ g10 g0, conj_X] at this
      have cc : conj (conj g) = g := by
        unfold conj
        rw [sub_neg' _ _ sg0, neg_neg, sub_assoc' _ _ _ sg0 sg0, sub_sg _ sg0, sg, neg_neg,
          X_subst]
      rw [cc]

  set A' := subst sg A with hA'
  have A'0 : constantCoeff A' = 0 := c0_subst _ _ sg0 A0
  have odd : A' = -A := by
    have h1 : subst sg f = A' + A'^2 := by
      rw [fA, ← coe_substAlgHom (hs sg0), map_add, map_pow, coe_substAlgHom]
    have h2 : subst sg f = -m := by
      rw [← ce, me]
      unfold conj
      rw [sub_neg' _ _ sg0, sub_assoc' _ _ _ sg0 sg0, sub_sg _ sg0, sg, neg_neg,
        X_subst]
    have h3 : A' + A'^2 = (-A) + (-A)^2 := by rw [← h1, h2, hm]; ring
    have : (A' - (-A)) * (1 + A' + (-A)) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · have := congrArg constantCoeff h
      simp [A'0, A0] at this
  have cA : coeff n A = 0 := by
    have h := congrArg (coeff n) odd
    have : sg = (-1 : ZMod 3) • (X : S) := by simp [sg]
    rw [hA', this, ← rescale_eq_subst, coeff_rescale, map_neg,
      (Nat.even_iff.2 he).neg_one_pow, one_mul] at h
    have key : ∀ x : ZMod 3, x = -x → x = 0 := by decide
    exact key _ h
  have : ((a n : ℤ) : ZMod 3) = coeff n A := by
    rw [hA, hT, map_neg, coeff_subst_sum _ _ mf, a_eq, Int.cast_sum]
    have split : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext x; simp; omega
    rw [split, Finset.sum_insert (by simp)]
    have z : coeff 0 (C (ZMod 3)) = 0 := by simp [C]
    rw [z, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have h5 : (5 : ZMod 3) = -1 := by decide
    have pk : coeff n ((-f)^(j+1)) = (-1)^(j+1) * ((coeff n (F^(j+1)) : ℤ) : ZMod 3) := by
      have : (-f)^(j+1) = PowerSeries.C ((-1 : ZMod 3)^(j+1)) * f^(j+1) := by
        rw [neg_pow, map_pow, map_neg, map_one]
      rw [this, coeff_C_mul, f, ← map_pow, coeff_map, eq_intCast]
    rw [pk, C, coeff_mk]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, h5,
      Nat.add_sub_cancel]
    ring
  rw [cA] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this

end BdrSol

theorem solution : type_of% @_root_.OeisA378258.a_mod_six := by
  intro n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have := BdrSol.odd_case n hn h
    omega
  · have := BdrSol.even_case n hn h
    omega
