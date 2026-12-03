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
import Blackdrome.Statements.OEIS_A015134_2

open OeisA015134 Function Finset

namespace BdrSol

abbrev R := QuadraticAlgebra ℤ 1 1

def φ : R := ⟨0, 1⟩
def pp : R := ⟨-1, 2⟩

lemma pp_sq : pp * pp = 5 := by
  ext <;> rfl

def χ : R →+* ZMod 5 where
  toFun z := (z.re : ZMod 5) + 3 * (z.im : ZMod 5)
  map_one' := by
    change ((1 : ℤ) : ZMod 5) + 3 * ((0 : ℤ) : ZMod 5) = 1
    simp
  map_zero' := by simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp
    have h : (5 : ZMod 5) = 0 := by decide
    linear_combination (-(a.im : ZMod 5) * (b.im : ZMod 5)) * h

lemma χ_apply (z : R) : χ z = (z.re : ZMod 5) + 3 * (z.im : ZMod 5) := rfl

lemma χ_pp : χ pp = 0 := by
  simp [χ_apply, pp]; decide

lemma χ_five : χ 5 = 0 := by
  rw [← pp_sq, map_mul, χ_pp, zero_mul]

lemma χ_φ : χ φ = 3 := by simp [χ_apply, φ]

lemma dvd_iff (c : ℤ) (w : R) : (c : R) ∣ w ↔ c ∣ w.re ∧ c ∣ w.im := by
  constructor
  · rintro ⟨d, rfl⟩
    constructor
    · exact ⟨d.re, by simp⟩
    · exact ⟨d.im, by simp⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

lemma dvd5_iff (m : ℕ) (w : R) :
    (5:R)^m ∣ w ↔ (5:ℤ)^m ∣ w.re ∧ (5:ℤ)^m ∣ w.im := by
  have := dvd_iff (5^m) w
  simpa using this

lemma cancel5 (k : ℕ) (a b : R) (h : (5:R)^k * a = 5^k * b) : a = b := by
  have e : ((5:R)^k) = (((5:ℤ)^k : ℤ) : R) := by simp
  rw [e] at h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, mul_zero, zero_mul, add_zero] at h1 h2
  have p : ((5:ℤ)^k) ≠ 0 := by positivity
  ext
  · exact mul_left_cancel₀ p h1
  · exact mul_left_cancel₀ p h2

lemma unit_cancel (m : ℕ) (w z : R) (hw : χ w ≠ 0) (h : (5:R)^m ∣ w * z) : (5:R)^m ∣ z := by
  let c : R := ⟨w.re + w.im, -w.im⟩
  let N : ℤ := w.re^2 + w.re * w.im - w.im^2
  have hc : c * w = (N : R) := by
    ext <;> simp [c, N, pow_two] <;> ring
  have hN : ¬ (5:ℤ) ∣ N := by
    intro hd
    have : ((N:ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N 5).2 hd
    apply hw
    have h5 : (5 : ZMod 5) = 0 := by decide
    have : (χ w)^2 = 0 := by
      rw [χ_apply]
      simp only [N] at this
      push_cast at this
      linear_combination this + ((w.re : ZMod 5) * w.im + 2 * (w.im : ZMod 5)^2) * h5
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact (pow_eq_zero_iff (two_ne_zero)).1 ‹χ w ^ 2 = 0›
  have hp : Prime (5:ℤ) := by
    have : Nat.Prime 5 := by norm_num
    exact Nat.prime_iff_prime_int.1 this
  have hco : IsCoprime ((5:ℤ)^m) N := ((hp.coprime_iff_not_dvd).2 hN).pow_left
  obtain ⟨s, t, hst⟩ := hco
  have hst' : (s:R) * 5^m + (t:R) * (N:R) = 1 := by
    have := congrArg (fun q : ℤ => (q : R)) hst
    simpa using this
  have : z = (s:R) * z * 5^m + (t:R) * c * (w * z) := by
    linear_combination (-z) * hst' - (t:R) * z * hc
  rw [this]
  exact dvd_add (dvd_mul_left _ _) (h.mul_left _)

lemma pp_dvd (z : R) (h : χ z = 0) : ∃ c, z = pp * c := by
  have h1 : (5:ℤ) ∣ z.re + 3 * z.im := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1
    rw [χ_apply] at h
    push_cast
    exact h
  have h2 : (5:ℤ) ∣ 2 * z.re + z.im := by omega
  have h3 : (5:ℤ) ∣ 2 * z.im - z.re := by omega
  obtain ⟨d, hd⟩ := h2
  obtain ⟨e, he⟩ := h3
  refine ⟨⟨e, d⟩, ?_⟩
  ext <;> simp [pp] <;> omega

lemma lift (j : ℕ) : ∃ u : R, χ u ≠ 0 ∧ φ^(4 * 5^j) = 1 + 5^j * pp * u := by
  induction j with
  | zero =>
    refine ⟨⟨1, 1⟩, ?_, ?_⟩
    · simp [χ_apply]; decide
    · have h2 : φ^2 = ⟨1,1⟩ := by
        ext <;> simp [φ, pow_two]
      have h4 : φ^4 = ⟨2,3⟩ := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, h2, pow_two]
        ext <;> simp
      simp only [pow_zero, mul_one, one_mul, h4]
      ext <;> rfl
  | succ j ih =>
    obtain ⟨u, hu, he⟩ := ih
    set t : R := 5^j * pp * u with ht
    refine ⟨u * (1 + 2*t + 2*t^2 + t^3 + 5^(4*j+1) * u^4), ?_, ?_⟩
    · have h0 : χ t = 0 := by rw [ht]; simp [χ_pp]
      have : χ (1 + 2*t + 2*t^2 + t^3 + 5^(4*j+1) * u^4) = 1 := by
        simp [h0, χ_five, pow_succ]
      rw [map_mul, this, mul_one]
      exact hu
    · have : φ^(4 * 5^(j+1)) = (1 + t)^5 := by
        rw [← he, ← pow_mul, pow_succ, mul_assoc]
      rw [this]
      have h5 : t^5 = 5^(j+1) * pp * (5^(4*j+1) * u^5) := by
        have hp5 : pp^5 = 25 * pp := by
          rw [show pp^5 = (pp*pp)*(pp*pp)*pp by ring, pp_sq]; ring
        rw [ht, mul_pow, mul_pow, hp5]
        ring
      have : (1+t)^5 = 1 + 5 * t * (1 + 2*t + 2*t^2 + t^3) + t^5 := by ring
      rw [this, h5, ht]
      ring

def z (s : ℕ × ℕ) : R := ⟨s.1, s.2⟩

lemma iter (N : ℕ) (s : ℕ × ℕ) (h1 : s.1 < N) (h2 : s.2 < N) (k : ℕ) :
    ((((step N)^[k] s).1 : ℤ) = (φ^k * z s).re % N) ∧
    ((((step N)^[k] s).2 : ℤ) = (φ^k * z s).im % N) := by
  induction k with
  | zero =>
    simp only [iterate_zero, id_eq, pow_zero, one_mul, z]
    constructor
    · exact (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1)).symm
    · exact (Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2)).symm
  | succ k ih =>
    have hre : (φ^(k+1) * z s).re = (φ^k * z s).im := by
      rw [pow_succ', mul_assoc]; simp [φ]
    have him : (φ^(k+1) * z s).im = (φ^k * z s).re + (φ^k * z s).im := by
      rw [pow_succ', mul_assoc]; simp [φ]
    rw [iterate_succ_apply', hre, him]
    refine ⟨ih.2, ?_⟩
    simp only [step]
    push_cast
    rw [ih.1, ih.2, ← Int.add_emod]

lemma per_iff (m : ℕ) (s : ℕ × ℕ) (h1 : s.1 < 5^m) (h2 : s.2 < 5^m) (k : ℕ) :
    IsPeriodicPt (step (5^m)) k s ↔ (5:R)^m ∣ (φ^k - 1) * z s := by
  have hi := iter (5^m) s h1 h2 k
  have h0 := iter (5^m) s h1 h2 0
  simp only [iterate_zero, id_eq, pow_zero, one_mul] at h0
  rw [dvd5_iff, sub_mul, one_mul]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  have e : ((5:ℤ)^m) = ((5^m : ℕ) : ℤ) := by push_cast; rfl
  rw [e, ← Int.modEq_iff_dvd, ← Int.modEq_iff_dvd]
  unfold IsPeriodicPt IsFixedPt Int.ModEq
  rw [Prod.ext_iff, ← hi.1, ← hi.2, ← h0.1, ← h0.2]
  omega

lemma period_val (n : ℕ) (s : ℕ × ℕ) (h1 : s.1 < 5^(n+1)) (h2 : s.2 < 5^(n+1))
    (hprim : ¬ (5:R) ∣ z s) :
    minimalPeriod (step (5^(n+1))) s =
      if χ (z s) = 0 then 4 * 5^n else 4 * 5^(n+1) := by
  have key : ∀ j, (IsPeriodicPt (step (5^(n+1))) (4 * 5^j) s) →
      (¬ IsPeriodicPt (step (5^(n+1))) (2 * 5^j) s) ∧ True := by
    intro j _
    refine ⟨?_, trivial⟩
    rw [per_iff _ _ h1 h2]
    intro h
    apply hprim
    have hu : χ (φ^(2 * 5^j) - 1) ≠ 0 := by
      rw [map_sub, map_pow, χ_φ, map_one, pow_mul]
      have : (3 : ZMod 5)^2 = -1 := by decide
      rw [this, Odd.neg_one_pow (Odd.pow (by decide))]
      decide
    have := unit_cancel _ _ _ hu h
    exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) this
  have fin : ∀ j, IsPeriodicPt (step (5^(n+1))) (4 * 5^j) s →
      (∀ i, j = i+1 → ¬ IsPeriodicPt (step (5^(n+1))) (4 * 5^i) s) →
      minimalPeriod (step (5^(n+1))) s = 4 * 5^j := by
    intro j hP hQ
    have hd := hP.minimalPeriod_dvd
    set d := minimalPeriod (step (5^(n+1))) s with hdef
    have hdP : IsPeriodicPt (step (5^(n+1))) d s := isPeriodicPt_minimalPeriod _ _
    have h5 : Nat.Coprime 4 (5^j) := Nat.Coprime.pow_right _ (by decide)
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.1 hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hb
    have ha4 : a ∣ 4 := ha
    have : a = 4 := by
      by_contra hne
      have : a ∣ 2 := by
        have hle : a ≤ 4 := Nat.le_of_dvd (by norm_num) ha4
        interval_cases a <;> omega
      have hd2 : d ∣ 2 * 5^j := hab ▸ mul_dvd_mul this (pow_dvd_pow 5 hi)
      exact (key j hP).1 (hdP.trans_dvd hd2)
    subst this
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hab.symm
    · obtain ⟨i', rfl⟩ : ∃ i', j = i'+1 := ⟨j-1, by omega⟩
      have hd2 : d ∣ 4 * 5^i' := hab ▸ mul_dvd_mul_left 4 (pow_dvd_pow 5 (by omega))
      exact absurd (hdP.trans_dvd hd2) (hQ i' rfl)
  split_ifs with hc
  · apply fin
    · rw [per_iff _ _ h1 h2]
      obtain ⟨u, _, he⟩ := lift n
      obtain ⟨c, hcc⟩ := pp_dvd _ hc
      refine ⟨u * c, ?_⟩
      rw [he, hcc, pow_succ, ← pp_sq]
      ring
    · intro i hi h
      rw [per_iff _ _ h1 h2] at h
      obtain ⟨u, hu, he⟩ := lift i
      obtain ⟨c, hcc⟩ := h
      rw [he] at hcc
      have e1 : (5:R)^i * (pp * (u * z s)) = 5^i * (5^2 * c) := by
        have : (5:R)^(n+1) = 5^i * 5^2 := by rw [← pow_add]; congr 1; omega
        rw [this] at hcc
        linear_combination hcc
      have e2 := cancel5 _ _ _ e1
      have e3 : (5:R)^1 * (u * z s) = 5^1 * (5 * (pp * c)) := by
        rw [pow_one]
        linear_combination pp * e2 - (u * z s) * pp_sq
      have e4 := cancel5 _ _ _ e3
      have : (5:R)^1 ∣ u * z s := ⟨pp * c, by rw [pow_one]; exact e4⟩
      have := unit_cancel 1 u (z s) hu this
      rw [pow_one] at this
      exact hprim this
  · apply fin
    · rw [per_iff _ _ h1 h2]
      obtain ⟨u, _, he⟩ := lift (n+1)
      refine ⟨pp * u * z s, ?_⟩
      rw [he]; ring
    · intro i hi h
      have : i = n := by omega
      subst this
      rw [per_iff _ _ h1 h2] at h
      obtain ⟨u, hu, he⟩ := lift i
      obtain ⟨c, hcc⟩ := h
      rw [he] at hcc
      have e1 : (5:R)^i * (pp * (u * z s)) = 5^i * (5 * c) := by
        rw [pow_succ] at hcc
        linear_combination hcc
      have e2 := cancel5 _ _ _ e1
      have e3 : (5:R)^1 * (u * z s) = 5^1 * (pp * c) := by
        rw [pow_one]
        linear_combination pp * e2 - (u * z s) * pp_sq
      have e4 := cancel5 _ _ _ e3
      have e5 := congrArg χ e4
      rw [map_mul, map_mul, χ_pp, zero_mul] at e5
      haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rcases mul_eq_zero.1 e5 with h | h
      · exact hu h
      · exact hc h

lemma count_general {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α) (code : α → ℕ)
    (hf : ∀ s ∈ S, f s ∈ S) (hp : ∀ s ∈ S, s ∈ periodicPts f)
    (hc : Set.InjOn code S) [DecidablePred (fun s => ∀ k, code s ≤ code (f^[k] s))] :
    ((S.filter (fun s => ∀ k, code s ≤ code (f^[k] s))).card : ℚ)
      = ∑ s ∈ S, (1:ℚ) / (minimalPeriod f s) := by
  have hit : ∀ k, ∀ s ∈ S, f^[k] s ∈ S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      rw [iterate_succ_apply']
      exact hf _ (ih s hs)
  let O : α → Finset α := fun s => (range (minimalPeriod f s)).image (fun k => f^[k] s)
  have memO : ∀ s ∈ S, ∀ t, t ∈ O s ↔ ∃ k, f^[k] s = t := by
    intro s hs t
    simp only [O, mem_image, mem_range]
    constructor
    · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩
      refine ⟨k % minimalPeriod f s, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts (hp s hs)), ?_⟩
      rw [iterate_mod_minimalPeriod_eq]; exact h
  have back : ∀ s ∈ S, ∀ k, ∃ j, f^[j] (f^[k] s) = s := by
    intro s hs k
    have hpos := minimalPeriod_pos_of_mem_periodicPts (hp s hs)
    refine ⟨minimalPeriod f s * k - k, ?_⟩
    rw [← iterate_add_apply]
    have : minimalPeriod f s * k - k + k = minimalPeriod f s * k :=
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hpos)
    rw [this]
    exact (isPeriodicPt_minimalPeriod f s).mul_const k
  have ex : ∀ s ∈ S, ∃ t ∈ O s, ∀ t' ∈ O s, code t ≤ code t' := by
    intro s hs
    apply Finset.exists_min_image
    exact ⟨s, (memO s hs s).2 ⟨0, rfl⟩⟩
  choose! r hr hmin using ex
  set M := S.filter (fun s => ∀ k, code s ≤ code (f^[k] s)) with hM
  have maps : ∀ s ∈ S, r s ∈ M := by
    intro s hs
    obtain ⟨k, hk⟩ := (memO s hs _).1 (hr s hs)
    rw [hM, mem_filter]
    have hrS : r s ∈ S := hk ▸ hit k s hs
    refine ⟨hrS, fun j => ?_⟩
    apply hmin s hs
    rw [memO s hs]
    exact ⟨j + k, by rw [iterate_add_apply, hk]⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [hM, mem_filter] at ht
  obtain ⟨htS, htmin⟩ := ht
  have fib : S.filter (fun s => r s = t) = O t := by
    ext s
    rw [mem_filter, memO t htS]
    constructor
    · rintro ⟨hs, h⟩
      obtain ⟨k, hk⟩ := (memO s hs _).1 (hr s hs)
      rw [h] at hk
      rw [← hk]
      exact back s hs k
    · rintro ⟨k, hk⟩
      have hs : s ∈ S := hk ▸ hit k t htS
      refine ⟨hs, ?_⟩
      have hts : t ∈ O s := by
        rw [memO s hs, ← hk]; exact back t htS k
      have h1 := hmin s hs t hts
      obtain ⟨j, hj⟩ := (memO s hs _).1 (hr s hs)
      have h2 : code t ≤ code (r s) := by
        have := htmin (j + k)
        rwa [iterate_add_apply, hk, hj] at this
      have hrS : r s ∈ S := hj ▸ hit j s hs
      exact hc hrS htS (le_antisymm h1 h2)
  rw [fib]
  have per : ∀ s ∈ O t, minimalPeriod f s = minimalPeriod f t := by
    intro s hs
    obtain ⟨k, hk⟩ := (memO t htS _).1 hs
    rw [← hk]
    exact minimalPeriod_apply_iterate (hp t htS) k
  rw [Finset.sum_congr rfl (fun s hs => by rw [per s hs])]
  have card : (O t).card = minimalPeriod f t := by
    rw [Finset.card_image_of_injOn, card_range]
    intro a ha b hb h
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (by simpa using ha) (by simpa using hb)).1 h
  have hpos := minimalPeriod_pos_of_mem_periodicPts (hp t htS)
  rw [Finset.sum_const, card, nsmul_eq_mul]
  have : (minimalPeriod f t : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  field_simp
  simp

def S (N : ℕ) : Finset (ℕ × ℕ) := range N ×ˢ range N

noncomputable def T (m : ℕ) : ℚ := ∑ s ∈ S (5^m), (1:ℚ) / (minimalPeriod (step (5^m)) s)

lemma step_mem (N : ℕ) : ∀ s ∈ S N, step N s ∈ S N := by
  intro s hs
  simp only [S, mem_product, mem_range, step] at hs ⊢
  exact ⟨hs.2, Nat.mod_lt _ (by omega)⟩

lemma periodic (m : ℕ) : ∀ s ∈ S (5^m), s ∈ periodicPts (step (5^m)) := by
  intro s hs
  simp only [S, mem_product, mem_range] at hs
  refine mk_mem_periodicPts (n := 4 * 5^m) (by positivity) ?_
  rw [per_iff _ _ hs.1 hs.2]
  obtain ⟨u, _, he⟩ := lift m
  refine ⟨pp * u * z s, ?_⟩
  rw [he]; ring

lemma a_eq (m : ℕ) : (a (5^m) : ℚ) = T m := by
  classical
  set N := 5^m with hN
  have hcode : Set.InjOn (fun s : ℕ × ℕ => s.1 * N + s.2) (S N) := by
    intro p hp q hq h
    simp only [S, coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at hp hq
    simp only at h
    have h1 := congrArg (· % N) h
    have h2 := congrArg (· / N) h
    have hNpos : 0 < N := by omega
    rw [Nat.add_comm, Nat.add_comm (q.1 * N)] at h1 h2
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at h1
    rw [Nat.add_mul_div_right _ _ hNpos, Nat.add_mul_div_right _ _ hNpos,
      Nat.div_eq_of_lt hp.2, Nat.div_eq_of_lt hq.2, zero_add, zero_add] at h2
    exact Prod.ext h2 h1
  rw [T, ← hN, ← count_general (S N) (step N) (fun s => s.1 * N + s.2) (step_mem N)
    (periodic m) hcode]
  congr 1
  have bound : ∀ s ∈ S N, minimalPeriod (step N) s ≤ N * N := by
    intro s hs
    have hit : ∀ k, (step N)^[k] s ∈ S N := by
      intro k
      induction k with
      | zero => simpa using hs
      | succ k ih =>
        rw [iterate_succ_apply']
        exact step_mem N _ ih
    have := Finset.card_le_card_of_injOn (s := range (minimalPeriod (step N) s)) (t := S N)
      (fun k => (step N)^[k] s) (fun k _ => hit k) (by
        intro a ha b hb h
        exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (by simpa using ha)
          (by simpa using hb)).1 h)
    simpa [S] using this
  have eqv : ∀ s ∈ S N, ((∀ k < N * N, s.1 * N + s.2 ≤
      ((step N)^[k] s).1 * N + ((step N)^[k] s).2) ↔
      (∀ k, s.1 * N + s.2 ≤ ((step N)^[k] s).1 * N + ((step N)^[k] s).2)) := by
    intro s hs
    constructor
    · intro h k
      have hpos := minimalPeriod_pos_of_mem_periodicPts (periodic m s hs)
      have := h (k % minimalPeriod (step N) s)
        (lt_of_lt_of_le (Nat.mod_lt _ hpos) (bound s hs))
      rwa [iterate_mod_minimalPeriod_eq] at this
    · intro h k _; exact h k
  rw [← Finset.filter_congr eqv]
  have list : ∀ (A B : ℕ) (P : ℕ → ℕ → Prop) [∀ x y, Decidable (P x y)],
      ((List.range A).flatMap fun x => (List.range B).filter fun y => P x y).length
      = ((range A ×ˢ range B).filter (fun s => P s.1 s.2)).card := by
    intro A B P _
    rw [Finset.card_filter, Finset.sum_product, List.length_flatMap]
    rw [Finset.sum_eq_multiset_sum]
    simp only [Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [← Finset.card_filter]
    rfl
  unfold a S
  exact list N N (fun x y => ∀ k < N * N, x * N + y ≤
    ((step N)^[k] (x, y)).1 * N + ((step N)^[k] (x, y)).2)

lemma sum_mod (M : ℕ) (h : ℕ → ℚ) :
    ∑ x ∈ range (5 * M), h (x % 5) = M * ∑ r ∈ range 5, h r := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have : ∑ x ∈ range 5, h ((5 * M + x) % 5) = ∑ r ∈ range 5, h r := by
      refine sum_congr rfl (fun x hx => ?_)
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [this]; push_cast; ring

lemma z_dvd (s : ℕ × ℕ) : (5:R) ∣ z s ↔ s.1 % 5 = 0 ∧ s.2 % 5 = 0 := by
  have := dvd5_iff 1 (z s)
  simp only [pow_one, z] at this
  unfold z
  rw [this]
  omega

lemma χ_z (s : ℕ × ℕ) : χ (z s) = 0 ↔ (s.1 % 5 + 3 * (s.2 % 5)) % 5 = 0 := by
  have : χ (z s) = ((s.1 % 5 + 3 * (s.2 % 5) : ℕ) : ZMod 5) := by
    simp [χ_apply, z]
  rw [this, ZMod.natCast_eq_zero_iff]
  omega

lemma T_succ (n : ℕ) : T (n+1) = T n + 2 * 5^n := by
  unfold T
  rw [← sum_filter_add_sum_filter_not (S (5^(n+1))) (fun s => s.1 % 5 = 0 ∧ s.2 % 5 = 0)]
  congr 1
  · symm
    refine sum_bij (fun s _ => (5 * s.1, 5 * s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [S, mem_product, mem_range] at hs
      simp only [S, mem_filter, mem_product, mem_range, pow_succ]
      omega
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro t ht
      simp only [S, mem_filter, mem_product, mem_range, pow_succ] at ht
      refine ⟨(t.1/5, t.2/5), ?_, ?_⟩
      · simp only [S, mem_product, mem_range]; omega
      · exact Prod.ext (by simp; omega) (by simp; omega)
    · intro s hs
      simp only [S, mem_product, mem_range] at hs
      have : minimalPeriod (step (5^n)) s
          = minimalPeriod (step (5^(n+1))) (5 * s.1, 5 * s.2) := by
        rw [minimalPeriod_eq_minimalPeriod_iff]
        intro k
        rw [per_iff _ _ hs.1 hs.2, per_iff _ _ (by simp only [pow_succ]; omega)
          (by simp only [pow_succ]; omega)]
        have e : z (5 * s.1, 5 * s.2) = 5 * z s := by
          ext <;> simp [z, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
        rw [e]
        constructor
        · rintro ⟨c, hc⟩
          exact ⟨c, by rw [pow_succ]; linear_combination 5 * hc⟩
        · rintro ⟨c, hc⟩
          refine ⟨c, cancel5 1 _ _ ?_⟩
          rw [pow_succ] at hc
          rw [pow_one]
          linear_combination hc
      rw [this]
  · let g : ℕ → ℕ → ℚ := fun i j =>
      if i = 0 ∧ j = 0 then 0 else
        if (i + 3 * j) % 5 = 0 then 1 / (4 * 5^n) else 1 / (4 * 5^(n+1))
    have : ∑ s ∈ (S (5^(n+1))).filter (fun s => ¬ (s.1 % 5 = 0 ∧ s.2 % 5 = 0)),
        (1:ℚ) / (minimalPeriod (step (5^(n+1))) s)
        = ∑ s ∈ S (5^(n+1)), g (s.1 % 5) (s.2 % 5) := by
      rw [sum_filter]
      refine sum_congr rfl (fun s hs => ?_)
      simp only [S, mem_product, mem_range] at hs
      by_cases h : s.1 % 5 = 0 ∧ s.2 % 5 = 0
      · simp [g, h]
      · rw [if_pos h]
        have hprim : ¬ (5:R) ∣ z s := fun hd => h ((z_dvd s).1 hd)
        rw [period_val n s hs.1 hs.2 hprim]
        simp only [g, if_neg h, χ_z]
        split_ifs <;> push_cast <;> rfl
    rw [this]
    unfold S
    rw [sum_product]
    have e : 5^(n+1) = 5 * 5^n := by rw [pow_succ, mul_comm]
    rw [e]
    simp only
    rw [sum_congr rfl (fun x _ => sum_mod (5^n) (fun j => g (x % 5) j))]
    rw [sum_mod (5^n) (fun i => ((5^n : ℕ) : ℚ) * ∑ r ∈ range 5, g i r)]
    simp [sum_range_succ, g]
    rw [pow_succ]
    field_simp
    ring

lemma T_val (n : ℕ) : T n = (5^n + 1) / 2 := by
  induction n with
  | zero =>
    have : a 1 = 1 := a_1
    rw [← a_eq, pow_zero, this]; norm_num
  | succ n ih =>
    rw [T_succ, ih, pow_succ]; ring

end BdrSol

theorem solution : type_of% @_root_.OeisA015134.a015134_five_pow := by
  intro n
  have h : (a (5^n) : ℚ) = (5^n + 1) / 2 := by
    rw [BdrSol.a_eq, BdrSol.T_val]
  have h2 : 2 * a (5^n) = 5^n + 1 := by
    have : (2:ℚ) * a (5^n) = 5^n + 1 := by rw [h]; ring
    exact_mod_cast this
  omega
