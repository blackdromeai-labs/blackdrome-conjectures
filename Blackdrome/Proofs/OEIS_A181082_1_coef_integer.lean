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
import Blackdrome.Statements.OEIS_A181082_1

open PowerSeries Finset

namespace A181082Sol

noncomputable section

lemma euler {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : 1 ≤ r) (x : ℤ) :
    (p : ℤ) ^ r ∣ x ^ (p ^ r) - x ^ (p ^ (r - 1)) := by
  haveI := Fact.mk hp
  have h : (p : ℤ) ∣ x ^ p - x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  have h2 := dvd_sub_pow_of_dvd_sub h (r - 1)
  have e1 : r - 1 + 1 = r := by omega
  rw [e1, ← pow_mul] at h2
  have e2 : p * p ^ (r - 1) = p ^ r := by
    rw [← pow_succ', e1]
  rwa [e2] at h2

lemma euler' {p : ℕ} (hp : p.Prime) (r s : ℕ) (hr : 1 ≤ r) (x : ℤ) :
    (p : ℤ) ^ r ∣ x ^ (p ^ r * s) - x ^ (p ^ (r - 1) * s) := by
  have := euler hp r hr (x ^ s)
  rwa [← pow_mul, ← pow_mul, mul_comm s, mul_comm s] at this

def w (n k : ℕ) : ℕ := if k = 0 then 1 else n.choose k + (n - 1).choose (k - 1)

def T (m n : ℕ) : ℤ := (w n (m - n) : ℤ) * ((n.choose (m - n) : ℕ) : ℤ) ^ (m - 1)

def b (m : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 m, T m n

lemma T_mul (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    (n : ℤ) * T m n = (m : ℤ) * ((n.choose (m - n) : ℕ) : ℤ) ^ m := by
  have key : n * w n (m - n) = m * n.choose (m - n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Nat.add_sub_cancel_left]
    unfold w
    split_ifs with h
    · subst h; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have := Nat.add_one_mul_choose_eq i j
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [mul_add, this]
      ring
  have hm : m = (m - 1) + 1 := by omega
  have key' : (n : ℤ) * (w n (m - n) : ℤ) = (m : ℤ) * (n.choose (m - n) : ℤ) := by
    exact_mod_cast key
  unfold T
  rw [← mul_assoc, key', mul_assoc, ← pow_succ', ← hm]

lemma cancel_p {p : ℕ} (hp : p.Prime) (e r : ℕ) (c : ℕ) (hc : ¬ p ∣ c) (x : ℤ)
    (h : (p : ℤ) ^ (e + r) ∣ ((p ^ e * c : ℕ) : ℤ) * x) : (p : ℤ) ^ r ∣ x := by
  have hp0 : (p : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  push_cast at h
  rw [pow_add, mul_assoc] at h
  have h' := (mul_dvd_mul_iff_left hp0).1 h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  refine hpr.pow_dvd_of_dvd_mul_left r ?_ h'
  exact_mod_cast hc

lemma decomp {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ e c, ¬ p ∣ c ∧ n = p ^ e * c := by
  obtain ⟨e, c, hc, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, c, hc, h⟩

lemma choose_dvd {p : ℕ} (hp : p.Prime) (A K t v c : ℕ) (hc : ¬ p ∣ c) (hK : K = p ^ t * c)
    (hA : p ^ v ∣ A) (htv : t < v) : p ^ (v - t) ∣ A.choose K := by
  have hK0 : K ≠ 0 := by
    rintro rfl
    rcases mul_eq_zero.1 hK.symm with h | h
    · exact absurd h (pow_ne_zero _ hp.ne_zero)
    · exact hc (h ▸ dvd_zero p)
  rcases Nat.eq_zero_or_pos A with hA0 | hA0
  · subst hA0
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hK0)]
    exact dvd_zero _
  have h1 : p ^ v ∣ K * A.choose K := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hK0
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' hA0
    have := Nat.add_one_mul_choose_eq i j
    rw [hj, hi, Nat.succ_eq_add_one, mul_comm, ← this]
    exact dvd_mul_of_dvd_left (hi ▸ hA) _
  rw [hK, mul_assoc] at h1
  have e : v = t + (v - t) := by omega
  rw [e, pow_add] at h1
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero t hp.ne_zero)).1 h1
  have : t + (v - t) - t = v - t := by omega
  rw [← hK] at h2
  exact (Nat.prime_iff.1 hp).pow_dvd_of_dvd_mul_left _ hc h2

lemma big_case {p : ℕ} (hp : p.Prime) (N A t v r : ℕ) (hA1 : 1 ≤ A) (hAN : A < N)
    (c0 : ℕ) (hc0 : ¬ p ∣ c0) (hN : N = p ^ t * c0)
    (u c : ℕ) (hc : ¬ p ∣ c) (hA : A = p ^ u * c) (htu : t < u)
    (hv : u + r ≤ t + (u - t) * N) : (p : ℤ) ^ r ∣ T N A := by
  have hpA : p ^ u ∣ A := ⟨c, hA⟩
  have hpt : p ^ t ∣ A := dvd_trans (pow_dvd_pow p htu.le) hpA

  have hK : ∃ d, ¬ p ∣ d ∧ N - A = p ^ t * d := by
    obtain ⟨q, hq⟩ := hpA
    have e : p ^ u = p ^ t * p ^ (u - t) := by rw [← pow_add]; congr 1; omega
    have hsub : N - A = p ^ t * (c0 - p ^ (u - t) * q) := by
      rw [Nat.mul_sub, ← mul_assoc, ← e, ← hq, ← hN]
    refine ⟨_, ?_, hsub⟩
    intro hd
    have hle : p ^ (u - t) * q ≤ c0 := by
      have : p ^ t * (p ^ (u - t) * q) ≤ p ^ t * c0 := by
        rw [← mul_assoc, ← e, ← hq, ← hN]; omega
      exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos _)
    have h2 : p ∣ p ^ (u - t) * q := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have := Nat.dvd_add hd h2
    rw [Nat.sub_add_cancel hle] at this
    exact hc0 this
  obtain ⟨d, hd, hKd⟩ := hK
  have hC := choose_dvd hp A (N - A) t u d hd hKd hpA htu
  have hC' : (p : ℤ) ^ (u - t) ∣ ((A.choose (N - A) : ℕ) : ℤ) := by exact_mod_cast hC
  have h1 : (p : ℤ) ^ (u + r) ∣ (A : ℤ) * T N A := by
    rw [T_mul N A hA1 hAN.le]
    have h2 : (p : ℤ) ^ (t + (u - t) * N) ∣ (N : ℤ) * ((A.choose (N - A) : ℕ) : ℤ) ^ N := by
      rw [pow_add, pow_mul]
      refine mul_dvd_mul ?_ (pow_dvd_pow_of_dvd hC' _)
      exact_mod_cast (⟨c0, hN⟩ : p ^ t ∣ N)
    exact dvd_trans (pow_dvd_pow _ hv) h2
  rw [hA] at h1
  rw [← hA] at h1
  refine cancel_p hp u r c hc _ ?_
  rw [← hA]; exact h1

lemma le_pow_pred {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : 1 ≤ r) : r ≤ p ^ (r - 1) := by
  have := Nat.lt_pow_self (n := r - 1) hp.one_lt
  omega

lemma term_congr {p : ℕ} (hp : p.Prime) (M a r s : ℕ) (hr : 1 ≤ r) (hs : ¬ p ∣ s)
    (hM : M = p ^ (r - 1) * s) (ha1 : 1 ≤ a) (haM : a ≤ M) :
    (p : ℤ) ^ r ∣ T (p * M) (p * a) - T M a := by
  haveI := Fact.mk hp
  obtain ⟨e, c, hc, ha⟩ := decomp hp a (by omega)
  have hpM : p * M = p ^ r * s := by
    rw [hM, ← mul_assoc, ← pow_succ']; congr 2; omega
  by_cases hcase : e + 1 ≤ r
  · have hsub : p * M - p * a = p * (M - a) := by rw [Nat.mul_sub]
    have hD : (p : ℤ) ^ r ∣ (((p * a).choose (p * (M - a)) : ℕ) : ℤ) ^ (p * M)
        - ((a.choose (M - a) : ℕ) : ℤ) ^ M := by
      have hluc : (p : ℤ) ∣ (((p * a).choose (p * (M - a)) : ℕ) : ℤ)
          - ((a.choose (M - a) : ℕ) : ℤ) := by
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
          (n := p * a) (k := p * (M - a)) (p := p)
        rw [Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos,
          Nat.mul_div_cancel_left _ hp.pos, Nat.choose_self, one_mul] at h
        exact Nat.modEq_iff_dvd.1 h.symm
      have h1 := dvd_sub_pow_of_dvd_sub hluc (r - 1)
      have er : r - 1 + 1 = r := by omega
      rw [er] at h1
      have h2 : (p : ℤ) ^ r ∣ (((p * a).choose (p * (M - a)) : ℕ) : ℤ) ^ (p * M)
          - ((a.choose (M - a) : ℕ) : ℤ) ^ (p * M) := by
        have ex : p * M = p ^ (r - 1) * (p * s) := by
          rw [hM]; ring
        rw [ex, pow_mul, pow_mul (((a.choose (M - a) : ℕ) : ℤ))]
        exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ _)
      have h3 := euler' hp r s hr ((a.choose (M - a) : ℕ) : ℤ)
      rw [← hpM, ← hM] at h3
      have := dvd_add h2 h3
      rwa [sub_add_sub_cancel] at this
    have h1 := T_mul (p * M) (p * a) (Nat.mul_pos hp.pos ha1) (Nat.mul_le_mul_left p haM)
    have h2 := T_mul M a ha1 haM
    rw [hsub] at h1
    have h3 : (a : ℤ) * (T (p * M) (p * a) - T M a) =
        (M : ℤ) * ((((p * a).choose (p * (M - a)) : ℕ) : ℤ) ^ (p * M)
          - ((a.choose (M - a) : ℕ) : ℤ) ^ M) := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h1' : (a : ℤ) * T (p * M) (p * a)
          = (M : ℤ) * (((p * a).choose (p * (M - a)) : ℕ) : ℤ) ^ (p * M) := by
        apply mul_left_cancel₀ hp0
        rw [← mul_assoc, ← mul_assoc]
        exact_mod_cast h1
      rw [mul_sub, mul_sub, h1', h2]
    refine cancel_p hp e r c hc _ ?_
    rw [← ha, h3]
    have hMd : (p : ℤ) ^ (r - 1) ∣ (M : ℤ) := by
      exact_mod_cast (⟨s, hM⟩ : p ^ (r - 1) ∣ M)
    refine dvd_trans (pow_dvd_pow _ (show e + r ≤ (r - 1) + r by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul hMd hD
  · have her : r ≤ e := by omega
    have haM' : a < M := by
      refine lt_of_le_of_ne haM ?_
      intro h
      have h1 : p ^ r ∣ M := by
        rw [← h, ha]; exact dvd_mul_of_dvd_left (pow_dvd_pow p her) _
      rw [hM] at h1
      have e1 : p ^ r = p ^ (r - 1) * p := by rw [← pow_succ]; congr 1; omega
      rw [e1] at h1
      exact hs ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).1 h1)
    have hrp := le_pow_pred hp r hr

    have hMr : r + 1 ≤ M := by
      have hs2 : 2 ≤ s := by
        by_contra h
        have : s ≤ 1 := by omega
        have h1 : M ≤ p ^ (r - 1) := by
          rw [hM]; exact le_trans (Nat.mul_le_mul_left _ this) (by simp)
        have h2 : p ^ (r - 1) ≤ a := by
          have : p ^ (r - 1) ∣ a := by
            rw [ha]; exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
          exact Nat.le_of_dvd ha1 this
        omega
      have : p ^ (r - 1) * 2 ≤ M := by rw [hM]; exact Nat.mul_le_mul_left _ hs2
      omega
    have hMp : M ≤ p * M := Nat.le_mul_of_pos_left M hp.pos
    apply dvd_sub
    · refine big_case hp (p * M) (p * a) r (e + 1) r (Nat.mul_pos hp.pos ha1)
        (Nat.mul_lt_mul_of_pos_left haM' hp.pos) s hs hpM (e + 1) c hc
        (by rw [ha, pow_succ']; ring) (by omega) ?_
      have : (e + 1 - r) * (r + 1) ≤ (e + 1 - r) * (p * M) :=
        Nat.mul_le_mul_left _ (le_trans hMr hMp)
      have : (e + 1 - r) * 1 * r ≤ (e + 1 - r) * r := by simp
      have h4 : r ≤ (e + 1 - r) * r := Nat.le_mul_of_pos_left r (by omega)
      rw [Nat.mul_add, mul_one] at *
      omega
    · refine big_case hp M a (r - 1) e r ha1 haM' s hs hM e c hc ha (by omega) ?_
      have h5 : (e - (r - 1)) * (r + 1) ≤ (e - (r - 1)) * M := Nat.mul_le_mul_left _ hMr
      have h4 : r ≤ (e - (r - 1)) * r := Nat.le_mul_of_pos_left r (by omega)
      rw [Nat.mul_add, mul_one] at h5
      omega

lemma b_congr {p : ℕ} (hp : p.Prime) (M r s : ℕ) (hr : 1 ≤ r) (hs : ¬ p ∣ s)
    (hM : M = p ^ (r - 1) * s) : (p : ℤ) ^ r ∣ b (p * M) - b M := by
  unfold b
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * M)) (fun n => p ∣ n)]
  have himg : (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n)
      = (Finset.Icc 1 M).image (fun a => p * a) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, a, rfl⟩
      refine ⟨a, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.pos⟩, rfl⟩
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at h1
      · exact h
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp.pos h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right _ _⟩
  rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    add_sub_right_comm, ← Finset.sum_sub_distrib]
  apply dvd_add
  · refine Finset.dvd_sum fun a ha => ?_
    rw [mem_Icc] at ha
    exact term_congr hp M a r s hr hs hM ha.1 ha.2
  · refine Finset.dvd_sum fun n hn => ?_
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have h4 : (p : ℤ) ^ r ∣ (n : ℤ) * T (p * M) n := by
      rw [T_mul _ _ h1 h2]
      refine dvd_mul_of_dvd_left ?_ _
      have : p ^ r ∣ p * M := by
        refine ⟨s, ?_⟩
        rw [hM, ← mul_assoc, ← pow_succ']; congr 2; omega
      exact_mod_cast this
    refine cancel_p hp 0 r n h3 _ ?_
    simpa using h4

def a : ℕ → ℤ
  | m => (b m - ∑ d ∈ m.properDivisors.attach,
      (d.1 : ℤ) * a d.1 ^ (m / d.1)) / (m : ℤ)
termination_by m => m
decreasing_by exact (Nat.mem_properDivisors.1 d.2).2

lemma a_eq (m : ℕ) : a m = (b m - ∑ d ∈ m.properDivisors,
    (d : ℤ) * a d ^ (m / d)) / (m : ℤ) := by
  rw [a]
  rw [Finset.sum_attach m.properDivisors (fun d => (d : ℤ) * a d ^ (m / d))]

lemma ghost (m : ℕ) (hm : 0 < m) : ∑ d ∈ m.divisors, (d : ℤ) * a d ^ (m / d) = b m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hdvd : (m : ℤ) ∣ b m - ∑ d ∈ m.properDivisors, (d : ℤ) * a d ^ (m / d) := by
      rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hk
      rw [← Int.natCast_dvd]
      push_cast
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; simp
      obtain ⟨r, s, hs, hms⟩ := decomp hp m (by omega)
      have hkr : k ≤ r := by
        rw [hms] at hk
        have := (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hs)).dvd_of_dvd_mul_right hk
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
      refine dvd_trans (pow_dvd_pow _ hkr) ?_
      have hr : 1 ≤ r := le_trans hk0 hkr
      set M := p ^ (r - 1) * s with hM
      have hpM : m = p * M := by
        rw [hms, hM, ← mul_assoc, ← pow_succ']; congr 2; omega
      have hM0 : 0 < M := by
        rcases Nat.eq_zero_or_pos M with h | h
        · rw [h, mul_zero] at hpM; omega
        · exact h
      have hMm : M < m := by
        rw [hpM]; exact (Nat.lt_mul_iff_one_lt_left hM0).2 hp.one_lt
      have hsub : M.divisors ⊆ m.properDivisors := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        rw [Nat.mem_properDivisors]
        refine ⟨hpM ▸ dvd_mul_of_dvd_right hd.1 p, lt_of_le_of_lt (Nat.le_of_dvd hM0 hd.1) hMm⟩
      rw [← Finset.sum_sdiff hsub]
      have h1 : (p : ℤ) ^ r ∣ ∑ d ∈ m.properDivisors \ M.divisors,
          (d : ℤ) * a d ^ (m / d) := by
        refine Finset.dvd_sum fun d hd => dvd_mul_of_dvd_left ?_ _
        rw [mem_sdiff, Nat.mem_properDivisors, Nat.mem_divisors] at hd
        obtain ⟨⟨hdm, _⟩, hnd⟩ := hd
        have : p ^ r ∣ d := by
          obtain ⟨q, hq⟩ := hdm
          have hpq : ¬ p ∣ q := by
            rintro ⟨q', rfl⟩
            apply hnd
            refine ⟨⟨q', ?_⟩, by omega⟩
            apply Nat.eq_of_mul_eq_mul_left hp.pos
            rw [← hpM, hq]; ring
          have h2 : p ^ r ∣ d * q := by rw [← hq, hms]; exact dvd_mul_right _ _
          exact (Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq)).dvd_of_dvd_mul_right h2
        exact_mod_cast this
      have h2 : (p : ℤ) ^ r ∣ ∑ d ∈ M.divisors,
          ((d : ℤ) * a d ^ (m / d) - (d : ℤ) * a d ^ (M / d)) := by
        refine Finset.dvd_sum fun d hd => ?_
        rw [Nat.mem_divisors] at hd
        obtain ⟨q, hq⟩ := hd.1
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
        have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
        obtain ⟨j, t, ht, hqt⟩ := decomp hp q hq0
        obtain ⟨i, u, hu, hdu⟩ := decomp hp d hd0.ne'
        have hij : i + j = r - 1 := by
          have hpr : Prime p := Nat.prime_iff.1 hp
          have hut : ¬ p ∣ u * t := fun h => (hpr.dvd_or_dvd h).elim hu ht
          have e : p ^ (i + j) * (u * t) = p ^ (r - 1) * s := by
            rw [← hM, hq, hdu, hqt, pow_add]; ring
          apply le_antisymm
          · have : p ^ (i + j) ∣ p ^ (r - 1) * s := ⟨_, e.symm⟩
            have := (Nat.Coprime.pow_left (i+j) ((Nat.Prime.coprime_iff_not_dvd hp).2 hs)).dvd_of_dvd_mul_right this
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
          · have : p ^ (r - 1) ∣ p ^ (i + j) * (u * t) := ⟨_, e⟩
            have := (Nat.Coprime.pow_left (r-1) ((Nat.Prime.coprime_iff_not_dvd hp).2 hut)).dvd_of_dvd_mul_right this
            exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
        have e1 : M / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd0]
        have e2 : m / d = p * q := by
          rw [hpM, hq, show p * (d * q) = d * (p * q) by ring, Nat.mul_div_cancel_left _ hd0]
        rw [e1, e2, ← mul_sub]
        have h3 := euler' hp (j + 1) t (by omega) (a d)
        have e3 : p ^ (j + 1) * t = p * q := by rw [hqt, pow_succ']; ring
        rw [e3, Nat.add_sub_cancel, ← hqt] at h3
        have e4 : r = i + (j + 1) := by omega
        rw [e4, pow_add]
        refine mul_dvd_mul ?_ h3
        exact_mod_cast (⟨u, hdu⟩ : p ^ i ∣ d)
      have h3 : ∑ d ∈ M.divisors, (d : ℤ) * a d ^ (M / d) = b M := ih M hMm hM0
      have h4 := b_congr hp M r s hr hs hM
      rw [← hpM] at h4
      rw [Finset.sum_sub_distrib, h3] at h2
      have := dvd_sub (dvd_sub h4 h1) h2
      convert this using 1
      ring
    rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons, Nat.div_self hm, pow_one, a_eq m,
      Int.mul_ediv_cancel' hdvd]
    ring

def F (d : ℕ) (c : ℤ) : ℤ⟦X⟧ := PowerSeries.mk fun j => if d ∣ j then c ^ (j / d) else 0

lemma F_mul (d : ℕ) (hd : 0 < d) (c : ℤ) : F d c * (1 - C c * X ^ d) = 1 := by
  ext j
  rw [mul_sub, mul_one, map_sub, show F d c * (C c * X ^ d) = C c * (F d c * X ^ d) by ring,
    coeff_C_mul, coeff_mul_X_pow', coeff_one]
  simp only [F, coeff_mk]
  by_cases h : d ≤ j
  · have hj0 : j ≠ 0 := by omega
    rw [if_pos h, if_neg hj0]
    by_cases h2 : d ∣ j
    · have h3 : d ∣ j - d := Nat.dvd_sub h2 dvd_rfl
      rw [if_pos h2, if_pos h3, ← pow_succ']
      have : j / d = (j - d) / d + 1 := Nat.div_eq_sub_div hd h
      rw [this, sub_self]
    · have h3 : ¬ d ∣ j - d := fun h3 => h2 (by
        have := Nat.dvd_add h3 (dvd_refl d)
        rwa [Nat.sub_add_cancel h] at this)
      rw [if_neg h2, if_neg h3]; ring
  · rw [if_neg h, mul_zero, sub_zero]
    by_cases hj : j = 0
    · subst hj; simp
    · have : ¬ d ∣ j := fun h2 => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h2)
      rw [if_neg this, if_neg hj]

def G (d : ℕ) (c : ℤ) : ℤ⟦X⟧ := C ((d : ℤ) * c) * X ^ d * F d c

lemma logder (d : ℕ) (hd : 0 < d) (c : ℤ) :
    X * derivative ℤ (F d c) = G d c * F d c := by
  have h := F_mul d hd c
  have h' := congrArg (derivative ℤ) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz, derivative_C, derivative_pow, derivative_X] at h'
  simp only [smul_eq_mul, mul_zero, add_zero, zero_sub, mul_one] at h'
  have hX : (X : ℤ⟦X⟧) ^ d = X * X ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h2 : X * derivative ℤ (F d c) * (1 - C c * X ^ d) = F d c * (C ((d:ℤ) * c) * X ^ d) := by
    rw [map_mul, map_natCast, hX]
    rw [hX] at h'
    linear_combination X * h'
  unfold G
  linear_combination F d c * h2 - X * derivative ℤ (F d c) * h

def P (N : ℕ) : ℤ⟦X⟧ := ∏ d ∈ Finset.Icc 1 N, F d (a d)

lemma logder_P (N : ℕ) :
    X * derivative ℤ (P N) = (∑ d ∈ Finset.Icc 1 N, G d (a d)) * P N := by
  unfold P
  have : ∀ S : Finset ℕ, (∀ d ∈ S, 0 < d) →
      X * derivative ℤ (∏ d ∈ S, F d (a d)) = (∑ d ∈ S, G d (a d)) * ∏ d ∈ S, F d (a d) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert x S hx ih =>
      intro h
      have h1 := ih (fun d hd => h d (mem_insert_of_mem hd))
      have h2 := logder x (h x (mem_insert_self _ _)) (a x)
      rw [prod_insert hx, sum_insert hx, Derivation.leibniz]
      simp only [smul_eq_mul]
      linear_combination F x (a x) * h1 + (∏ d ∈ S, F d (a d)) * h2
  exact this _ (fun d hd => (mem_Icc.1 hd).1)

lemma coeff_G (d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    coeff j (G d (a d)) = if d ∣ j then (d : ℤ) * a d ^ (j / d) else 0 := by
  unfold G
  rw [mul_assoc, coeff_C_mul, mul_comm (X ^ d), coeff_mul_X_pow']
  simp only [F, coeff_mk]
  by_cases h2 : d ∣ j
  · have h : d ≤ j := Nat.le_of_dvd hj h2
    have h3 : d ∣ j - d := Nat.dvd_sub h2 dvd_rfl
    rw [if_pos h, if_pos h3, if_pos h2, Nat.div_eq_sub_div hd h, pow_succ']
    ring
  · rw [if_neg h2]
    split_ifs with h h3
    · exact absurd (by
        have := Nat.dvd_add h3 (dvd_refl d)
        rwa [Nat.sub_add_cancel h] at this) h2
    · ring
    · ring

lemma coeff_sum_G (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N) :
    coeff j (∑ d ∈ Finset.Icc 1 N, G d (a d)) = b j := by
  rw [map_sum, ← ghost j hj]
  rw [Finset.sum_congr rfl (fun d hd => coeff_G d j (mem_Icc.1 hd).1 hj), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h hj, le_trans (Nat.le_of_dvd hj h) hjN⟩, h⟩

lemma coeff_sum_G0 (N : ℕ) : coeff 0 (∑ d ∈ Finset.Icc 1 N, G d (a d)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have : 0 < d := (mem_Icc.1 hd).1
  unfold G
  rw [mul_assoc, coeff_C_mul, mul_comm (X ^ d), coeff_mul_X_pow', if_neg (by omega), mul_zero]

lemma rec_P (N m : ℕ) (hm : m + 1 ≤ N) :
    ((m + 1 : ℕ) : ℤ) * coeff (m + 1) (P N)
      = ∑ j ∈ Finset.range (m + 1), b (j + 1) * coeff (m - j) (P N) := by
  have h := congrArg (coeff (m + 1)) (logder_P N)
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    coeff_sum_G0, zero_mul, add_zero] at h
  rw [mul_comm]
  push_cast
  rw [h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [coeff_sum_G N (j + 1) (by omega) (by omega), Nat.add_sub_add_right]

lemma l_b (j : ℕ) (hj : 0 < j) : (j : ℚ) * OeisA181082.l j = (b j : ℚ) := by
  unfold OeisA181082.l b
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  have h := T_mul j n hn.1 hn.2
  have h' : (n : ℚ) * (T j n : ℚ) = (j : ℚ) * ((n.choose (j - n) : ℕ) : ℚ) ^ j := by
    exact_mod_cast h
  have hn0 : (n : ℚ) ≠ 0 := by
    have : 0 < n := hn.1
    positivity
  have e : n + (j - n) = j := by omega
  rw [e]
  field_simp
  linear_combination -h'

lemma len (n : ℕ) : ((OeisA181082.step OeisA181082.l)^[n] [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp [OeisA181082.step, ih]

lemma main (N n : ℕ) (hn : n ≤ N) :
    ∀ i ≤ n, ((OeisA181082.step OeisA181082.l)^[n] [1]).getD i 0 = ((coeff i (P N) : ℤ) : ℚ) := by
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    have : coeff 0 (P N) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply, P, map_prod]
      refine Finset.prod_eq_one fun d _ => ?_
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [F]
    rw [this]; simp
  | succ n ih =>
    intro i hi
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply']
    set L := (OeisA181082.step OeisA181082.l)^[n] [1] with hL
    have hlen : L.length = n + 1 := len n
    unfold OeisA181082.step
    simp only [hlen]
    by_cases h : i ≤ n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih' i h
    · have : i = n + 1 := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero]
      have hr := rec_P N n hn
      have hr' : ((n + 1 : ℕ) : ℚ) * ((coeff (n + 1) (P N) : ℤ) : ℚ)
          = ∑ j ∈ Finset.range (n + 1), (b (j + 1) : ℚ) * ((coeff (n - j) (P N) : ℤ) : ℚ) := by
        exact_mod_cast hr
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hne, mul_comm ((coeff (n + 1) (P N) : ℤ) : ℚ), hr']
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [l_b (j + 1) (by omega), Nat.add_sub_cancel, ih' (n - j) (by omega)]

end

end A181082Sol

theorem solution : type_of% @_root_.OeisA181082.coef_integer := by
  intro n
  unfold OeisA181082.coef
  rw [A181082Sol.main n n le_rfl n le_rfl]
  exact Rat.den_intCast _
