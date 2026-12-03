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
import Blackdrome.Statements.OEIS_A181084_1

open Finset PowerSeries

namespace BdrA181084

lemma prod_split (p k : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ j ∈ Ioc 0 (p * k), f j =
      (∏ i ∈ Ioc 0 k, f (p * i)) * ∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← prod_filter_mul_prod_filter_not (Ioc 0 (p * k)) (fun j => p ∣ j)]
  congr 1
  have : (Ioc 0 (p * k)).filter (fun j => p ∣ j) = (Ioc 0 k).image (fun i => p * i) := by
    ext j
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, i, rfl⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_mul_pos_left h1
      · exact Nat.le_of_mul_le_mul_left h2 hp
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left _ h2⟩, dvd_mul_right _ _⟩
  rw [this, prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

lemma prod_add_eq (a k : ℕ) : ∏ j ∈ Ioc 0 k, (a + j) = k.factorial * (a + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Ioc_succ_top (Nat.zero_le _), ih, Nat.ascFactorial_succ, mul_comm]
    congr 1
    omega

lemma jac (p a k : ℕ) (hp : 0 < p) :
    (p * a + p * k).choose (p * k) * ∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), j
      = (a + k).choose k * ∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), (p * a + j) := by
  have h1 := prod_add_eq (p * a) (p * k)
  have h2 : (p * k).factorial = ∏ j ∈ Ioc 0 (p * k), j := by
    have := prod_add_eq 0 (p * k)
    simpa using this.symm
  have h3 : k.factorial = ∏ j ∈ Ioc 0 k, j := by
    have := prod_add_eq 0 k
    simpa using this.symm
  rw [prod_split p k hp, h2, prod_split p k hp (fun j => j)] at h1
  have h4 : ∏ i ∈ Ioc 0 k, (p * a + p * i) = p ^ k * (k.factorial * (a + k).choose k) := by
    rw [← prod_add_eq]
    simp_rw [← mul_add]
    rw [prod_mul_distrib]
    simp
  have h5 : ∏ i ∈ Ioc 0 k, p * i = p ^ k * k.factorial := by
    rw [prod_mul_distrib, h3]; simp
  rw [h4, h5] at h1
  have h6 : 0 < p ^ k * k.factorial := Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left h6
  calc p ^ k * k.factorial * ((p * a + p * k).choose (p * k) *
        ∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), j)
      = p ^ k * k.factorial * (∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), j) *
          (p * a + p * k).choose (p * k) := by ring
    _ = _ := by rw [← h1]; ring

lemma not_dvd_prod (p : ℕ) (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ j ∈ s, ¬ p ∣ f j) :
    ¬ p ∣ ∏ j ∈ s, f j := by
  intro hd
  obtain ⟨j, hj, hjd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hd
  exact h j hj hjd

lemma choose_dvd_of (p a k v : ℕ) (hp : p.Prime) (h : p ^ v ∣ (a + k).choose k) :
    p ^ v ∣ (p * a + p * k).choose (p * k) := by
  have hj := jac p a k hp.pos
  have hc : Nat.Coprime (p ^ v) (∏ j ∈ (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j), j) := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    exact not_dvd_prod p hp _ _ (fun j hj => (mem_filter.1 hj).2)
  apply hc.dvd_of_dvd_mul_right
  rw [hj]
  exact h.mul_right _

lemma card_S (p k : ℕ) (hp : 0 < p) :
    ((Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j)).card + k = p * k := by
  have := prod_split p k hp (fun _ => 2)
  simp only [prod_const, Nat.card_Ioc, Nat.sub_zero, ← pow_add] at this
  have := Nat.pow_right_injective (le_refl 2) this
  omega

lemma jac_zmod (p a k s : ℕ) (hp : p.Prime) (h : p ^ s ∣ a + k) :
    (((p * a + p * k).choose (p * k) : ℕ) : ZMod (p ^ (s + 1)))
      = (-1) ^ ((Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j)).card * ((a + k).choose k : ℕ) := by
  set S := (Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j) with hS
  have hj := congrArg (fun x : ℕ => (x : ZMod (p ^ (s + 1)))) (jac p a k hp.pos)
  simp only [← hS, Nat.cast_mul, Nat.cast_prod] at hj
  have hz : ((p * a + p * k : ℕ) : ZMod (p ^ (s + 1))) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ← mul_add, pow_succ']
    exact Nat.mul_dvd_mul_left _ h
  have hmem : ∀ j ∈ S, 0 < j ∧ j < p * k ∧ ¬ p ∣ j := by
    intro j hj
    rw [hS, mem_filter, mem_Ioc] at hj
    refine ⟨hj.1.1, lt_of_le_of_ne hj.1.2 ?_, hj.2⟩
    rintro rfl
    exact hj.2 (dvd_mul_right _ _)
  have hrefl : ∏ j ∈ S, ((p * k - j : ℕ) : ZMod (p ^ (s + 1))) = ∏ j ∈ S, (j : ZMod (p ^ (s + 1))) := by
    have hm : ∀ j ∈ S, p * k - j ∈ S := by
      intro j hj
      obtain ⟨h1, h2, h3⟩ := hmem j hj
      rw [hS, mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, fun hd => h3 ?_⟩
      have := Nat.dvd_sub (dvd_mul_right p k) hd
      rwa [Nat.sub_sub_self h2.le] at this
    refine prod_nbij' (fun j => p * k - j) (fun j => p * k - j) hm hm ?_ ?_ ?_
    · intro j hj
      have := (hmem j hj).2.1
      omega
    · intro j hj
      have := (hmem j hj).2.1
      omega
    · intro j _; rfl
  have hprod : ∏ j ∈ S, ((p * a + j : ℕ) : ZMod (p ^ (s + 1)))
      = (-1) ^ S.card * ∏ j ∈ S, (j : ZMod (p ^ (s + 1))) := by
    rw [← hrefl, ← prod_neg]
    refine prod_congr rfl (fun j hj => ?_)
    rw [Nat.cast_sub (hmem j hj).2.1.le]
    rw [Nat.cast_add] at hz ⊢
    linear_combination hz
  rw [hprod] at hj
  have hu : IsUnit (∏ j ∈ S, (j : ZMod (p ^ (s + 1)))) := by
    rw [← Nat.cast_prod, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact not_dvd_prod p hp _ _ (fun j hj => (hmem j hj).2.2)
  apply hu.mul_right_cancel
  rw [hj]
  ring

lemma core (p t m s u n k : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) (hu : ¬ p ∣ u)
    (hn : n = p ^ s * u) (hM : n + k = p ^ t * m) :
    ((p : ℤ) ^ (s + 1)) ∣ (((p * n).choose (p * k) : ℕ) : ℤ) ^ (p * (n + k) + 1)
      - ((n.choose k : ℕ) : ℤ) ^ (n + k + 1) := by
  by_cases hkn : n < k
  · rw [Nat.choose_eq_zero_of_lt hkn,
      Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left hkn hp.pos)]
    simp
  obtain ⟨a, ha⟩ : ∃ a, n = a + k := ⟨n - k, by omega⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero _))
  have htM : t + 1 ≤ n + k := by
    rw [hM]
    calc t + 1 ≤ p ^ t := Nat.lt_pow_self hp.one_lt
      _ ≤ p ^ t * m := Nat.le_mul_of_pos_right _ hm0
  have hpC : t < s → p ^ (s - t) ∣ n.choose k := by
    intro hts
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [add_zero, hn] at hM
      have h1 : p ^ (t + 1) ∣ p ^ t * m := by
        rw [← hM]; exact (pow_dvd_pow p hts).mul_right _
      rw [pow_succ] at h1
      exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h1)
    have htn : p ^ t ∣ n := by
      rw [hn]; exact (pow_dvd_pow p hts.le).mul_right _
    have htk : p ^ t ∣ k := by
      have : p ^ t ∣ n + k := by rw [hM]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_right htn).1 this
    obtain ⟨w, hw⟩ := htk
    have hpw : ¬ p ∣ w := by
      intro hd
      have h1 : p ^ (t + 1) ∣ n + k := by
        apply dvd_add
        · rw [hn]; exact (pow_dvd_pow p hts).mul_right _
        · rw [hw, pow_succ]; exact Nat.mul_dvd_mul_left _ hd
      rw [hM, pow_succ] at h1
      exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h1)
    have hid : n ∣ n.choose k * k := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [hk', hn']
      exact ⟨_, (Nat.add_one_mul_choose_eq n' k').symm⟩
    have h2 : p ^ t * p ^ (s - t) ∣ p ^ t * (n.choose k * w) := by
      rw [← pow_add, Nat.add_sub_cancel' hts.le]
      have : p ^ s ∣ n.choose k * k := (hn ▸ dvd_mul_right (p ^ s) u : p ^ s ∣ n).trans hid
      have e : p ^ t * (n.choose k * w) = n.choose k * k := by rw [mul_left_comm, ← hw]
      rw [e]; exact this
    have h3 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h2
    exact (Nat.Coprime.pow_left _ ((hp.coprime_iff_not_dvd).2 hpw)).dvd_of_dvd_mul_right h3
  by_cases hC : p ∣ n.choose k
  · obtain ⟨v, hv, hvd⟩ : ∃ v, s + 1 ≤ v * (n + k + 1) ∧ p ^ v ∣ n.choose k := by
      by_cases hts : t < s
      · refine ⟨s - t, ?_, hpC hts⟩
        obtain ⟨d, hd⟩ : ∃ d, s = t + (d + 1) := ⟨s - t - 1, by omega⟩
        have : s - t = d + 1 := by omega
        rw [this]
        have : (d + 1) * (t + 2) ≤ (d + 1) * (n + k + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      · exact ⟨1, by omega, by simpa using hC⟩
    have hB : p ^ (s + 1) ∣ (n.choose k) ^ (n + k + 1) := by
      refine (pow_dvd_pow p hv).trans ?_
      rw [pow_mul]; exact pow_dvd_pow_of_dvd hvd _
    have hA : p ^ (s + 1) ∣ ((p * n).choose (p * k)) ^ (p * (n + k) + 1) := by
      have h1 : p ^ v ∣ (p * n).choose (p * k) := by
        rw [ha, mul_add]; exact choose_dvd_of p a k v hp (ha ▸ hvd)
      refine (pow_dvd_pow p hv).trans ?_
      rw [pow_mul]
      refine (pow_dvd_pow_of_dvd h1 _).trans (pow_dvd_pow _ ?_)
      have : n + k ≤ p * (n + k) := Nat.le_mul_of_pos_left _ hp.pos
      omega
    apply dvd_sub
    · exact_mod_cast hA
    · exact_mod_cast hB
  · have hst : s ≤ t := by
      by_contra h
      exact hC ((dvd_pow_self p (by omega : s - t ≠ 0)).trans (hpC (by omega)))
    have hz : ((((p * n).choose (p * k) : ℕ)) : ZMod (p ^ (s + 1))) ^ (p * (n + k) + 1)
        = ((n.choose k : ℕ) : ZMod (p ^ (s + 1))) ^ (n + k + 1) := by
      have hj := jac_zmod p a k s hp (ha ▸ hn ▸ dvd_mul_right (p ^ s) u)
      rw [← mul_add, ← ha] at hj
      rw [hj, mul_pow]
      have hunit : IsUnit ((n.choose k : ℕ) : ZMod (p ^ (s + 1))) := by
        rw [ZMod.isUnit_iff_coprime]
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact hC
      have hpow : ((n.choose k : ℕ) : ZMod (p ^ (s + 1))) ^ (p * (n + k) + 1)
          = ((n.choose k : ℕ) : ZMod (p ^ (s + 1))) ^ (n + k + 1) := by
        have htot : Nat.totient (p ^ (s + 1)) ∣ (p - 1) * (n + k) := by
          rw [Nat.totient_prime_pow hp (show 0 < s + 1 by omega), Nat.add_sub_cancel, mul_comm (p ^ s)]
          apply Nat.mul_dvd_mul_left
          rw [hM]
          exact (pow_dvd_pow p hst).mul_right _
        have h1 : ((n.choose k : ℕ) : ZMod (p ^ (s + 1))) ^ ((p - 1) * (n + k)) = 1 := by
          obtain ⟨c, hc⟩ := htot
          obtain ⟨w, hw⟩ := hunit
          rw [hc, pow_mul, ← hw, ← Units.val_pow_eq_pow_val, ZMod.pow_totient]
          simp
        have h2 : p * (n + k) + 1 = (n + k + 1) + (p - 1) * (n + k) := by
          obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
          subst hq
          rw [Nat.add_sub_cancel]; ring
        rw [h2, pow_add ((n.choose k : ℕ) : ZMod (p ^ (s + 1))), h1, mul_one]
      have hsign : ((-1 : ZMod (p ^ (s + 1))) ^ ((Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j)).card)
          ^ (p * (n + k) + 1) = 1 := by
        have hcard := card_S p k hp.pos
        rcases hp.eq_two_or_odd' with h2 | hodd
        · have hc : ((Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j)).card = k := by
            have : p * k = k + k := by rw [h2]; ring
            omega
          rw [hc]
          rcases Nat.even_or_odd k with hk | hk
          · rw [hk.neg_one_pow, one_pow]
          · have hs0 : s = 0 := by
              by_contra hs
              have hpn : p ∣ n := hn ▸ (dvd_pow_self p hs).mul_right u
              obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.pos.ne'
              obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
                have := hk.pos; omega)
              have h3 : p ∣ n.choose k * k := by
                refine hpn.trans ?_
                rw [hk', hn']
                exact ⟨_, (Nat.add_one_mul_choose_eq n' k').symm⟩
              rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
              · exact hC h4
              · rw [h2] at h4
                exact (Nat.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 h4)
            have hneg : (-1 : ZMod (p ^ (s + 1))) = 1 := by
              rw [hs0, h2]; decide
            rw [hneg, one_pow, one_pow]
        · have : Even ((Ioc 0 (p * k)).filter (fun j => ¬ p ∣ j)).card := by
            obtain ⟨q, hq⟩ := hodd
            have : p * k = 2 * (q * k) + k := by rw [hq]; ring
            exact ⟨q * k, by omega⟩
          rw [this.neg_one_pow, one_pow]
      rw [hsign, one_mul, hpow]
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (((n.choose k : ℕ) : ℤ) ^ (n + k + 1))
      ((((p * n).choose (p * k) : ℕ) : ℤ) ^ (p * (n + k) + 1)) (p ^ (s + 1))).1
      (by simp only [Int.cast_pow, Int.cast_natCast]; exact hz.symm)
    exact_mod_cast this

def T (M n : ℕ) : ℤ :=
  ((n.choose (M - n) : ℕ) : ℤ) ^ (M + 1) +
    (if M - n = 0 then 0 else (((n - 1).choose (M - n - 1) : ℕ) : ℤ) *
      ((n.choose (M - n) : ℕ) : ℤ) ^ M)

def b (M : ℕ) : ℤ := ∑ n ∈ Icc 1 M, T M n

lemma T_mul (M n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ M) :
    (n : ℤ) * T M n = (M : ℤ) * ((n.choose (M - n) : ℕ) : ℤ) ^ (M + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, M = n + k := ⟨M - n, by omega⟩
  have e : M - n = k := by omega
  unfold T
  rw [e]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp [hk]
  · rw [if_neg h.ne']
    have hid : n * (n - 1).choose (k - 1) = n.choose k * k := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa using Nat.add_one_mul_choose_eq n' k'
    have hid' : (n : ℤ) * (((n - 1).choose (k - 1) : ℕ) : ℤ) = ((n.choose k : ℕ) : ℤ) * k := by
      exact_mod_cast hid
    have : (M : ℤ) = n + k := by exact_mod_cast hk
    rw [this, pow_succ]
    linear_combination ((n.choose k : ℕ) : ℤ) ^ M * hid'

lemma gauss (p t m : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) :
    (p : ℤ) ^ (t + 1) ∣ b (p ^ (t + 1) * m) - b (p ^ t * m) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  set M := p ^ t * m with hM
  have hpM : p ^ (t + 1) * m = p * M := by rw [hM, pow_succ]; ring
  rw [hpM]
  have himg : (Icc 1 (p * M)).filter (fun j => p ∣ j) = (Icc 1 M).image (fun i => p * i) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, i, rfl⟩
      refine ⟨i, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.pos_of_mul_pos_left h1
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp.pos h1, Nat.mul_le_mul_left _ h2⟩, dvd_mul_right _ _⟩
  have hsplit : b (p * M) = (∑ i ∈ Icc 1 M, T (p * M) (p * i))
      + ∑ j ∈ (Icc 1 (p * M)).filter (fun j => ¬ p ∣ j), T (p * M) j := by
    unfold b
    rw [← sum_filter_add_sum_filter_not (Icc 1 (p * M)) (fun j => p ∣ j), himg, sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [hsplit, b, add_sub_right_comm, ← sum_sub_distrib]
  apply dvd_add
  · refine dvd_sum (fun n hn => ?_)
    rw [mem_Icc] at hn
    obtain ⟨s, u, hu, hnu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.ne_one
    obtain ⟨k, hk⟩ : ∃ k, M = n + k := ⟨M - n, by omega⟩
    have hc := core p t m s u n k hp hm hu hnu (hk.symm.trans hM)
    have h1 := T_mul M n hn.1 hn.2
    have h2 := T_mul (p * M) (p * n) (Nat.mul_pos hp.pos hn.1) (Nat.mul_le_mul_left _ hn.2)
    have e1 : M - n = k := by omega
    have e2 : p * M - p * n = p * k := by rw [← Nat.mul_sub, e1]
    rw [e1] at h1
    rw [e2] at h2
    rw [← hk] at hc
    have h3 : (n : ℤ) * (T (p * M) (p * n) - T M n)
        = (M : ℤ) * ((((p * n).choose (p * k) : ℕ) : ℤ) ^ (p * M + 1)
            - ((n.choose k : ℕ) : ℤ) ^ (M + 1)) := by
      have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
      have h2' : (n : ℤ) * T (p * M) (p * n)
          = (M : ℤ) * (((p * n).choose (p * k) : ℕ) : ℤ) ^ (p * M + 1) := by
        apply mul_left_cancel₀ hp0
        push_cast at h2 ⊢
        linear_combination h2
      linear_combination h2' - h1
    have h4 : (p : ℤ) ^ s * (p : ℤ) ^ (t + 1) ∣ (p : ℤ) ^ s * ((u : ℤ) * (T (p * M) (p * n) - T M n)) := by
      have e3 : (p : ℤ) ^ s * ((u : ℤ) * (T (p * M) (p * n) - T M n))
          = (n : ℤ) * (T (p * M) (p * n) - T M n) := by
        have : (n : ℤ) = (p : ℤ) ^ s * u := by exact_mod_cast hnu
        rw [this]; ring
      rw [e3, h3]
      have e4 : (p : ℤ) ^ s * (p : ℤ) ^ (t + 1) = (p : ℤ) ^ t * (p : ℤ) ^ (s + 1) := by ring
      rw [e4]
      refine mul_dvd_mul ?_ hc
      have : (M : ℤ) = (p : ℤ) ^ t * m := by exact_mod_cast hM
      rw [this]; exact dvd_mul_right _ _
    have h5 := (mul_dvd_mul_iff_left (pow_ne_zero s hpZ.ne_zero)).1 h4
    refine hpZ.pow_dvd_of_dvd_mul_left _ ?_ h5
    exact_mod_cast hu
  · refine dvd_sum (fun j hj => ?_)
    rw [mem_filter, mem_Icc] at hj
    have h2 := T_mul (p * M) j hj.1.1 hj.1.2
    have h4 : (p : ℤ) ^ (t + 1) ∣ (j : ℤ) * T (p * M) j := by
      rw [h2]
      apply Dvd.dvd.mul_right
      have : ((p * M : ℕ) : ℤ) = (p : ℤ) ^ (t + 1) * m := by exact_mod_cast hpM.symm
      rw [this]; exact dvd_mul_right _ _
    refine hpZ.pow_dvd_of_dvd_mul_left _ ?_ h4
    exact_mod_cast hj.2

open ArithmeticFunction in
def g (n : ℕ) : ℤ := ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℤ) * b x.2

open ArithmeticFunction in
lemma g_sum (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, g d = b n := by
  have := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := g) (g := b)).2 (fun m _ => by
    simp [g])
  exact this n hn

lemma sum_divisors_coprime (x y : ℕ) (h : Nat.Coprime x y) (f : ℕ → ℤ) :
    ∑ d ∈ (x * y).divisors, f d = ∑ i ∈ x.divisors, ∑ j ∈ y.divisors, f (i * j) := by
  rw [Nat.divisors_mul, Finset.mul_def, sum_image, sum_product]
  rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 he
  simp only [coe_product, Set.mem_prod, mem_coe, Nat.mem_divisors] at h1 h2 he
  have key : ∀ i j, i ∣ x → j ∣ y → Nat.gcd (i * j) x = i ∧ Nat.gcd (i * j) y = j := by
    intro i j hi hj
    constructor
    · rw [Nat.Coprime.gcd_mul_right_cancel i (Nat.Coprime.coprime_dvd_left hj h.symm)]
      exact Nat.gcd_eq_left hi
    · rw [Nat.Coprime.gcd_mul_left_cancel j (Nat.Coprime.coprime_dvd_left hi h)]
      exact Nat.gcd_eq_left hj
  have k1 := key i j h1.1.1 h1.2.1
  have k2 := key i' j' h2.1.1 h2.2.1
  rw [he] at k1
  exact Prod.ext (k1.1.symm.trans k2.1) (k1.2.symm.trans k2.2)

open ArithmeticFunction in
lemma g_dvd (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ g n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p r hp hr
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0; simp
  rw [← Int.natCast_dvd]
  obtain ⟨a, w, hw, hnw⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) hn.ne' p hp.ne_one
  have hcop : Nat.Coprime p w := (hp.coprime_iff_not_dvd).2 hw
  have hra : r ≤ a := by
    rw [hnw] at hr
    have := (Nat.Coprime.pow_left r hcop).dvd_of_dvd_mul_right hr
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this
  refine (Int.natCast_dvd_natCast.2 (pow_dvd_pow p hra)).trans ?_
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have hg : g n = ∑ d ∈ n.divisors, (moebius d : ℤ) * b (n / d) :=
    Nat.sum_divisorsAntidiagonal (fun x y => (moebius x : ℤ) * b y)
  have hcop' : Nat.Coprime (p ^ (t + 1)) w := Nat.Coprime.pow_left _ hcop
  rw [hg, hnw, sum_divisors_coprime _ _ hcop', Nat.sum_divisors_prime_pow hp,
    sum_range_succ', sum_range_succ']
  have hzero : ∑ i ∈ range t, ∑ e ∈ w.divisors,
      (moebius (p ^ (i + 1 + 1) * e) : ℤ) * b (p ^ (t + 1) * w / (p ^ (i + 1 + 1) * e)) = 0 := by
    refine sum_eq_zero (fun i _ => sum_eq_zero (fun e _ => ?_))
    have : ¬ Squarefree (p ^ (i + 1 + 1) * e) := by
      intro h
      have h2 : p * p ∣ p ^ (i + 1 + 1) * e := by
        rw [← pow_two]
        exact (pow_dvd_pow p (by omega)).mul_right _
      exact hp.not_isUnit (h p h2)
    rw [moebius_eq_zero_of_not_squarefree this, zero_mul]
  rw [hzero, zero_add, ← sum_add_distrib]
  refine dvd_sum (fun e he => ?_)
  have hew : e ∣ w := Nat.dvd_of_mem_divisors he
  obtain ⟨f, hf⟩ := hew
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  have hpe : Nat.Coprime p e := Nat.Coprime.coprime_dvd_right ⟨f, hf⟩ hcop
  have hpf : ¬ p ∣ f := fun h => hw (hf ▸ h.mul_left e)
  have h1 : p ^ (t + 1) * w / (p ^ 0 * e) = p ^ (t + 1) * f := by
    rw [pow_zero, one_mul, hf, mul_left_comm, Nat.mul_div_cancel_left _ he0]
  have h2 : p ^ (t + 1) * w / (p ^ (0 + 1) * e) = p ^ t * f := by
    have : p ^ (t + 1) * w = (p ^ (0 + 1) * e) * (p ^ t * f) := by rw [hf]; ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hp.pos _) he0)]
  have h3 : moebius (p ^ (0 + 1) * e) = - moebius e := by
    rw [zero_add, pow_one, isMultiplicative_moebius.map_mul_of_coprime hpe,
      moebius_apply_prime hp]
    ring
  rw [h1, h2, h3, pow_zero, one_mul]
  have := (gauss p t f hp hpf).mul_left (moebius e)
  push_cast
  convert this using 1
  ring

def Q (P S : ℤ⟦X⟧) : Prop := X * derivative ℤ P = P * S

lemma Q_mul {P S P' S' : ℤ⟦X⟧} (h : Q P S) (h' : Q P' S') : Q (P * P') (S + S') := by
  unfold Q at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination P * h' + P' * h

lemma Q_one : Q 1 0 := by simp [Q]

lemma Q_inv (u : ℤ⟦X⟧ˣ) {S : ℤ⟦X⟧} (h : Q (u : ℤ⟦X⟧) S) : Q ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) (-S) := by
  unfold Q at *
  have h1 := congrArg (derivative ℤ) u.mul_inv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at h1
  have h2 := u.mul_inv
  set v : ℤ⟦X⟧ := ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  set w : ℤ⟦X⟧ := (u : ℤ⟦X⟧)
  linear_combination (v * X) * h1 - (v * v) * h - (X * derivative ℤ v + v * S) * h2

lemma Q_pow {P S : ℤ⟦X⟧} (h : Q P S) (n : ℕ) : Q (P ^ n) (n * S) := by
  induction n with
  | zero => simpa using Q_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact Q_mul ih h

lemma Q_zpow (u : ℤ⟦X⟧ˣ) {S : ℤ⟦X⟧} (h : Q (u : ℤ⟦X⟧) S) (z : ℤ) :
    Q ((u ^ z : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) (z * S) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    simpa using Q_pow h n
  · rw [zpow_neg, zpow_natCast]
    have := Q_inv (u ^ n) (S := n * S) (by rw [Units.val_pow_eq_pow_val]; exact Q_pow h n)
    simpa [neg_mul] using this

def G (m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (fun n => if m ∣ n ∧ n ≠ 0 then 1 else 0)

lemma G_eq (m : ℕ) (hm : 0 < m) : (1 - X ^ m) * G m = X ^ m := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow]
  unfold G
  simp only [coeff_mk]
  by_cases h : m ≤ n
  · rw [if_pos h]
    have hd : m ∣ n - m ↔ m ∣ n := Nat.dvd_sub_iff_left h (dvd_refl m)
    by_cases hnm : n = m
    · subst hnm; simp [hm.ne']
    · have h1 : n - m ≠ 0 := by omega
      have h2 : n ≠ 0 := by omega
      simp [hd, h1, h2, hnm]
  · rw [if_neg h, if_neg (show n ≠ m by omega), sub_zero, if_neg]
    rintro ⟨h1, h2⟩
    exact h (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1)

lemma factor (m : ℕ) (hm : 0 < m) (z : ℤ) : ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧
    Q P ((z * m : ℤ) * G m) := by
  have hc : constantCoeff (1 - X ^ m : ℤ⟦X⟧) = 1 := by
    simp [hm.ne']
  have hu : IsUnit (1 - X ^ m : ℤ⟦X⟧) := by
    rw [isUnit_iff_constantCoeff, hc]; exact isUnit_one
  obtain ⟨u, hu⟩ := hu
  have hQ : Q (u : ℤ⟦X⟧) (-((m : ℤ⟦X⟧) * G m)) := by
    unfold Q
    rw [hu, map_sub, Derivation.map_one_eq_zero, derivative_pow, derivative_X]
    have h1 : (X : ℤ⟦X⟧) * X ^ (m - 1) = X ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    linear_combination (-(m : ℤ⟦X⟧)) * h1 + (m : ℤ⟦X⟧) * G_eq m hm
  refine ⟨((u ^ (-z) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ?_, ?_⟩
  · have h1 : Units.map (constantCoeff (R := ℤ)).toMonoidHom u = 1 := by
      ext; simp [hu, hc]
    have h2 : Units.map (constantCoeff (R := ℤ)).toMonoidHom (u ^ (-z)) = 1 := by
      rw [map_zpow, h1, one_zpow]
    exact congrArg Units.val h2
  · have := Q_zpow u hQ (-z)
    have e : ((-z : ℤ) : ℤ⟦X⟧) * -((m : ℤ⟦X⟧) * G m) = ((z * m : ℤ) : ℤ⟦X⟧) * G m := by
      push_cast; ring
    rwa [e] at this

lemma product (a : ℕ → ℤ) (N : ℕ) : ∃ P : ℤ⟦X⟧, constantCoeff P = 1 ∧
    Q P (∑ m ∈ Icc 1 N, ((a m * m : ℤ) : ℤ⟦X⟧) * G m) := by
  induction N with
  | zero => exact ⟨1, by simp, by simpa using Q_one⟩
  | succ N ih =>
    obtain ⟨P, h1, h2⟩ := ih
    obtain ⟨P', h1', h2'⟩ := factor (N + 1) (Nat.succ_pos _) (a (N + 1))
    refine ⟨P * P', by simp [h1, h1'], ?_⟩
    rw [sum_Icc_succ_top (by omega)]
    exact Q_mul h2 h2'

lemma integral (N : ℕ) : ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ n, 1 ≤ n → n ≤ N →
    (n : ℤ) * c n = ∑ j ∈ range n, b (j + 1) * c (n - 1 - j) := by
  set a : ℕ → ℤ := fun m => g m / m with ha
  obtain ⟨P, h1, h2⟩ := product a N
  refine ⟨fun n => coeff n P, by simpa using h1, fun n hn hnN => ?_⟩
  set S := ∑ m ∈ Icc 1 N, ((a m * m : ℤ) : ℤ⟦X⟧) * G m with hS
  have hSc : ∀ i, i ≤ N → coeff i S = if i = 0 then 0 else b i := by
    intro i hi
    have : coeff i S = ∑ m ∈ Icc 1 N, if m ∣ i ∧ i ≠ 0 then g m else 0 := by
      rw [hS, map_sum]
      refine sum_congr rfl (fun m hm => ?_)
      rw [mem_Icc] at hm
      rw [← map_intCast (C (R := ℤ)), coeff_C_mul, G, coeff_mk]
      have : a m * m = g m := Int.ediv_mul_cancel (g_dvd m hm.1)
      simp [this]
    rw [this]
    split_ifs with h0
    · simp [h0]
    · rw [← g_sum i (Nat.pos_of_ne_zero h0), ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h, _⟩; exact ⟨h, h0⟩
      · rintro ⟨h, _⟩
        have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero h0), h3.trans hi⟩, h, h0⟩
  have h3 := congrArg (coeff n) h2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [coeff_succ_X_mul, coeff_derivative, mul_comm P S, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j P),
    sum_range_succ', hSc 0 (Nat.zero_le _), if_pos rfl, zero_mul, add_zero] at h3
  rw [mul_comm]
  push_cast
  rw [h3]
  refine sum_congr rfl (fun j hj => ?_)
  rw [mem_range] at hj
  rw [hSc (j + 1) (by omega), if_neg (Nat.succ_ne_zero _)]
  have : k + 1 - (j + 1) = k - j := by omega
  simp only [this, Nat.add_sub_cancel]

lemma b_eq (m : ℕ) (hm : 1 ≤ m) : (m : ℚ) * OeisA181084.l m = (b m : ℚ) := by
  unfold OeisA181084.l b
  rw [mul_sum, Int.cast_sum]
  refine sum_congr rfl (fun n hn => ?_)
  rw [mem_Icc] at hn
  have h := congrArg (fun z : ℤ => (z : ℚ)) (T_mul m n hn.1 hn.2)
  push_cast at h
  have hn0 : (n : ℚ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have e : n + (m - n) + 1 = m + 1 := by omega
  rw [e, ← mul_div_assoc, div_eq_iff hn0, ← h, mul_comm]

lemma main (n : ℕ) : (OeisA181084.coef OeisA181084.l n).den = 1 := by
  obtain ⟨c, hc0, hc⟩ := integral n
  have key : ∀ k, k ≤ n → (OeisA181084.step OeisA181084.l)^[k] [1]
      = (List.range (k + 1)).map (fun i => (c i : ℚ)) := by
    intro k
    induction k with
    | zero => intro _; simp [hc0]
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega), List.range_succ (n := k + 1),
        List.map_append]
      unfold OeisA181084.step
      simp only [List.length_map, List.length_range, List.map_cons, List.map_nil]
      congr 2
      have h := congrArg (fun z : ℤ => (z : ℚ)) (hc (k + 1) (by omega) hk)
      push_cast at h
      have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hk0, mul_comm (c (k + 1) : ℚ)]
      push_cast
      rw [h]
      refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      have hlt : k - j < k + 1 := by omega
      have e1 := b_eq (j + 1) (by omega)
      push_cast at e1
      rw [e1]
      simp [List.getD_eq_getElem?_getD, hlt]
  unfold OeisA181084.coef
  rw [key n le_rfl]
  simp [List.getD_eq_getElem?_getD]

end BdrA181084

theorem solution : type_of% @_root_.OeisA181084.coef_integer := by
  intro n
  exact BdrA181084.main n
