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
import Blackdrome.Statements.OEIS_A183129_1

open PowerSeries Finset

set_option linter.style.existsImplication false

namespace BdA

noncomputable def D (u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ :=
  X * derivative ℤ (u : PowerSeries ℤ) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

lemma D_mul (u v : (PowerSeries ℤ)ˣ) : D (u * v) = D u + D v := by
  unfold D
  have hu : (u : PowerSeries ℤ) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := u.mul_inv
  have hv : (v : PowerSeries ℤ) * ((v⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := v.mul_inv
  rw [mul_inv, Units.val_mul, Units.val_mul, Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination
    (X * derivative ℤ (v : PowerSeries ℤ) * ((v⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * hu +
    (X * derivative ℤ (u : PowerSeries ℤ) * ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * hv

noncomputable def Dhom : (PowerSeries ℤ)ˣ →* Multiplicative (PowerSeries ℤ) :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (D u)) (fun u v => by
    simp [D_mul, ofAdd_add])

lemma D_zpow (u : (PowerSeries ℤ)ˣ) (e : ℤ) : D (u ^ e) = e • D u := by
  have h := map_zpow Dhom u e
  exact congrArg Multiplicative.toAdd h

lemma D_prod (s : Finset ℕ) (f : ℕ → (PowerSeries ℤ)ˣ) : D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  have h := map_prod Dhom f s
  have := congrArg Multiplicative.toAdd h
  rw [toAdd_prod] at this
  exact this

lemma factor (d : ℕ) (hd : 0 < d) : ∃ u : (PowerSeries ℤ)ˣ,
    ∀ m, coeff m (D u) = if d ∣ m ∧ 0 < m then (d : ℤ) else 0 := by
  have h1 : IsUnit (1 - X ^ d : PowerSeries ℤ) := by
    rw [isUnit_iff_constantCoeff]
    simp [zero_pow hd.ne']
  obtain ⟨w, hw⟩ := h1
  refine ⟨w⁻¹, fun m => ?_⟩
  let G : PowerSeries ℤ := mk fun m => if d ∣ m ∧ 0 < m then 1 else 0
  have hG : G * (1 - X ^ d) = X ^ d := by
    ext n
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow]
    simp only [G, coeff_mk]
    by_cases hn : d ≤ n
    · rw [if_pos hn]
      by_cases he : n = d
      · subst he
        simp [hd]
      · rw [if_neg he]
        have hlt : d < n := lt_of_le_of_ne hn (Ne.symm he)
        have : (d ∣ n - d ∧ 0 < n - d) ↔ (d ∣ n ∧ 0 < n) := by
          constructor
          · rintro ⟨h, _⟩
            exact ⟨(Nat.dvd_sub_iff_left hn dvd_rfl).mp h, by omega⟩
          · rintro ⟨h, _⟩
            exact ⟨Nat.dvd_sub h dvd_rfl, by omega⟩
        simp only [this, sub_self]
    · rw [if_neg hn, if_neg (by omega : n ≠ d)]
      have : ¬ (d ∣ n ∧ 0 < n) := by
        rintro ⟨h, h0⟩
        exact hn (Nat.le_of_dvd h0 h)
      simp [this]
  have hD : D w⁻¹ = C (d : ℤ) * G := by
    have hinv : D w⁻¹ = - D w := by
      have := D_zpow w (-1)
      simpa using this
    have hder : derivative ℤ (w : PowerSeries ℤ) = - (C (d : ℤ) * X ^ (d - 1)) := by
      rw [hw, map_sub, Derivation.map_one_eq_zero, zero_sub, derivative_pow, derivative_X, mul_one,
        map_natCast]
    have hX : (X : PowerSeries ℤ) * X ^ (d - 1) = X ^ d := by
      rw [← pow_succ']
      congr 1
      omega
    have hww : (w : PowerSeries ℤ) * ((w⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := w.mul_inv
    rw [hinv]
    unfold D
    rw [hder]
    rw [← hw] at hG
    linear_combination (C (d : ℤ) * ((w⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * hX
      - (C (d : ℤ) * ((w⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * hG
      + (C (d : ℤ) * G) * hww
  rw [hD, coeff_C_mul]
  simp only [G, coeff_mk]
  split_ifs <;> simp

lemma necklace (b : ℕ → ℤ)
    (hb : ∀ p m : ℕ, p.Prime → 0 < m → ((p ^ ((p * m).factorization p) : ℕ) : ℤ) ∣ b (p * m) - b m) :
    ∃ e : ℕ → ℤ, ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (d : ℤ) * e d = b n := by
  let e : ℕ → ℤ := Nat.strongRec fun n ih =>
    (b n - ∑ d ∈ n.properDivisors.attach, (d.1 : ℤ) * ih d.1 (Nat.mem_properDivisors.mp d.2).2) / n
  have he : ∀ n, e n = (b n - ∑ d ∈ n.properDivisors, (d : ℤ) * e d) / n := by
    intro n
    rw [← Finset.sum_attach n.properDivisors (fun d => (d : ℤ) * e d)]
    conv_lhs => unfold e; rw [Nat.strongRec]
  refine ⟨e, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hdvd : (n : ℤ) ∣ b n - ∑ d ∈ n.properDivisors, (d : ℤ) * e d := by
      rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hk
      rw [← Int.natCast_dvd]
      set r := n.factorization p with hr
      have hkr : k ≤ r := (hp.pow_dvd_iff_le_factorization hn.ne').mp hk
      refine dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hkr)) ?_
      rcases Nat.eq_zero_or_pos r with h0 | hrpos
      · rw [h0]; simp
      have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
      obtain ⟨m, hm⟩ := hpn
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
      have hmn : m < n := by
        rw [hm]; exact lt_mul_left hm0 hp.one_lt
      have h1 := hb p m hp hm0
      rw [← hm, ← hr] at h1
      have h2 := ih m hmn hm0
      have hsub : m.divisors ⊆ n.properDivisors := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        rw [Nat.mem_properDivisors]
        exact ⟨hm ▸ Dvd.dvd.mul_left hd.1 p, lt_of_le_of_lt (Nat.le_of_dvd hm0 hd.1) hmn⟩
      have h3 : ((p ^ r : ℕ) : ℤ) ∣ ∑ d ∈ n.properDivisors \ m.divisors, (d : ℤ) * e d := by
        refine Finset.dvd_sum fun d hd => Dvd.dvd.mul_right ?_ _
        rw [Finset.mem_sdiff, Nat.mem_properDivisors, Nat.mem_divisors] at hd
        obtain ⟨⟨hdn, _⟩, hdm⟩ := hd
        have hdm' : ¬ d ∣ m := fun h => hdm ⟨h, hm0.ne'⟩
        rw [Int.natCast_dvd_natCast]
        obtain ⟨t, ht⟩ := hdn
        have ht' : ¬ p ∣ t := by
          rintro ⟨s, hs⟩
          apply hdm'
          refine ⟨s, ?_⟩
          have : p * m = p * (d * s) := by rw [← hm, ht, hs]; ring
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        have hcop : Nat.Coprime (p ^ r) t :=
          Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr ht')
        apply hcop.dvd_of_dvd_mul_right
        rw [← ht, hr]
        exact Nat.ordProj_dvd n p
      have h4 := Finset.sum_sdiff (f := fun d : ℕ => (d : ℤ) * e d) hsub
      rw [← h4, h2]
      have := dvd_sub h1 h3
      convert this using 1
      ring
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors, he n, Int.mul_ediv_cancel' hdvd]
    ring

lemma integral (b : ℕ → ℤ)
    (hb : ∀ p m : ℕ, p.Prime → 0 < m → ((p ^ ((p * m).factorization p) : ℕ) : ℤ) ∣ b (p * m) - b m)
    (c : ℕ → ℚ) (h0 : c 0 = 1)
    (hc : ∀ m : ℕ, 0 < m → (m : ℚ) * c m = ∑ j ∈ range m, (b (j + 1) : ℚ) * c (m - 1 - j))
    (N : ℕ) : ∃ z : ℤ, c N = z := by
  obtain ⟨e, he⟩ := necklace b hb
  have hf : ∀ d : ℕ, ∃ u : (PowerSeries ℤ)ˣ, 0 < d →
      ∀ m, coeff m (D u) = if d ∣ m ∧ 0 < m then (d : ℤ) else 0 := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨u, hu⟩ := factor d hd
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hd⟩
  choose u hu using hf
  let P : (PowerSeries ℤ)ˣ := ∏ d ∈ Icc 1 N, u d ^ e d
  have hB : ∀ m, 0 < m → m ≤ N → coeff m (D P) = b m := by
    intro m hm hmN
    simp only [P, D_prod, D_zpow, map_sum, map_zsmul]
    rw [← he m hm]
    have : ∀ d ∈ Icc 1 N, e d • coeff m (D (u d)) = if d ∣ m then (d : ℤ) * e d else 0 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      rw [hu d (by omega)]
      by_cases h : d ∣ m
      · simp [h, hm, mul_comm]
      · simp [h]
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hm.ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hm, le_trans (Nat.le_of_dvd hm h) hmN⟩, h⟩
  have hDP0 : coeff 0 (D P) = 0 := by
    unfold D
    rw [mul_assoc, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
  have hPD : X * derivative ℤ (P : PowerSeries ℤ) = D P * (P : PowerSeries ℤ) := by
    unfold D
    rw [mul_assoc _ _ (P : PowerSeries ℤ), P.inv_mul, mul_one]

  set a : ℕ → ℤ := fun n => coeff n (P : PowerSeries ℤ) with ha
  have hrec : ∀ m, 0 < m → m ≤ N → (m : ℤ) * a m = ∑ j ∈ range m, b (j + 1) * a (m - 1 - j) := by
    intro m hm hmN
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := congrArg (coeff (k + 1)) hPD
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (D P) * coeff j (P : PowerSeries ℤ)),
      Finset.sum_range_succ', hDP0, zero_mul, add_zero] at h
    have : ∀ j ∈ range (k + 1), coeff (j + 1) (D P) * coeff (k + 1 - (j + 1)) (P : PowerSeries ℤ)
        = b (j + 1) * a (k + 1 - 1 - j) := by
      intro j hj
      rw [mem_range] at hj
      rw [hB (j + 1) (by omega) (by omega)]
      simp only [ha]
      congr 3
      omega
    rw [Finset.sum_congr rfl this] at h
    rw [← h]
    simp only [ha]
    push_cast
    ring
  have ha0 : a 0 * a 0 = 1 := by
    have h : IsUnit (a 0) := by
      simp only [ha, coeff_zero_eq_constantCoeff]
      exact P.isUnit.map constantCoeff
    rcases Int.isUnit_iff.mp h with h | h <;> rw [h] <;> norm_num
  have key : ∀ m, m ≤ N → c m = (a 0 : ℚ) * a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hmN
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [h0]; exact_mod_cast ha0.symm
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      apply mul_left_cancel₀ hm'
      have h1 : (m : ℚ) * a m = ∑ j ∈ range m, (b (j + 1) : ℚ) * a (m - 1 - j) := by
        exact_mod_cast hrec m hm hmN
      rw [hc m hm, mul_left_comm, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [ih (m - 1 - j) (by omega) (by omega)]
      ring
  exact ⟨a 0 * a N, by rw [key N le_rfl]; push_cast; ring⟩

def b (m : ℕ) : ℤ := ∑ k ∈ range m, (m.choose k : ℤ) * ((m - 1).choose k : ℤ) ^ (k ^ 2 + k - 1)

lemma prod_split (p j : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∏ i ∈ Icc 1 (p * j), f i =
      (∏ i ∈ (Icc 1 (p * j)).filter (fun i => ¬ p ∣ i), f i) * ∏ t ∈ Icc 1 j, f (p * t) := by
  have himg : (Icc 1 (p * j)).filter (fun i => p ∣ i) = (Icc 1 j).image (fun t => p * t) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, t, rfl⟩
      refine ⟨t, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp⟩, rfl⟩
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hp h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p t⟩
  rw [← Finset.prod_filter_not_mul_prod_filter (Icc 1 (p * j)) (fun i => p ∣ i), himg,
    Finset.prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

lemma prod_desc (n k : ℕ) (h : k ≤ n) :
    ∏ i ∈ Icc 1 k, ((n : ℤ) + 1 - i) = (n.choose k : ℤ) * ∏ i ∈ Icc 1 k, (i : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), ih (by omega)]
    have h1 := Nat.choose_succ_right_eq n k
    have h2 : (n.choose (k + 1) : ℤ) * ((k : ℤ) + 1) = (n.choose k : ℤ) * ((n : ℤ) - k) := by
      have : k ≤ n := by omega
      have := congrArg (fun x : ℕ => (x : ℤ)) h1
      push_cast [Nat.cast_sub ‹k ≤ n›] at this
      exact this
    push_cast
    linear_combination (-(∏ i ∈ Icc 1 k, (i : ℤ))) * h2

lemma term (p m j r : ℕ) (hp : p.Prime) (hr : 0 < r) (hdiv : p ^ r ∣ p * m) (hj : 0 < j) (hjm : j < m) :
    ((p ^ r : ℕ) : ℤ) ∣
      ((p * m).choose (p * j) : ℤ) * ((p * m - 1).choose (p * j) : ℤ) ^ ((p * j) ^ 2 + p * j - 1)
      - (m.choose j : ℤ) * ((m - 1).choose j : ℤ) ^ (j ^ 2 + j - 1) := by
  have hp0 := hp.pos
  have hm0 : 0 < m := by omega
  set S := (Icc 1 (p * j)).filter (fun i => ¬ p ∣ i) with hS
  set Dn : ℤ := ∏ i ∈ S, (i : ℤ) with hDn
  set Nn : ℤ := ∏ i ∈ S, (((p * m : ℕ) : ℤ) - i) with hNn
  set A' := (p * m - 1).choose (p * j) with hA'
  set B' := (p * m).choose (p * j) with hB'
  set a := (m - 1).choose j with haa
  set B := m.choose j with hBB
  have hpm : 0 < p * m := Nat.mul_pos hp0 hm0
  have hle : p * j ≤ p * m - 1 := by
    have : p * j < p * m := Nat.mul_lt_mul_of_pos_left hjm hp0
    omega
  have h1 : (A' : ℤ) * Dn = (a : ℤ) * Nn := by
    have e1 := prod_desc (p * m - 1) (p * j) hle
    have e2 := prod_desc (m - 1) j (by omega)
    have c1 : (((p * m - 1 : ℕ)) : ℤ) + 1 = ((p * m : ℕ) : ℤ) := by omega
    have c2 : (((m - 1 : ℕ)) : ℤ) + 1 = (m : ℤ) := by omega
    rw [c1, prod_split p j hp0, prod_split p j hp0] at e1
    rw [c2] at e2
    have e3 : ∏ t ∈ Icc 1 j, (((p * m : ℕ) : ℤ) - ((p * t : ℕ) : ℤ))
        = (p : ℤ) ^ (Icc 1 j).card * ((a : ℤ) * ∏ i ∈ Icc 1 j, (i : ℤ)) := by
      rw [← e2, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      push_cast; ring
    have e4 : ∏ t ∈ Icc 1 j, (((p * t : ℕ)) : ℤ)
        = (p : ℤ) ^ (Icc 1 j).card * ∏ i ∈ Icc 1 j, (i : ℤ) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      push_cast; ring
    rw [e3, e4] at e1
    have hne : (p : ℤ) ^ (Icc 1 j).card * ∏ i ∈ Icc 1 j, (i : ℤ) ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by exact_mod_cast hp0.ne')
      · rw [Finset.prod_ne_zero_iff]
        intro i hi
        rw [mem_Icc] at hi
        exact_mod_cast (by omega : i ≠ 0)
    apply mul_right_cancel₀ hne
    rw [← hS, ← hDn, ← hNn, ← hA'] at e1
    linear_combination -e1
  have h2 : (B' : ℤ) * Dn = (B : ℤ) * Nn := by
    have f1 : B' * (p * m - p * j) = A' * (p * m) := by
      have := Nat.choose_mul_succ_eq (p * m - 1) (p * j)
      rw [show p * m - 1 + 1 = p * m by omega] at this
      exact this.symm
    have f2 : B * (m - j) = a * m := by
      have := Nat.choose_mul_succ_eq (m - 1) j
      rw [show m - 1 + 1 = m by omega] at this
      exact this.symm
    have g1 : (B' : ℤ) * ((p : ℤ) * m - p * j) = A' * ((p : ℤ) * m) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) f1
      have hle' : p * j ≤ p * m := by omega
      push_cast [Nat.cast_sub hle'] at this
      exact this
    have g2 : (B : ℤ) * ((m : ℤ) - j) = a * m := by
      have := congrArg (fun x : ℕ => (x : ℤ)) f2
      push_cast [Nat.cast_sub hjm.le] at this
      exact this
    have hne : (p : ℤ) * ((m : ℤ) - j) ≠ 0 := by
      apply mul_ne_zero
      · exact_mod_cast hp0.ne'
      · have : (j : ℤ) < m := by exact_mod_cast hjm
        omega
    apply mul_right_cancel₀ hne
    linear_combination Dn * g1 + (p : ℤ) * m * h1 - (p : ℤ) * Nn * g2
  have hcard : S.card = j * (p - 1) := by
    have := Finset.card_filter_add_card_filter_not (s := Icc 1 (p * j)) (fun i => p ∣ i)
    have himg : (Icc 1 (p * j)).filter (fun i => p ∣ i) = (Icc 1 j).image (fun t => p * t) := by
      ext i
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, t, rfl⟩
        refine ⟨t, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp0⟩, rfl⟩
        exact Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hp0 h1, Nat.mul_le_mul_left p h2⟩, dvd_mul_right p t⟩
    rw [himg, Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hp0 h),
      ← hS] at this
    simp at this
    rw [Nat.mul_sub_one, mul_comm j p]
    omega
  have key : ((p ^ r : ℕ) : ℤ) ∣ (B' : ℤ) * (A' : ℤ) ^ ((p * j) ^ 2 + p * j - 1)
      - (B : ℤ) * (a : ℤ) ^ ((p * j) ^ 2 + p * j - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz : (((p * m : ℕ) : ℤ) : ZMod (p ^ r)) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]; exact hdiv
    have hN : (Nn : ZMod (p ^ r)) = (-1) ^ S.card * (Dn : ZMod (p ^ r)) := by
      rw [hNn, hDn, Int.cast_prod, Int.cast_prod, ← Finset.prod_neg]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Int.cast_sub, hz, zero_sub]
    have hU : IsUnit (Dn : ZMod (p ^ r)) := by
      rw [hDn, Int.cast_prod]
      refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i hi => ?_
      rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
      rw [hS, mem_filter] at hi
      exact Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hi.2).symm
    have k1 : (A' : ZMod (p ^ r)) = (-1) ^ S.card * a := by
      apply hU.mul_right_cancel
      have := congrArg (fun x : ℤ => (x : ZMod (p ^ r))) h1
      simp only [Int.cast_mul, Int.cast_natCast] at this
      rw [this, hN]; ring
    have k2 : (B' : ZMod (p ^ r)) = (-1) ^ S.card * B := by
      apply hU.mul_right_cancel
      have := congrArg (fun x : ℤ => (x : ZMod (p ^ r))) h2
      simp only [Int.cast_mul, Int.cast_natCast] at this
      rw [this, hN]; ring
    push_cast
    rw [k1, k2]
    set E := (p * j) ^ 2 + p * j - 1 with hE
    have hpj : 0 < p * j := Nat.mul_pos hp0 hj
    have hE1 : E + 1 = p * j * (p * j + 1) := by
      have : p * j * (p * j + 1) = (p * j) ^ 2 + p * j := by ring
      omega
    have hsign : ((-1 : ZMod (p ^ r)) ^ S.card) ^ (E + 1) = 1 := by
      rw [← pow_mul]
      apply Even.neg_one_pow
      rw [hE1]
      exact Even.mul_left (Nat.even_mul_succ_self _) _
    rw [mul_pow]
    rw [pow_succ] at hsign
    linear_combination ((B : ZMod (p ^ r)) * (a : ZMod (p ^ r)) ^ E) * hsign
  have key2 : ((p ^ r : ℕ) : ℤ) ∣ (B : ℤ) * (a : ℤ) ^ ((p * j) ^ 2 + p * j - 1)
      - (B : ℤ) * (a : ℤ) ^ (j ^ 2 + j - 1) := by
    set s := j.factorization p with hs
    have hsj : p ^ s ∣ j := Nat.ordProj_dvd j p

    have hm1 : p ^ (r - 1) ∣ m := by
      have : p ^ r = p * p ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this] at hdiv
      exact Nat.dvd_of_mul_dvd_mul_left hp0 hdiv
    have hBdvd : p ^ (r - 1 - s) ∣ B := by
      have hBj : B * j = m * (m - 1).choose (j - 1) := by
        have := Nat.add_one_mul_choose_eq (m - 1) (j - 1)
        rw [show m - 1 + 1 = m by omega, show j - 1 + 1 = j by omega] at this
        exact this.symm
      obtain ⟨j0, hj0⟩ := hsj
      have hcop : ¬ p ∣ j0 := by
        intro h
        have h' : p ^ (s + 1) ∣ j := by
          rw [pow_succ, hj0]; exact Nat.mul_dvd_mul_left _ h
        have := (hp.pow_dvd_iff_le_factorization hj.ne').mp h'
        omega
      by_cases hsr : s ≤ r - 1
      · have h3 : p ^ (r - 1) ∣ B * j := hBj ▸ Dvd.dvd.mul_right hm1 _
        have h4 : p ^ s * p ^ (r - 1 - s) ∣ p ^ s * (B * j0) := by
          rw [← pow_add, show s + (r - 1 - s) = r - 1 by omega]
          have : p ^ s * (B * j0) = B * j := by
            conv_rhs => rw [hj0]
            ring
          rw [this]; exact h3
        have h5 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 s) h4
        exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcop)).dvd_of_dvd_mul_right h5
      · rw [show r - 1 - s = 0 by omega]; simp
    have hee : j ^ 2 + j - 1 ≤ (p * j) ^ 2 + p * j - 1 := by
      have : j ≤ p * j := Nat.le_mul_of_pos_left j hp0
      have := Nat.pow_le_pow_left this 2
      omega
    have hdiff : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (a : ℤ) ^ ((p * j) ^ 2 + p * j - 1) - (a : ℤ) ^ (j ^ 2 + j - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, (p * j) ^ 2 + p * j - 1 = (j ^ 2 + j - 1) + t :=
        ⟨_, (Nat.add_sub_cancel' hee).symm⟩
      have htv : t = (p - 1) * j * ((p + 1) * j + 1) := by
        have h1 : 0 < j ^ 2 + j := by omega
        have h2 : 0 < (p * j) ^ 2 + p * j := by
          have := Nat.mul_pos hp0 hj; omega
        have : (t : ℤ) = ((p : ℤ) - 1) * j * (((p : ℤ) + 1) * j + 1) := by
          have h3 := congrArg (fun x : ℕ => (x : ℤ)) ht
          simp only [Nat.cast_add, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h1.ne'),
            Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h2.ne')] at h3
          push_cast at h3
          linear_combination -h3
        have hp1 : 1 ≤ p := hp0
        zify [hp1]
        exact this
      rw [ht, pow_add (a : ℤ)]
      have : (a : ℤ) ^ (j ^ 2 + j - 1) * (a : ℤ) ^ t - (a : ℤ) ^ (j ^ 2 + j - 1)
          = (a : ℤ) ^ (j ^ 2 + j - 1) * ((a : ℤ) ^ t - 1) := by ring
      rw [this]
      by_cases hpa : p ∣ a
      · apply Dvd.dvd.mul_right
        have hsle : s + 1 ≤ j ^ 2 + j - 1 := by
          have h1 : s < p ^ s := Nat.lt_pow_self hp.one_lt
          have h2 : p ^ s ≤ j := Nat.le_of_dvd hj hsj
          have h3 : 1 ≤ j ^ 2 := Nat.one_le_pow _ _ hj
          omega
        rw [Nat.cast_pow]
        exact dvd_trans (pow_dvd_pow _ hsle) (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hpa) _)
      · apply Dvd.dvd.mul_left
        have hcop : Nat.Coprime a (p ^ (s + 1)) :=
          Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
        have heu := Nat.ModEq.pow_totient hcop
        have htot : Nat.totient (p ^ (s + 1)) ∣ t := by
          rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel, htv]
          obtain ⟨j0, hj0⟩ := hsj
          refine ⟨j0 * ((p + 1) * j + 1), ?_⟩
          conv_lhs => arg 1; arg 2; rw [hj0]
          ring
        obtain ⟨q, hq⟩ := htot
        have h5 : a ^ t ≡ 1 [MOD p ^ (s + 1)] := by
          rw [hq, pow_mul]
          simpa using heu.pow q
        have h6 := Nat.modEq_iff_dvd.mp h5.symm
        simpa using h6
    rw [← mul_sub]
    have hfin : p ^ r ∣ p ^ (r - 1 - s) * p ^ (s + 1) := by
      rw [← pow_add]; exact pow_dvd_pow _ (by omega)
    refine dvd_trans (Int.natCast_dvd_natCast.mpr hfin) ?_
    rw [Nat.cast_mul]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hBdvd) hdiff
  have := dvd_add key key2
  rw [sub_add_sub_cancel] at this
  exact this

lemma gauss (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ((p ^ ((p * m).factorization p) : ℕ) : ℤ) ∣ b (p * m) - b m := by
  set r := (p * m).factorization p with hr
  have hpm : 0 < p * m := Nat.mul_pos hp.pos hm
  have hdiv : p ^ r ∣ p * m := Nat.ordProj_dvd _ p
  have hr0 : 0 < r := hp.factorization_pos_of_dvd hpm.ne' (dvd_mul_right p m)
  unfold b
  rw [← Finset.sum_filter_add_sum_filter_not (range (p * m)) (fun k => p ∣ k)]
  have himg : (range (p * m)).filter (fun k => p ∣ k) = (range m).image (fun j => p * j) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨h2, t, rfl⟩
      exact ⟨t, Nat.lt_of_mul_lt_mul_left h2, rfl⟩
    · rintro ⟨t, h, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left h hp.pos, dvd_mul_right p t⟩
  rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  apply dvd_add
  · refine Finset.dvd_sum fun j hj => ?_
    rw [mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    exact term p m j r hp hr0 hdiv hj0 hj
  · refine Finset.dvd_sum fun k hk => Dvd.dvd.mul_right ?_ _
    rw [mem_filter, mem_range] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk2)
    rw [Int.natCast_dvd_natCast]
    have h1 : (p * m).choose k * k = (p * m) * (p * m - 1).choose (k - 1) := by
      have := Nat.add_one_mul_choose_eq (p * m - 1) (k - 1)
      rw [show p * m - 1 + 1 = p * m by omega, show k - 1 + 1 = k by omega] at this
      exact this.symm
    have hcop : Nat.Coprime (p ^ r) k :=
      Nat.Coprime.pow_left r ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk2)
    apply hcop.dvd_of_dvd_mul_right
    rw [h1]
    exact Dvd.dvd.mul_right hdiv _

lemma b_eq (m : ℕ) : (b m : ℚ) = (m : ℚ) * OeisA183129.l m := by
  unfold b OeisA183129.l
  have hre : ∑ n ∈ Finset.Icc 1 m,
      (((((n + (m - n) - 1).choose (m - n)) : ℕ) : ℚ) ^ ((m - n) ^ 2 + (m - n))) / (n : ℚ)
      = ∑ k ∈ range m, ((((m - 1).choose k : ℕ) : ℚ) ^ (k ^ 2 + k)) / ((m - k : ℕ) : ℚ) := by
    refine Finset.sum_bij' (fun n _ => m - n) (fun k _ => m - k) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
    · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn; omega
    · intro k hk; simp only [mem_range] at hk; omega
    · intro n hn
      simp only [mem_Icc] at hn
      rw [show n + (m - n) - 1 = m - 1 by omega, show m - (m - n) = n by omega]
  rw [hre, Finset.mul_sum]
  push_cast [Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have h1 : (m - 1).choose k * m = m.choose k * (m - k) := by
    have := Nat.choose_mul_succ_eq (m - 1) k
    rwa [show m - 1 + 1 = m by omega] at this
  have h2 : (((m - 1).choose k : ℕ) : ℚ) * m = (m.choose k : ℚ) * ((m - k : ℕ) : ℚ) := by
    exact_mod_cast h1
  have h3 : ((m - k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : m - k ≠ 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    simp [this]
  have h4 : k ^ 2 + k = (k ^ 2 + k - 1) + 1 := by
    have : 0 < k ^ 2 + k := by omega
    omega
  conv_rhs => rw [h4, pow_succ]
  rw [mul_div_assoc', eq_div_iff h3]
  linear_combination (-(((m - 1).choose k : ℚ) ^ (k ^ 2 + k - 1))) * h2

lemma step_eq (l : ℕ → ℚ) (L : List ℚ) : OeisA183129.step l L = L ++
    [(∑ j ∈ Finset.range L.length, ((j + 1 : ℕ) : ℚ) * l (j + 1) * L.getD (L.length - 1 - j) 0)
      / (L.length : ℚ)] := rfl

lemma len (l : ℕ → ℚ) (n : ℕ) : (((OeisA183129.step l)^[n]) [1]).length = n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rw [step_eq]
    simp [ih]

lemma stable (l : ℕ → ℚ) (n i : ℕ) (h : i ≤ n) :
    (((OeisA183129.step l)^[n]) [1]).getD i 0 = OeisA183129.coef l i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [← ih (by omega), Function.iterate_succ_apply']
      rw [step_eq, List.getD_append _ _ _ _ (by rw [len]; omega)]
    · obtain rfl : i = n + 1 := by omega
      rfl

lemma rec_coef (l : ℕ → ℚ) (m : ℕ) (hm : 0 < m) :
    (m : ℚ) * OeisA183129.coef l m
      = ∑ j ∈ range m, ((j + 1 : ℕ) : ℚ) * l (j + 1) * OeisA183129.coef l (m - 1 - j) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h : OeisA183129.coef l (k + 1)
      = (∑ j ∈ range (k + 1), ((j + 1 : ℕ) : ℚ) * l (j + 1) * OeisA183129.coef l (k + 1 - 1 - j))
        / ((k + 1 : ℕ) : ℚ) := by
    conv_lhs => unfold OeisA183129.coef
    rw [Function.iterate_succ_apply']
    rw [step_eq, List.getD_append_right _ _ _ _ (by rw [len])]
    simp only [len, Nat.sub_self, List.getD_cons_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [stable l k _ (by omega)]
  rw [h, mul_div_cancel₀]
  exact_mod_cast (by omega : k + 1 ≠ 0)

end BdA

theorem solution : type_of% @_root_.OeisA183129.coef_integer := by
  intro n
  have h : ∃ z : ℤ, OeisA183129.coef OeisA183129.l n = z := by
    refine BdA.integral BdA.b BdA.gauss (OeisA183129.coef OeisA183129.l) rfl ?_ n
    intro m hm
    rw [BdA.rec_coef OeisA183129.l m hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BdA.b_eq]
  obtain ⟨z, hz⟩ := h
  rw [hz]
  exact Rat.den_intCast z
