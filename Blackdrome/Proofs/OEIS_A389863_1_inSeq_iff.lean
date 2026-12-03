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
import Blackdrome.Statements.OEIS_A389863_1

open OeisA389863

namespace BdrSol

def f (k i : ℕ) : ℚ := (((2 * k) % (i + 1) : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)

lemma count_eq (g : ℕ → ℚ) (v : ℚ) (k : ℕ) :
    ((List.range k).map g).count v = ((Finset.range k).filter fun i => g i = v).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : g k = v
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

def R (k : ℕ) : Finset ℚ := ((fracs k).toFinset).filter fun v => 2 ≤ (fracs k).count v

lemma mem_R (k : ℕ) (v : ℚ) :
    v ∈ R k ↔ ∃ i j, i < k ∧ j < k ∧ i ≠ j ∧ f k i = v ∧ f k j = v := by
  have hf : fracs k = (List.range k).map (f k) := rfl
  unfold R
  rw [Finset.mem_filter, List.mem_toFinset, hf, count_eq]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    exact ⟨i, j, hi.1, hj.1, hij, hi.2, hj.2⟩
  · rintro ⟨i, j, hi, hj, hij, h1, h2⟩
    refine ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, h1⟩, ?_⟩
    exact Finset.one_lt_card.2 ⟨i, by simp [hi, h1], j, by simp [hj, h2], hij⟩

lemma val_eq (n b d t : ℕ) (ht : 0 < t) (hn : d * t = n) :
    ((n % (b * t) : ℕ) : ℚ) / ((b * t : ℕ) : ℚ) = ((d % b : ℕ) : ℚ) / (b : ℚ) := by
  subst hn
  rw [Nat.mul_mod_mul_right]
  have : (t : ℚ) ≠ 0 := by positivity
  push_cast
  rw [mul_div_mul_right _ _ this]

lemma rep (k b d1 d2 : ℕ) (hk : 0 < k) (hb : 0 < b) (hne : d1 ≠ d2)
    (h1 : d1 ∣ 2 * k) (h2 : d2 ∣ 2 * k) (l1 : 2 * b ≤ d1) (l2 : 2 * b ≤ d2)
    (hm : d1 % b = d2 % b) : ((d1 % b : ℕ) : ℚ) / (b : ℚ) ∈ R k := by
  have key : ∀ d, d ∣ 2 * k → 2 * b ≤ d → ∃ t, 0 < t ∧ d * t = 2 * k ∧ b * t ≤ k ∧ 0 < b * t := by
    intro d hd hl
    obtain ⟨t, ht⟩ := hd
    have t0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; omega
      · exact h
    refine ⟨t, t0, ht.symm, ?_, Nat.mul_pos hb t0⟩
    have := Nat.mul_le_mul_right t hl
    rw [← ht, Nat.mul_assoc] at this
    omega
  obtain ⟨t1, p1, e1, q1, r1⟩ := key d1 h1 l1
  obtain ⟨t2, p2, e2, q2, r2⟩ := key d2 h2 l2
  rw [mem_R]
  refine ⟨b * t1 - 1, b * t2 - 1, by omega, by omega, ?_, ?_, ?_⟩
  · intro h
    have : b * t1 = b * t2 := by omega
    have : t1 = t2 := Nat.eq_of_mul_eq_mul_left hb this
    subst this
    exact hne (Nat.eq_of_mul_eq_mul_right p1 (e1.trans e2.symm))
  · unfold f
    rw [Nat.sub_add_cancel r1]
    exact val_eq _ _ _ _ p1 e1
  · unfold f
    rw [Nat.sub_add_cancel r2, hm]
    exact val_eq _ _ _ _ p2 e2

lemma char (k : ℕ) (v : ℚ) (hv : v ∈ R k) : v = 0 ∨ ∃ b d1 d2, 2 ≤ b ∧ d1 ≠ d2 ∧
    d1 ∣ 2 * k ∧ d2 ∣ 2 * k ∧ 2 * b ≤ d1 ∧ 2 * b ≤ d2 ∧ Nat.Coprime d1 b ∧ Nat.Coprime d2 b ∧
    d1 % b = d2 % b ∧ v = ((d1 % b : ℕ) : ℚ) / (b : ℚ) := by
  by_cases h0 : v = 0
  · exact Or.inl h0
  right
  rw [mem_R] at hv
  obtain ⟨i, j, hi, hj, hij, e1, e2⟩ := hv
  have key : ∀ i, i < k → f k i = v → ∃ d t, d * t = 2 * k ∧ v.den * t = i + 1 ∧
      2 * v.den ≤ d ∧ Nat.Coprime d v.den ∧ ((d % v.den : ℕ) : ℤ) = v.num := by
    intro i hi he
    set m := i + 1 with hm
    have m0 : 0 < m := by omega
    set t := Nat.gcd (2 * k) m with ht
    have t0 : 0 < t := Nat.gcd_pos_of_pos_right _ m0
    obtain ⟨d, hd⟩ : t ∣ 2 * k := Nat.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : t ∣ m := Nat.gcd_dvd_right _ _
    have hdt : d * t = 2 * k := by rw [hd, Nat.mul_comm]
    have hbt : b * t = m := by rw [hb, Nat.mul_comm]
    have b0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h] at hbt; omega
      · exact h
    have cop : Nat.Coprime d b := by
      have : Nat.gcd (d * t) (b * t) = t := by rw [hdt, hbt]
      rw [Nat.gcd_mul_right] at this
      exact Nat.eq_of_mul_eq_mul_right t0 (this.trans (Nat.one_mul t).symm)
    have cop' : Nat.Coprime (d % b) b := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact cop
    have hv' : v = ((d % b : ℕ) : ℚ) / (b : ℚ) := by
      rw [← he]
      unfold f
      rw [← hm, ← hbt]
      exact val_eq _ _ _ _ t0 hdt
    have hv'' : v = (((d % b : ℕ) : ℤ) : ℚ) / (((b : ℕ) : ℤ) : ℚ) := by
      rw [hv']; simp only [Int.cast_natCast]
    have bz : (0 : ℤ) < (b : ℤ) := by exact_mod_cast b0
    have hden : v.den = b := by
      have := Rat.den_div_eq_of_coprime (a := ((d % b : ℕ) : ℤ)) bz (by rwa [Int.natAbs_natCast])
      rw [← hv''] at this
      exact_mod_cast this
    have hnum : v.num = ((d % b : ℕ) : ℤ) := by
      have := Rat.num_div_eq_of_coprime (a := ((d % b : ℕ) : ℤ)) bz (by rwa [Int.natAbs_natCast])
      rw [← hv''] at this
      exact this
    refine ⟨d, t, hdt, by rw [hden]; exact hbt, ?_, by rw [hden]; exact cop, by rw [hden, hnum]⟩
    rw [hden]
    apply Nat.le_of_mul_le_mul_right _ t0
    rw [hdt, Nat.mul_assoc, hbt]
    omega
  obtain ⟨d1, t1, a1, b1, c1, g1, n1⟩ := key i hi e1
  obtain ⟨d2, t2, a2, b2, c2, g2, n2⟩ := key j hj e2
  have hmod : d1 % v.den = d2 % v.den := by exact_mod_cast n1.trans n2.symm
  have hb2 : 2 ≤ v.den := by
    have : v.den ≠ 1 := by
      intro h
      rw [h, Nat.mod_one] at n1
      exact h0 (Rat.num_eq_zero.1 (by simpa using n1.symm))
    have := v.den_pos
    omega
  refine ⟨v.den, d1, d2, hb2, ?_, ⟨t1, a1.symm⟩, ⟨t2, a2.symm⟩, c1, c2, g1, g2, hmod, ?_⟩
  · intro h
    subst h
    have d0 : 0 < d1 := by omega
    have : t1 = t2 := Nat.eq_of_mul_eq_mul_left d0 (a1.trans a2.symm)
    subst this
    omega
  · have : ((d1 % v.den : ℕ) : ℚ) = (v.num : ℚ) := by rw [← n1, Int.cast_natCast]
    rw [this, Rat.num_div_den]

lemma zero_mem (k : ℕ) (hk : 2 ≤ k) : (0 : ℚ) ∈ R k := by
  have := rep k 1 (2 * k) k (by omega) one_pos (by omega) dvd_rfl (Dvd.intro_left _ rfl)
    (by omega) (by omega) (by simp [Nat.mod_one])
  simpa [Nat.mod_one] using this

lemma two (k : ℕ) (hk : 2 ≤ k) (x y : ℚ) (hx : x ∈ R k) (hy : y ∈ R k)
    (x0 : x ≠ 0) (y0 : y ≠ 0) (xy : x ≠ y) : ¬ InSeq k := by
  intro h
  change (R k).card = 2 at h
  have : 2 < (R k).card :=
    Finset.two_lt_card.2 ⟨0, zero_mem k hk, x, hx, y, hy, x0.symm, y0.symm, xy⟩
  omega

def W (k b : ℕ) : Prop := ∃ a : ℕ, Nat.Coprime a b ∧ ((a : ℚ) / (b : ℚ)) ∈ R k

lemma mkW (k b d1 d2 : ℕ) (hk : 0 < k) (hb : 0 < b) (hne : d1 ≠ d2)
    (h1 : d1 ∣ 2 * k) (h2 : d2 ∣ 2 * k) (l1 : 2 * b ≤ d1) (l2 : 2 * b ≤ d2)
    (hm : d1 % b = d2 % b) (hc : Nat.Coprime d1 b) : W k b := by
  refine ⟨d1 % b, ?_, rep k b d1 d2 hk hb hne h1 h2 l1 l2 hm⟩
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact hc

lemma frac_ne_zero (a b : ℕ) (hb : 2 ≤ b) (h : Nat.Coprime a b) : (a : ℚ) / (b : ℚ) ≠ 0 := by
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at h
    omega
  have : b ≠ 0 := by omega
  positivity

lemma den_frac (a b : ℕ) (hb : 0 < b) (h : Nat.Coprime a b) : ((a : ℚ) / (b : ℚ)).den = b := by
  have bz : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) bz (by rwa [Int.natAbs_natCast])
  simp only [Int.cast_natCast] at this
  exact_mod_cast this

lemma twoW (k b c : ℕ) (hk : 2 ≤ k) (hb : 2 ≤ b) (hc : 2 ≤ c) (bc : b ≠ c)
    (x : W k b) (y : W k c) : ¬ InSeq k := by
  obtain ⟨a, ha, hx⟩ := x
  obtain ⟨e, he, hy⟩ := y
  refine two k hk _ _ hx hy (frac_ne_zero a b hb ha) (frac_ne_zero e c hc he) ?_
  intro h
  have := congrArg Rat.den h
  rw [den_frac a b (by omega) ha, den_frac e c (by omega) he] at this
  exact bc this

lemma w2 (k d1 d2 : ℕ) (hk : 0 < k) (hne : d1 ≠ d2) (h1 : d1 ∣ 2 * k) (h2 : d2 ∣ 2 * k)
    (l1 : 4 ≤ d1) (l2 : 4 ≤ d2) (o1 : d1 % 2 = 1) (o2 : d2 % 2 = 1) : W k 2 :=
  mkW k 2 d1 d2 hk (by omega) hne h1 h2 l1 l2 (by omega)
    (Nat.coprime_two_right.2 (Nat.odd_iff.2 o1))

lemma cop_prime (d p : ℕ) (hp : p.Prime) (h : ¬ p ∣ d) : Nat.Coprime d p :=
  (hp.coprime_iff_not_dvd.2 h).symm

lemma w3 (k d : ℕ) (hk : 0 < k) (h : 4 * d ∣ 2 * k) (l : 6 ≤ d) (h3 : ¬ 3 ∣ d) : W k 3 :=
  mkW k 3 d (4 * d) hk (by omega) (by omega) (dvd_trans (Dvd.intro_left _ rfl) h) h
    (by omega) (by omega) (by omega) (cop_prime d 3 Nat.prime_three h3)

lemma w4 (k d1 d2 d3 : ℕ) (hk : 0 < k) (n12 : d1 ≠ d2) (n13 : d1 ≠ d3) (n23 : d2 ≠ d3)
    (h1 : d1 ∣ 2 * k) (h2 : d2 ∣ 2 * k) (h3 : d3 ∣ 2 * k)
    (l1 : 8 ≤ d1) (l2 : 8 ≤ d2) (l3 : 8 ≤ d3)
    (o1 : d1 % 2 = 1) (o2 : d2 % 2 = 1) (o3 : d3 % 2 = 1) : W k 4 := by
  have c : ∀ d : ℕ, d % 2 = 1 → Nat.Coprime d 4 := fun d h => by
    have : Nat.Coprime d 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 h)
    exact Nat.Coprime.pow_right 2 this
  have : d1 % 4 = d2 % 4 ∨ d1 % 4 = d3 % 4 ∨ d2 % 4 = d3 % 4 := by omega
  rcases this with h | h | h
  · exact mkW k 4 d1 d2 hk (by omega) n12 h1 h2 l1 l2 h (c _ o1)
  · exact mkW k 4 d1 d3 hk (by omega) n13 h1 h3 l1 l3 h (c _ o1)
  · exact mkW k 4 d2 d3 hk (by omega) n23 h2 h3 l2 l3 h (c _ o2)

lemma w5 (k d : ℕ) (hk : 0 < k) (h : 6 * d ∣ 2 * k) (l : 10 ≤ d) (h5 : ¬ 5 ∣ d) : W k 5 :=
  mkW k 5 d (6 * d) hk (by omega) (by omega) (dvd_trans (Dvd.intro_left _ rfl) h) h
    (by omega) (by omega) (by omega) (cop_prime d 5 Nat.prime_five h5)

lemma oddcomp (m : ℕ) (hm : 19 ≤ m) (ho : m % 2 = 1) (hp : ¬ m.Prime) :
    ∃ p q, p.Prime ∧ m = p * q ∧ p ≤ q ∧ p = m.minFac ∧ 3 ≤ p ∧ 5 ≤ q ∧ p % 2 = 1 ∧ q % 2 = 1 := by
  have hpr : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hp
  have hle : m.minFac ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hpr.pos
    rw [← hq, ← pow_two]; exact hsq
  have hmod : (m.minFac * q) % 2 = 1 := by rw [← hq]; exact ho
  have hodd : Odd (m.minFac * q) := Nat.odd_iff.2 hmod
  rw [Nat.odd_mul] at hodd
  have o1 := Nat.odd_iff.1 hodd.1
  have o2 := Nat.odd_iff.1 hodd.2
  have p3 : 3 ≤ m.minFac := by have := hpr.two_le; omega
  refine ⟨m.minFac, q, hpr, hq, hle, rfl, p3, ?_, o1, o2⟩
  by_contra hc
  have q3 : q = 3 := by omega
  have : m.minFac = 3 := by omega
  rw [this, q3] at hq
  omega

lemma odd_case (k : ℕ) (hk : 37 ≤ k) (ho : k % 2 = 1) (hp : ¬ k.Prime) : ¬ InSeq k := by
  obtain ⟨p, q, hpr, hq, hle, hmin, p3, q5, o1, o2⟩ := oddcomp k (by omega) ho hp
  have qk : q ∣ k := ⟨p, by rw [hq, Nat.mul_comm]⟩
  have qlt : q < k := by
    have := Nat.mul_le_mul_right q p3
    omega
  have k0 : 0 < k := by omega
  have A : W k 2 := w2 k q k k0 (by omega) (Dvd.dvd.mul_left qk 2) (Dvd.intro_left _ rfl)
    (by omega) (by omega) o2 ho
  by_cases h5p : 5 ≤ p
  · have B : W k (p - 2) := by
      have e : p * (2 * q) = 2 * k := by rw [hq]; ring
      have ndvd : ∀ d, d ∣ k → Nat.Coprime d (p - 2) := by
        intro d hd
        apply Nat.coprime_of_dvd
        intro r hr hrd hrp
        have : r ≤ p - 2 := Nat.le_of_dvd (by omega) hrp
        have : k.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le (dvd_trans hrd hd)
        omega
      have hkpq : k = 2 * q + (p - 2) * q := by
        rw [← Nat.add_mul, show 2 + (p - 2) = p by omega]
        exact hq
      refine mkW k (p - 2) k (2 * q) k0 (by omega) ?_ (Dvd.intro_left _ rfl)
        (Nat.mul_dvd_mul_left 2 qk) (by omega) (by omega) ?_ (ndvd k dvd_rfl)
      · have := Nat.mul_le_mul_right q h5p
        omega
      · conv_lhs => rw [hkpq]
        rw [Nat.add_mul_mod_self_left]
    exact twoW k 2 (p - 2) (by omega) (by omega) (by omega) (by omega) A B
  · have p3' : p = 3 := by omega
    subst p3'
    by_cases h5 : 5 ∣ k
    · have h15 : 15 ∣ k := by omega
      have k45 : 45 ≤ k := by omega
      have d3 : k / 3 ∣ 2 * k := Dvd.dvd.mul_left (Nat.div_dvd_of_dvd (by omega)) 2
      have d5 : k / 5 ∣ 2 * k := Dvd.dvd.mul_left (Nat.div_dvd_of_dvd (by omega)) 2
      have B : W k 4 := w4 k k (k/3) (k/5) k0 (by omega) (by omega) (by omega)
        (Dvd.intro_left _ rfl) d3 d5 (by omega) (by omega) (by omega) ho (by omega) (by omega)
      exact twoW k 2 4 (by omega) (by omega) (by omega) (by omega) A B
    · have B : W k 5 := by
        have e : 6 * q = 2 * k := by omega
        have q10 : 10 ≤ q := by omega
        exact w5 k q k0 (e ▸ dvd_rfl) q10 (fun h => h5 (dvd_trans h qk))
      exact twoW k 2 5 (by omega) (by omega) (by omega) (by omega) A B

lemma even_oddm (m : ℕ) (hm : 19 ≤ m) (ho : m % 2 = 1) (hp : ¬ m.Prime) : ¬ InSeq (2 * m) := by
  obtain ⟨p, q, hpr, hq, hle, hmin, p3, q5, o1, o2⟩ := oddcomp m hm ho hp
  have qm : q ∣ m := ⟨p, by rw [hq, Nat.mul_comm]⟩
  have qlt : q < m := by
    have := Nat.mul_le_mul_right q p3
    omega
  have k0 : 0 < 2 * m := by omega
  have md : m ∣ 2 * (2 * m) := ⟨4, by ring⟩
  have A : W (2*m) 2 := w2 (2*m) q m k0 (by omega) (dvd_trans qm md) md
    (by omega) (by omega) o2 ho
  by_cases h3 : 3 ∣ m
  · by_cases h5 : 5 ∣ m
    · have h15 : 15 ∣ m := by omega
      have m45 : 45 ≤ m := by
        by_contra hc
        have : m = 15 ∨ m = 30 := by omega
        omega
      have d3 : m / 3 ∣ 2 * (2 * m) := dvd_trans (Nat.div_dvd_of_dvd (by omega)) md
      have d5 : m / 5 ∣ 2 * (2 * m) := dvd_trans (Nat.div_dvd_of_dvd (by omega)) md
      have B : W (2*m) 4 := w4 (2*m) m (m/3) (m/5) k0 (by omega) (by omega) (by omega)
        md d3 d5 (by omega) (by omega) (by omega) ho (by omega) (by omega)
      exact twoW _ 2 4 (by omega) (by omega) (by omega) (by omega) A B
    · by_cases h30 : 30 ≤ m
      · have B : W (2*m) 5 := by
          have e : 6 * (m / 3) ∣ 2 * (2 * m) := ⟨2, by omega⟩
          exact w5 (2*m) (m/3) k0 e (by omega) (by omega)
        exact twoW _ 2 5 (by omega) (by omega) (by omega) (by omega) A B
      · have : m = 21 ∨ m = 27 := by omega
        rcases this with rfl | rfl
        · have B : W (2*21) 5 :=
            mkW (2*21) 5 12 42 k0 (by omega) (by omega) (by norm_num) (by norm_num)
              (by omega) (by omega) (by norm_num) (by norm_num)
          exact twoW _ 2 5 (by omega) (by omega) (by omega) (by omega) A B
        · have B : W (2*27) 5 :=
            mkW (2*27) 5 12 27 k0 (by omega) (by omega) (by norm_num) (by norm_num)
              (by omega) (by omega) (by norm_num) (by norm_num)
          exact twoW _ 2 5 (by omega) (by omega) (by omega) (by omega) A B
  · have B : W (2*m) 3 := w3 (2*m) m k0 ⟨1, by ring⟩ (by omega) h3
    exact twoW _ 2 3 (by omega) (by omega) (by omega) (by omega) A B

lemma even_evenm (m : ℕ) (hm : 19 ≤ m) (he : m % 2 = 0) : ¬ InSeq (2 * m) := by
  have k0 : 0 < 2 * m := by omega

  obtain ⟨f, c, hc3, hmc⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) 3 (by omega)
  have cm : c ∣ m := ⟨3 ^ f, by rw [hmc, Nat.mul_comm]⟩
  have c2 : c % 2 = 0 := by
    have : 2 ∣ 3 ^ f * c := by rw [← hmc]; omega
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
      omega
    · omega
  have c0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  by_cases hc12 : 12 ≤ c
  ·
    have c4 : 4 * c ∣ 2 * (2 * m) := by
      rw [show 2 * (2 * m) = 4 * m by ring]; exact Nat.mul_dvd_mul_left 4 cm
    have c2' : 4 * (c / 2) ∣ 2 * (2 * m) := dvd_trans ⟨2, by omega⟩ c4
    have mk : ∀ d, 6 ≤ d → ¬ 3 ∣ d → 4 * d ∣ 2 * (2 * m) →
        ((d % 3 : ℕ) : ℚ) / ((3:ℕ):ℚ) ∈ R (2*m) := fun d l h3 h =>
      rep (2*m) 3 d (4*d) k0 (by omega) (by omega) (dvd_trans (Dvd.intro_left _ rfl) h) h
        (by omega) (by omega) (by omega)
    have x := mk c (by omega) hc3 c4
    have y := mk (c/2) (by omega) (by omega) c2'
    have h1 : c % 3 = 1 ∧ (c/2) % 3 = 2 ∨ c % 3 = 2 ∧ (c/2) % 3 = 1 := by omega
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at x <;> rw [b] at y <;>
      exact two (2*m) (by omega) _ _ x y (by norm_num) (by norm_num) (by norm_num)
  · have hc : (c = 2 ∨ c = 4 ∨ c = 8) ∨ c = 10 := by omega
    rcases hc with hc | h10
    swap
    · subst h10
      have f1 : f ≠ 0 := by rintro rfl; omega
      have h3m : 3 ∣ m := by rw [hmc]; exact Dvd.dvd.mul_right (dvd_pow_self 3 f1) _
      have h30 : 30 ∣ m := by omega
      have A : W (2*m) 2 := w2 (2*m) 5 15 k0 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have B : W (2*m) 3 := w3 (2*m) 10 k0 (by omega) (by omega) (by omega)
      exact twoW _ 2 3 (by omega) (by omega) (by omega) (by omega) A B
    by_cases hf : 3 ≤ f
    · have h27 : 27 ∣ m := by
        rw [hmc]; exact Dvd.dvd.mul_right (pow_dvd_pow 3 hf) _
      have h54 : 54 ∣ m := by omega
      have A : W (2*m) 2 := w2 (2*m) 9 27 k0 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have B : W (2*m) 5 := w5 (2*m) 18 k0 (by omega) (by omega) (by omega)
      exact twoW _ 2 5 (by omega) (by omega) (by omega) (by omega) A B
    · have : m = 24 ∨ m = 36 ∨ m = 72 := by
        have : f = 0 ∨ f = 1 ∨ f = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> omega
      rcases this with rfl | rfl | rfl
      · have A : W (2*24) 3 := mkW (2*24) 3 8 32 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        have B : W (2*24) 5 := mkW (2*24) 5 12 32 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        exact twoW _ 3 5 (by omega) (by omega) (by omega) (by omega) A B
      · have A : W (2*36) 5 := mkW (2*36) 5 12 72 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        have B : W (2*36) 7 := mkW (2*36) 7 16 72 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        exact twoW _ 5 7 (by omega) (by omega) (by omega) (by omega) A B
      · have A : W (2*72) 5 := mkW (2*72) 5 12 72 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        have B : W (2*72) 7 := mkW (2*72) 7 16 72 (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
          (by omega) (by omega) (by norm_num) (by norm_num)
        exact twoW _ 5 7 (by omega) (by omega) (by omega) (by omega) A B

lemma fwd (p : ℕ) (hp : p.Prime) (h19 : 19 ≤ p) : InSeq (2 * p) := by
  have k0 : 0 < 2 * p := by omega
  have podd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have p3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
    omega
  have x := rep (2*p) 3 p (4*p) k0 (by omega) (by omega) ⟨4, by ring⟩ ⟨1, by ring⟩
    (by omega) (by omega) (by omega)
  have x0 : ((p % 3 : ℕ) : ℚ) / ((3:ℕ):ℚ) ≠ 0 := by
    have : p % 3 ≠ 0 := by omega
    have : (0:ℚ) < ((p % 3 : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero this
    positivity
  have hR : R (2*p) = {0, ((p % 3 : ℕ) : ℚ) / ((3:ℕ):ℚ)} := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases char _ _ hv with h | ⟨b, d1, d2, hb, hne, h1, h2, l1, l2, c1, c2, hm, hv'⟩
      · simp [h]
      have div : ∀ d, d ∣ 2 * (2 * p) → 4 ≤ d → d = 4 ∨ d = p ∨ d = 2 * p ∨ d = 4 * p := by
        intro d hd h4
        rw [show 2 * (2 * p) = 4 * p by ring] at hd
        obtain ⟨a, b', ha, hb', rfl⟩ := Nat.dvd_mul.1 hd
        have ha4 : a ≤ 4 := Nat.le_of_dvd (by omega) ha
        have a3 : a ≠ 3 := by rintro rfl; omega
        have a0 : a ≠ 0 := by rintro rfl; simp at ha
        rcases (Nat.dvd_prime hp).1 hb' with rfl | rfl
        · omega
        · have : a = 1 ∨ a = 2 ∨ a = 4 := by omega
          rcases this with rfl | rfl | rfl <;> omega
      have main : ∀ d e, d < e → (d = 4 ∨ d = p ∨ d = 2 * p ∨ d = 4 * p) →
          (e = 4 ∨ e = p ∨ e = 2 * p ∨ e = 4 * p) → 2 * b ≤ d → Nat.Coprime d b →
          Nat.Coprime e b → d % b = e % b → b = 3 ∧ d = p := by
        intro d e hlt hd he l cd ce hmod
        have hdvd : b ∣ e - d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
        have no2 : ∀ x, 2 ∣ x → Nat.Coprime x b → b ≤ 2 → False := by
          intro x hx cx hb2
          have : b = 2 := by omega
          subst this
          have := Nat.Coprime.coprime_dvd_left hx cx
          simp at this
        rcases hd with rfl | rfl | rfl | rfl
        · exact (no2 4 (by norm_num) cd (by omega)).elim
        · rcases he with rfl | rfl | rfl | rfl
          · omega
          · omega
          · rw [show 2 * d - d = d by omega] at hdvd
            have := Nat.Coprime.eq_one_of_dvd cd.symm hdvd
            omega
          · rw [show 4 * d - d = 3 * d by omega] at hdvd
            have : b ∣ 3 := Nat.Coprime.dvd_of_dvd_mul_right cd.symm hdvd
            rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
            · omega
            · exact ⟨h, rfl⟩
        · rcases he with rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · rw [show 4 * p - 2 * p = 2 * p by omega] at hdvd
            have := Nat.Coprime.eq_one_of_dvd cd.symm hdvd
            omega
        · omega
      have D1 := div d1 h1 (by omega)
      have D2 := div d2 h2 (by omega)
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨rfl, rfl⟩ := main d1 d2 h D1 D2 l1 c1 c2 hm
        simp [hv']
      · obtain ⟨rfl, rfl⟩ := main d2 d1 h D2 D1 l2 c2 c1 hm.symm
        rw [hm] at hv'
        simp [hv']
    · intro v hv
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact zero_mem _ (by omega)
      · exact x
  change (R (2*p)).card = 2
  rw [hR, Finset.card_pair x0.symm]

lemma prime_case (k : ℕ) (hk : 37 ≤ k) (hp : k.Prime) : ¬ InSeq k := by
  intro h
  change (R k).card = 2 at h
  have : R k ⊆ {0} := by
    intro v hv
    rcases char _ _ hv with h | ⟨b, d1, d2, hb, hne, h1, h2, l1, l2, c1, c2, hm, hv'⟩
    · simp [h]
    exfalso
    have div : ∀ d, d ∣ 2 * k → 4 ≤ d → d = k ∨ d = 2 * k := by
      intro d hd h4
      obtain ⟨a, b', ha, hb', rfl⟩ := Nat.dvd_mul.1 hd
      have ha4 : a ≤ 2 := Nat.le_of_dvd (by omega) ha
      have a0 : a ≠ 0 := by rintro rfl; simp at ha
      rcases (Nat.dvd_prime hp).1 hb' with rfl | rfl
      · omega
      · have : a = 1 ∨ a = 2 := by omega
        rcases this with rfl | rfl <;> omega
    have main : ∀ d e, d = k → e = 2 * k → Nat.Coprime d b → 2 * b ≤ d → d % b = e % b → False := by
      intro d e hd he cd l hmod
      have hdvd : b ∣ e - d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
      rw [show e - d = d by omega] at hdvd
      have := Nat.Coprime.eq_one_of_dvd cd.symm hdvd
      omega
    rcases div d1 h1 (by omega) with a | a <;> rcases div d2 h2 (by omega) with b' | b'
    · omega
    · exact main d1 d2 a b' c1 l1 hm
    · exact main d2 d1 b' a c2 l2 hm.symm
    · omega
  have := Finset.card_le_card this
  simp at this
  omega

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA389863.inSeq_iff := by
  intro k hk
  constructor
  · intro h
    by_contra hc
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hm : ¬ m.Prime := fun hm => hc ⟨m, hm, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one m with me | mo
      · exact even_evenm m (by omega) me h
      · exact even_oddm m (by omega) mo hm h
    · by_cases hp : k.Prime
      · exact prime_case k hk hp h
      · exact odd_case k hk ho hp h
  · rintro ⟨p, hp, rfl⟩
    exact fwd p hp (by omega)
