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

import Blackdrome.Statements.OEIS_A390100_1
public import Blackdrome.Statements.OEIS_A390100_1

namespace Bdr390100
open OeisA390100

def Good (n b a : ℕ) : Prop :=
  2 ≤ b ∧ ∃ s s', s ≠ s' ∧ s ∣ n ∧ s' ∣ n ∧ 2 * b ≤ s ∧ 2 * b ≤ s' ∧
    Nat.Coprime s b ∧ s % b = a ∧ s' % b = a

def Three (n : ℕ) : Prop := ∃ b1 a1 b2 a2 b3 a3, Good n b1 a1 ∧ Good n b2 a2 ∧ Good n b3 a3 ∧
  ¬(b1 = b2 ∧ a1 = a2) ∧ ¬(b1 = b3 ∧ a1 = a3) ∧ ¬(b2 = b3 ∧ a2 = a3)

lemma Good.mono {m n b a} (h : m ∣ n) (g : Good m b a) : Good n b a := by
  obtain ⟨hb, s, s', h1, h2, h3, h4⟩ := g
  exact ⟨hb, s, s', h1, h2.trans h, h3.trans h, h4⟩

lemma Three.mono {m n} (h : m ∣ n) (g : Three m) : Three n := by
  obtain ⟨b1, a1, b2, a2, b3, a3, g1, g2, g3, d⟩ := g
  exact ⟨b1, a1, b2, a2, b3, a3, g1.mono h, g2.mono h, g3.mono h, d⟩

noncomputable def f (k i : ℕ) : ℚ := (((2 * k) % (i + 1) : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)

def R (k : ℕ) : Finset ℚ := ((fracs k).toFinset).filter fun v => 2 ≤ (fracs k).count v

lemma mem_R (k : ℕ) (v : ℚ) :
    v ∈ R k ↔ ∃ i j, i < k ∧ j < k ∧ i ≠ j ∧ f k i = v ∧ f k j = v := by
  have hc : (fracs k).count v = ((Finset.range k).filter fun i => v = f k i).card := by
    have : (fracs k).count v = Multiset.count v ((Finset.range k).val.map (f k)) := by
      rw [Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.coe_count]
      rfl
    rw [this, Multiset.count_map]
    rfl
  unfold R
  rw [Finset.mem_filter, hc]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    exact ⟨i, j, hi.1, hj.1, hij, hi.2.symm, hj.2.symm⟩
  · rintro ⟨i, j, hi, hj, hij, h1, h2⟩
    refine ⟨?_, Finset.one_lt_card.2 ⟨i, ?_, j, ?_, hij⟩⟩
    · rw [List.mem_toFinset]
      exact List.mem_map.2 ⟨i, List.mem_range.2 hi, h1⟩
    · simp [hi, h1]
    · simp [hj, h2]

lemma idx (k b s : ℕ) (hk : 0 < k) (hb : 2 ≤ b) (hs : s ∣ 2 * k) (hbs : 2 * b ≤ s) :
    ∃ i, i < k ∧ (i + 1) * s = b * (2 * k) ∧ f k i = ((s % b : ℕ) : ℚ) / (b : ℚ) := by
  obtain ⟨t, ht⟩ := hs
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; omega
    · exact h
  have hm : 0 < b * t := Nat.mul_pos (by omega) ht0
  have hmk : b * t ≤ k := by
    have : 2 * b * t ≤ s * t := Nat.mul_le_mul_right t hbs
    rw [← ht, mul_assoc] at this
    omega
  refine ⟨b * t - 1, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hm, ht]; ring
  · unfold f
    rw [Nat.sub_add_cancel hm, ht, Nat.mul_mod_mul_right]
    have h1 : (t : ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
    push_cast
    rw [mul_div_mul_right _ _ h1]

lemma good_mem (k b a : ℕ) (hk : 0 < k) (g : Good (2 * k) b a) : (a : ℚ) / b ∈ R k := by
  obtain ⟨hb, s, s', hne, hs, hs', h1, h2, _, ha, ha'⟩ := g
  obtain ⟨i, hi, ei, fi⟩ := idx k b s hk hb hs h1
  obtain ⟨j, hj, ej, fj⟩ := idx k b s' hk hb hs' h2
  rw [mem_R]
  refine ⟨i, j, hi, hj, ?_, by rw [fi, ha], by rw [fj, ha']⟩
  intro h
  subst h
  have : (i + 1) * s = (i + 1) * s' := by rw [ei, ej]
  exact hne (Nat.eq_of_mul_eq_mul_left (by omega) this)

lemma good_cop {n b a} (g : Good n b a) : Nat.Coprime a b ∧ 0 < a ∧ 2 ≤ b := by
  obtain ⟨hb, s, s', _, _, _, _, _, hc, ha, _⟩ := g
  have h : Nat.Coprime a b := by
    rw [← ha]
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hc
  refine ⟨h, ?_, hb⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    simp [Nat.Coprime] at h
    omega
  · exact h0

lemma frac_ne {n b a b' a'} (g : Good n b a) (g' : Good n b' a') (h : ¬(b = b' ∧ a = a')) :
    (a : ℚ) / b ≠ (a' : ℚ) / b' := by
  intro e
  obtain ⟨c, _, hb⟩ := good_cop g
  obtain ⟨c', _, hb'⟩ := good_cop g'
  have e' : ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) = ((a' : ℤ) : ℚ) / ((b' : ℤ) : ℚ) := by
    simp only [Int.cast_natCast]; exact e
  have := Rat.div_int_inj (a := a) (b := b) (c := a') (d := b') (by omega) (by omega)
    (by simpa using c) (by simpa using c') e'
  omega

lemma frac_pos {n b a} (g : Good n b a) : (a : ℚ) / b ≠ 0 := by
  obtain ⟨_, ha, hb⟩ := good_cop g
  have h1 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by omega
    exact_mod_cast this
  exact div_ne_zero h1 h2

lemma zero_mem (k : ℕ) (hk : 2 ≤ k) : (0 : ℚ) ∈ R k := by
  rw [mem_R]
  refine ⟨0, 1, by omega, by omega, by omega, ?_, ?_⟩
  · simp [f, Nat.mod_one]
  · simp [f]

lemma three_not (k : ℕ) (hk : 2 ≤ k) (h : Three (2 * k)) : ¬ InSeq k := by
  obtain ⟨b1, a1, b2, a2, b3, a3, g1, g2, g3, d12, d13, d23⟩ := h
  intro hs
  change (R k).card = 3 at hs
  have sub : ({0, (a1 : ℚ) / b1, (a2 : ℚ) / b2, (a3 : ℚ) / b3} : Finset ℚ) ⊆ R k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact zero_mem k hk
    · exact good_mem k _ _ (by omega) g1
    · exact good_mem k _ _ (by omega) g2
    · exact good_mem k _ _ (by omega) g3
  have c := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] at c
  · omega
  · simpa using frac_ne g2 g3 d23
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨frac_ne g1 g2 d12, frac_ne g1 g3 d13⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(frac_pos g1).symm, (frac_pos g2).symm, (frac_pos g3).symm⟩

lemma rep (k : ℕ) (v : ℚ) (hv : v ∈ R k) (h0 : v ≠ 0) :
    ∃ b a : ℕ, v = (a : ℚ) / b ∧ Good (2 * k) b a := by
  rw [mem_R] at hv
  obtain ⟨i, j, hi, hj, hij, fi, fj⟩ := hv
  have hv0 : 0 ≤ v := by rw [← fi]; unfold f; positivity
  have key : ∀ i, i < k → f k i = v →
      ∃ s t, s * t = 2 * k ∧ i + 1 = v.den * t ∧ 2 * v.den ≤ s ∧
        Nat.Coprime s v.den ∧ s % v.den = v.num.natAbs := by
    intro i hi fi
    set b := v.den with hb
    set a := v.num.natAbs with ha
    have hb0 : 0 < b := v.den_pos
    have hcop : Nat.Coprime a b := v.reduced
    have hva : v = (a : ℚ) / b := by
      have hn : (a : ℤ) = v.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hv0)
      have : (a : ℚ) = (v.num : ℚ) := by
        rw [← Int.cast_natCast (R := ℚ) a, hn]
      rw [this, hb, Rat.num_div_den]
    set m := i + 1 with hm
    set r := (2 * k) % m with hr
    have e : r * b = a * m := by
      have h1 : (r : ℚ) / (m : ℚ) = (a : ℚ) / b := by rw [← hva, ← fi]; rfl
      have h2 : (m : ℚ) ≠ 0 := by
        have : m ≠ 0 := by omega
        exact_mod_cast this
      have h3 : (b : ℚ) ≠ 0 := by exact_mod_cast hb0.ne'
      rw [div_eq_div_iff h2 h3] at h1
      exact_mod_cast h1
    have hbm : b ∣ m := by
      have : b ∣ a * m := ⟨r, by rw [← e, mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_left this
    obtain ⟨t, ht⟩ := hbm
    have hrt : r = a * t := by
      have : r * b = (a * t) * b := by rw [e, ht]; ring
      exact Nat.eq_of_mul_eq_mul_right hb0 this
    have hdiv := Nat.div_add_mod (2 * k) m
    rw [← hr] at hdiv
    set q := (2 * k) / m with hq
    have hs : (b * q + a) * t = 2 * k := by
      rw [← hdiv, hrt, ht]; ring
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have hab : a < b := by
      have : r < m := Nat.mod_lt _ (by omega)
      rw [hrt, ht] at this
      exact Nat.lt_of_mul_lt_mul_right this
    have hmod : (b * q + a) % b = a := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
    refine ⟨b * q + a, t, hs, ht, ?_, ?_, hmod⟩
    · have : (2 * b) * t ≤ (b * q + a) * t := by
        rw [hs, mul_assoc, ← ht]; omega
      exact Nat.le_of_mul_le_mul_right this ht0
    · unfold Nat.Coprime
      rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
      exact hcop
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := key i hi fi
  obtain ⟨s', t', h1', h2', h3', _, h5'⟩ := key j hj fj
  refine ⟨v.den, v.num.natAbs, ?_, ?_, s, s', ?_, ⟨t, h1.symm⟩, ⟨t', h1'.symm⟩, h3, h3', h4, h5, h5'⟩
  · have hn : (v.num.natAbs : ℤ) = v.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hv0)
    have : (v.num.natAbs : ℚ) = (v.num : ℚ) := by
      rw [← Int.cast_natCast (R := ℚ) v.num.natAbs, hn]
    rw [this, Rat.num_div_den]
  · have : v.den ≠ 1 := by
      intro hd
      rw [hd, Nat.mod_one] at h5
      apply h0
      rw [← Rat.num_eq_zero]
      omega
    have := v.den_pos
    omega
  · intro hss
    subst hss
    have ht : t = t' := by
      have hs0 : 0 < s := by have := v.den_pos; omega
      exact Nat.eq_of_mul_eq_mul_left hs0 (h1.trans h1'.symm)
    subst ht
    omega

lemma good_ord {n b a} (g : Good n b a) :
    ∃ s s', s' < s ∧ s ∣ n ∧ s' ∣ n ∧ 2 * b ≤ s' ∧ Nat.Coprime s' b ∧ s' % b = a ∧
      b ∣ s - s' := by
  obtain ⟨hb, s, s', hne, hs, hs', h1, h2, hc, ha, ha'⟩ := g
  have hc' : Nat.Coprime s' b := by
    unfold Nat.Coprime at hc ⊢
    rw [Nat.gcd_comm, Nat.gcd_rec] at hc ⊢
    rwa [ha', ← ha]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨s', s, h, hs', hs, h1, hc, ha,
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (show s' % b = s % b by rw [ha, ha']))⟩
  · exact ⟨s, s', h, hs, hs', h2, hc', ha',
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (show s % b = s' % b by rw [ha, ha']))⟩

lemma dvd_mul_prime {c p s : ℕ} (hp : p.Prime) (h : s ∣ c * p) :
    ∃ x, x ∣ c ∧ (s = x ∨ s = x * p) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.1 h
  rcases (Nat.dvd_prime hp).1 hy with rfl | rfl
  · exact ⟨x, hx, Or.inl (mul_one x)⟩
  · exact ⟨x, hx, Or.inr rfl⟩

lemma kill {b s c d : ℕ} (hc : Nat.Coprime s b) (hd : b ∣ d) (e : d ∣ c * s) : b ∣ c :=
  hc.symm.dvd_of_dvd_mul_right (hd.trans e)

lemma six (p b a : ℕ) (hp : p.Prime) (h7 : 11 ≤ p) (g : Good (6 * p) b a) :
    (b = 2 ∧ a = 1) ∨ (b = 5 ∧ a = p % 5) := by
  have hb := g.1
  obtain ⟨s, s', hlt, hs, hs', h1, hc, ha, hd⟩ := good_ord g
  obtain ⟨x, hx, ex⟩ := dvd_mul_prime hp hs
  obtain ⟨y, hy, ey⟩ := dvd_mul_prime hp hs'
  have hx6 := Nat.le_of_dvd (by norm_num) hx
  have hy6 := Nat.le_of_dvd (by norm_num) hy
  have no1 : ¬ b ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  rcases ey with ey | ey
  ·
    have : s' = 6 := by
      have : 4 ≤ y := by omega
      interval_cases y <;> first | omega | (norm_num at hy)
    subst this
    have : b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl <;> exact absurd hc (by decide)
  · have hcp : Nat.Coprime p b := Nat.Coprime.coprime_dvd_left ⟨y, by rw [ey, mul_comm]⟩ hc
    have hcy : Nat.Coprime y b := Nat.Coprime.coprime_dvd_left ⟨p, ey⟩ hc
    rcases ex with ex | ex
    · exfalso
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy (by norm_num)
      have : p ≤ y * p := Nat.le_mul_of_pos_left p hy0
      omega
    · have hyx : y < x := by
        rw [ex, ey] at hlt
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hd' : b ∣ x - y := by
        rw [ex, ey, ← Nat.sub_mul] at hd
        exact hcp.symm.dvd_of_dvd_mul_right hd
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy (by norm_num)
      have hx0 : 0 < x := by omega
      have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
      interval_cases y <;> interval_cases x <;> (try (norm_num at hx; done)) <;>
        (try (norm_num at hy; done)) <;> norm_num at hd'
      all_goals first
        | (exfalso; omega)
        | (have := (Nat.dvd_prime Nat.prime_two).1 hd'
           have hb2 : b = 2 := by omega
           subst hb2; left; exact ⟨rfl, by omega⟩)
        | (have := (Nat.dvd_prime Nat.prime_five).1 hd'
           have hb5 : b = 5 := by omega
           subst hb5; right; exact ⟨rfl, by omega⟩)
        | (exfalso; exact no1 (kill hcy (kill hcy hd' (show 4 ∣ 2 * 2 by norm_num))
              (show 2 ∣ 1 * 2 by norm_num)))
        | (exfalso; exact no1 (kill hcy hd' (by norm_num)))
        | skip

lemma four (p b a : ℕ) (hp : p.Prime) (h7 : 11 ≤ p) (g : Good (4 * p) b a) :
    b = 3 ∧ a = p % 3 := by
  have hb := g.1
  obtain ⟨s, s', hlt, hs, hs', h1, hc, ha, hd⟩ := good_ord g
  obtain ⟨x, hx, ex⟩ := dvd_mul_prime hp hs
  obtain ⟨y, hy, ey⟩ := dvd_mul_prime hp hs'
  have hx6 := Nat.le_of_dvd (by norm_num) hx
  have hy6 := Nat.le_of_dvd (by norm_num) hy
  have no1 : ¬ b ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  rcases ey with ey | ey
  · have : s' = 4 := by
      have : 4 ≤ y := by omega
      omega
    subst this
    have : b = 2 := by omega
    subst this
    exact absurd hc (by decide)
  · have hcp : Nat.Coprime p b := Nat.Coprime.coprime_dvd_left ⟨y, by rw [ey, mul_comm]⟩ hc
    have hcy : Nat.Coprime y b := Nat.Coprime.coprime_dvd_left ⟨p, ey⟩ hc
    rcases ex with ex | ex
    · exfalso
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy (by norm_num)
      have : p ≤ y * p := Nat.le_mul_of_pos_left p hy0
      omega
    · have hyx : y < x := by
        rw [ex, ey] at hlt
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hd' : b ∣ x - y := by
        rw [ex, ey, ← Nat.sub_mul] at hd
        exact hcp.symm.dvd_of_dvd_mul_right hd
      have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy (by norm_num)
      have hx0 : 0 < x := by omega
      interval_cases y <;> interval_cases x <;> (try (norm_num at hx; done)) <;>
        (try (norm_num at hy; done)) <;> norm_num at hd'
      all_goals first
        | (exfalso; omega)
        | (have := (Nat.dvd_prime Nat.prime_three).1 hd'
           have hb3 : b = 3 := by omega
           subst hb3; exact ⟨rfl, by omega⟩)
        | (exfalso; exact no1 (kill hcy (kill hcy hd' (show 4 ∣ 2 * 2 by norm_num))
              (show 2 ∣ 1 * 2 by norm_num)))
        | (exfalso; exact no1 (kill hcy hd' (by norm_num)))
        | skip

lemma mk {n b a : ℕ} (s s' : ℕ) (h : 2 ≤ b ∧ s ≠ s' ∧ 2 * b ≤ s ∧ 2 * b ≤ s' ∧
    Nat.Coprime s b ∧ s % b = a ∧ s' % b = a) (hs : s ∣ n) (hs' : s' ∣ n) : Good n b a :=
  ⟨h.1, s, s', h.2.1, hs, hs', h.2.2⟩

lemma w70 : Three 70 := by
  refine ⟨2, 1, 3, 1, 3, 2, mk 5 7 (by decide) (by norm_num) (by norm_num), mk 7 10 (by decide) (by norm_num) (by norm_num), mk 14 35 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w84 : Three 84 := by
  refine ⟨2, 1, 3, 1, 5, 2, mk 7 21 (by decide) (by norm_num) (by norm_num), mk 7 28 (by decide) (by norm_num) (by norm_num), mk 12 42 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w96 : Three 96 := by
  refine ⟨3, 2, 5, 2, 5, 1, mk 8 32 (by decide) (by norm_num) (by norm_num), mk 12 32 (by decide) (by norm_num) (by norm_num), mk 16 96 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w98 : Three 98 := by
  refine ⟨2, 1, 3, 1, 3, 2, mk 7 49 (by decide) (by norm_num) (by norm_num), mk 7 49 (by decide) (by norm_num) (by norm_num), mk 14 98 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w100 : Three 100 := by
  refine ⟨2, 1, 3, 1, 3, 2, mk 5 25 (by decide) (by norm_num) (by norm_num), mk 10 25 (by decide) (by norm_num) (by norm_num), mk 20 50 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w108 : Three 108 := by
  refine ⟨2, 1, 5, 2, 5, 3, mk 9 27 (by decide) (by norm_num) (by norm_num), mk 12 27 (by decide) (by norm_num) (by norm_num), mk 18 108 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w112 : Three 112 := by
  refine ⟨3, 1, 3, 2, 5, 1, mk 7 16 (by decide) (by norm_num) (by norm_num), mk 8 14 (by decide) (by norm_num) (by norm_num), mk 16 56 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w120 : Three 120 := by
  refine ⟨2, 1, 3, 2, 3, 1, mk 5 15 (by decide) (by norm_num) (by norm_num), mk 8 20 (by decide) (by norm_num) (by norm_num), mk 10 40 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w126 : Three 126 := by
  refine ⟨2, 1, 4, 1, 5, 3, mk 7 9 (by decide) (by norm_num) (by norm_num), mk 9 21 (by decide) (by norm_num) (by norm_num), mk 18 63 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w128 : Three 128 := by
  refine ⟨3, 2, 3, 1, 7, 2, mk 8 32 (by decide) (by norm_num) (by norm_num), mk 16 64 (by decide) (by norm_num) (by norm_num), mk 16 128 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w144 : Three 144 := by
  refine ⟨5, 2, 5, 1, 7, 2, mk 12 72 (by decide) (by norm_num) (by norm_num), mk 16 36 (by decide) (by norm_num) (by norm_num), mk 16 72 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w150 : Three 150 := by
  refine ⟨2, 1, 3, 1, 4, 3, mk 5 15 (by decide) (by norm_num) (by norm_num), mk 10 25 (by decide) (by norm_num) (by norm_num), mk 15 75 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w160 : Three 160 := by
  refine ⟨3, 2, 3, 1, 7, 6, mk 8 20 (by decide) (by norm_num) (by norm_num), mk 10 16 (by decide) (by norm_num) (by norm_num), mk 20 160 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w162 : Three 162 := by
  refine ⟨2, 1, 4, 1, 7, 4, mk 9 27 (by decide) (by norm_num) (by norm_num), mk 9 81 (by decide) (by norm_num) (by norm_num), mk 18 81 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w180 : Three 180 := by
  refine ⟨2, 1, 4, 1, 7, 1, mk 5 9 (by decide) (by norm_num) (by norm_num), mk 9 45 (by decide) (by norm_num) (by norm_num), mk 15 36 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w250 : Three 250 := by
  refine ⟨2, 1, 3, 1, 4, 1, mk 5 25 (by decide) (by norm_num) (by norm_num), mk 10 25 (by decide) (by norm_num) (by norm_num), mk 25 125 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma w270 : Three 270 := by
  refine ⟨2, 1, 4, 1, 4, 3, mk 5 9 (by decide) (by norm_num) (by norm_num), mk 9 45 (by decide) (by norm_num) (by norm_num), mk 15 27 (by decide) (by norm_num) (by norm_num), by decide, by decide, by decide⟩

lemma small : ∀ x ∈ Nat.divisors 64, ∀ y ∈ Nat.divisors 27, ∀ z ∈ Nat.divisors 25,
    ∀ u ∈ Nat.divisors 7, 2 ∣ x * y * z * u → 106 ≤ x * y * z * u →
    ∃ w ∈ [70,84,96,98,100,108,112,120,126,128,144,150,160,162,180,250,270],
      w ∣ x * y * z * u := by
  decide +kernel

lemma smooth (n : ℕ) (h2 : 2 ∣ n) (h : 106 ≤ n) (hp : ∀ q, q.Prime → q ∣ n → q < 11) :
    Three n := by
  have W : (∃ w ∈ [70,84,96,98,100,108,112,120,126,128,144,150,160,162,180,250,270], w ∣ n) →
      Three n := by
    rintro ⟨w, hw, hd⟩
    refine Three.mono hd ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact w70
    · exact w84
    · exact w96
    · exact w98
    · exact w100
    · exact w108
    · exact w112
    · exact w120
    · exact w126
    · exact w128
    · exact w144
    · exact w150
    · exact w160
    · exact w162
    · exact w180
    · exact w250
    · exact w270
  apply W
  by_cases c1 : 128 ∣ n
  · exact ⟨128, by simp, c1⟩
  by_cases c2 : 162 ∣ n
  · exact ⟨162, by simp, c2⟩
  by_cases c3 : 250 ∣ n
  · exact ⟨250, by simp, c3⟩
  by_cases c4 : 98 ∣ n
  · exact ⟨98, by simp, c4⟩
  have hM : n ∣ 64 * 27 * 25 * 7 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q e hq hd
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; simp
    have hqn : q ∣ n := (dvd_pow_self q he.ne').trans hd
    have hq11 := hp q hq hqn
    have bound : ∀ E, ¬ q ^ E ∣ n → e ≤ E := by
      intro E hE
      by_contra hc
      exact hE ((pow_dvd_pow q (by omega)).trans hd)
    have fin : ∀ E, e ≤ E → q ^ E ∣ 64 * 27 * 25 * 7 → q ^ e ∣ 64 * 27 * 25 * 7 :=
      fun E h1 h2 => (pow_dvd_pow q h1).trans h2
    have h2q := hq.two_le
    interval_cases q
    · refine fin 6 ?_ (by norm_num)
      by_contra hc
      exact c1 ((pow_dvd_pow 2 (show 7 ≤ e by omega)).trans hd)
    · refine fin 3 ?_ (by norm_num)
      by_contra hc
      have h81 : 81 ∣ n := (pow_dvd_pow 3 (show 4 ≤ e by omega)).trans hd
      exact c2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 81 by decide) h2 h81)
    · norm_num at hq
    · refine fin 2 ?_ (by norm_num)
      by_contra hc
      have h125 : 125 ∣ n := (pow_dvd_pow 5 (show 3 ≤ e by omega)).trans hd
      exact c3 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 125 by decide) h2 h125)
    · norm_num at hq
    · refine fin 1 ?_ (by norm_num)
      by_contra hc
      have h49 : 49 ∣ n := (pow_dvd_pow 7 (show 2 ≤ e by omega)).trans hd
      exact c4 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 49 by decide) h2 h49)
    all_goals norm_num at hq
  obtain ⟨a, u, ha, hu, e1⟩ := Nat.dvd_mul.1 hM
  obtain ⟨b, z, hb, hz, e2⟩ := Nat.dvd_mul.1 ha
  obtain ⟨x, y, hx, hy, e3⟩ := Nat.dvd_mul.1 hb
  have en : x * y * z * u = n := by rw [e3, e2, e1]
  have := small x (Nat.mem_divisors.2 ⟨hx, by norm_num⟩) y (Nat.mem_divisors.2 ⟨hy, by norm_num⟩)
    z (Nat.mem_divisors.2 ⟨hz, by norm_num⟩) u (Nat.mem_divisors.2 ⟨hu, by norm_num⟩)
  rw [en] at this
  exact this h2 h

lemma big (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h11 : 11 ≤ p) (h5 : 5 ≤ q) (hqp : q ≤ p) :
    Three (2 * p * q) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have dp : p ∣ 2 * p * q := ⟨2 * q, by ring⟩
  have dpq : p * q ∣ 2 * p * q := ⟨2, by ring⟩
  have d2p : 2 * p ∣ 2 * p * q := ⟨q, rfl⟩
  have hpq : 5 * p ≤ p * q := by rw [mul_comm p q]; exact Nat.mul_le_mul_right p h5
  have cop : ∀ b, 0 < b → b < p → Nat.Coprime p b := fun b h0 h =>
    (Nat.coprime_of_lt_prime h0.ne' h hp)
  have g1 : Good (2 * p * q) 2 1 := by
    refine mk p (p * q) ⟨le_rfl, by omega, by omega, by omega, cop 2 (by omega) (by omega),
      by omega, ?_⟩ dp dpq
    rw [Nat.mul_mod, hpodd, hqodd]
  have g2 : ∃ b, (b = 4 ∧ q = 5 ∨ 2 * b + 1 = q ∧ 7 ≤ q) ∧ Good (2 * p * q) b (p % b) := by
    have mod : ∀ b c, q = b * c + 1 → (p * q) % b = p % b := by
      intro b c e
      have : p * q = p + b * (c * p) := by rw [e]; ring
      rw [this, Nat.add_mul_mod_self_left]
    by_cases h : q = 5
    · refine ⟨4, Or.inl ⟨rfl, h⟩, mk p (p * q) ⟨by omega, by omega, by omega, by omega,
        cop 4 (by omega) (by omega), rfl, mod 4 1 (by omega)⟩ dp dpq⟩
    · have : q ≠ 6 := by omega
      have h7 : 7 ≤ q := by omega
      refine ⟨q / 2, Or.inr ⟨by omega, h7⟩, mk p (p * q) ⟨by omega, by omega, by omega, by omega,
        cop (q/2) (by omega) (by omega), rfl, mod (q/2) 2 (by omega)⟩ dp dpq⟩
  have g3 : Good (2 * p * q) (q - 2) ((2 * p) % (q - 2)) := by
    have c2 : Nat.Coprime 2 (q - 2) :=
      Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))
    refine mk (2 * p) (p * q) ⟨by omega, by omega, by omega, by omega,
      Nat.Coprime.mul_left c2 (cop (q - 2) (by omega) (by omega)), rfl, ?_⟩ d2p dpq
    have : p * q = 2 * p + (q - 2) * p := by
      obtain ⟨c, hc⟩ : ∃ c, q = c + 2 := ⟨q - 2, by omega⟩
      subst hc
      rw [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_mod_self_left]
  obtain ⟨b, hb, g2⟩ := g2
  exact ⟨2, 1, b, _, q - 2, _, g1, g2, g3, by omega, by omega, by omega⟩

lemma g3a (p n : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (m s' : ℕ) (b : ℕ) (hb : 2 ≤ b)
    (hbp : 2 * b ≤ p) (e : s' = p + b * m) (hm : 0 < m) (d1 : p ∣ n) (d2 : s' ∣ n) :
    Good n b (p % b) := by
  have : 0 < b * m := Nat.mul_pos (by omega) hm
  refine mk p s' ⟨hb, by omega, hbp, by omega, Nat.coprime_of_lt_prime (by omega) (by omega) hp,
    rfl, ?_⟩ d1 d2
  rw [e, Nat.add_mul_mod_self_left]

lemma t12 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : Three (12 * p) := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have d1 : p ∣ 12 * p := dvd_mul_left _ _
  have g1 := g3a p (12 * p) hp h11 p (3 * p) 2 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  have g2 := g3a p (12 * p) hp h11 p (4 * p) 3 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  have g3 := g3a p (12 * p) hp h11 p (6 * p) 5 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  exact ⟨_, _, _, _, _, _, g1, g2, g3, by omega, by omega, by omega⟩

lemma t18 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : Three (18 * p) := by
  have d1 : p ∣ 18 * p := dvd_mul_left _ _
  have g1 := g3a p (18 * p) hp h11 p (3 * p) 2 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  have g2 := g3a p (18 * p) hp h11 (2 * p) (9 * p) 4 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  have g3 := g3a p (18 * p) hp h11 p (6 * p) 5 (by omega) (by omega) (by ring) (by omega) d1
    (Nat.mul_dvd_mul_right (by norm_num) p)
  exact ⟨_, _, _, _, _, _, g1, g2, g3, by omega, by omega, by omega⟩

lemma g8 (p n : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (d : 8 * p ∣ n) :
    Good n 3 (p % 3) ∧ Good n 3 ((2 * p) % 3) ∧ p % 3 ≠ (2 * p) % 3 := by
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have c3 : Nat.Coprime p 3 := Nat.coprime_of_lt_prime (by omega) (by omega) hp
  have dv : ∀ c, c ∣ 8 → c * p ∣ n := fun c h => (Nat.mul_dvd_mul_right h p).trans d
  refine ⟨?_, ?_, by omega⟩
  · exact mk p (4 * p) ⟨by omega, by omega, by omega, by omega, c3, rfl, by omega⟩
      ((dvd_mul_left p 8).trans d) (dv 4 (by norm_num))
  · exact mk (2 * p) (8 * p) ⟨by omega, by omega, by omega, by omega,
      Nat.Coprime.mul_left (by decide) c3, rfl, by omega⟩ (dv 2 (by norm_num)) d

lemma t16 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : Three (16 * p) := by
  obtain ⟨g1, g2, h⟩ := g8 p (16 * p) hp h11 (Nat.mul_dvd_mul_right (by norm_num) p)
  have g3 := g3a p (16 * p) hp h11 (3 * p) (16 * p) 5 (by omega) (by omega) (by ring) (by omega)
    (dvd_mul_left _ _) dvd_rfl
  exact ⟨_, _, _, _, _, _, g1, g2, g3, by omega, by omega, by omega⟩

lemma t8 (p : ℕ) (hp : p.Prime) (h14 : 14 ≤ p) : Three (8 * p) := by
  obtain ⟨g1, g2, h⟩ := g8 p (8 * p) hp (by omega) dvd_rfl
  have g3 := g3a p (8 * p) hp (by omega) p (8 * p) 7 (by omega) (by omega) (by ring) (by omega)
    (dvd_mul_left _ _) dvd_rfl
  exact ⟨_, _, _, _, _, _, g1, g2, g3, by omega, by omega, by omega⟩

lemma backward (p : ℕ) (hp : p.Prime) (h7 : 7 < p) : InSeq (3 * p) := by
  have h11 : 11 ≤ p := by
    by_contra h
    interval_cases p <;> norm_num at hp
  change (R (3 * p)).card = 3
  have en : 2 * (3 * p) = 6 * p := by ring
  have d1 : p ∣ 6 * p := dvd_mul_left _ _
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have g1 : Good (6 * p) 2 1 := by
    have := g3a p (6 * p) hp h11 p (3 * p) 2 (by omega) (by omega) (by ring) (by omega) d1
      (Nat.mul_dvd_mul_right (by norm_num) p)
    rwa [hpodd] at this
  have g2 := g3a p (6 * p) hp h11 p (6 * p) 5 (by omega) (by omega) (by ring) (by omega) d1 dvd_rfl
  have : R (3 * p) = {0, ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ), ((p % 5 : ℕ) : ℚ) / ((5 : ℕ) : ℚ)} := by
    apply Finset.Subset.antisymm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : v = 0
      · exact Or.inl h0
      obtain ⟨b, a, e, g⟩ := rep _ v hv h0
      rw [en] at g
      rcases six p b a hp h11 g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact zero_mem _ (by omega)
      · exact good_mem _ _ _ (by omega) (en ▸ g1)
      · exact good_mem _ _ _ (by omega) (en ▸ g2)
  rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using frac_ne g1 g2 (by omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(frac_pos g1).symm, (frac_pos g2).symm⟩

lemma forward (k : ℕ) (hk : 53 ≤ k) (hs : InSeq k) : ∃ p, p.Prime ∧ 7 < p ∧ k = 3 * p := by
  have T : ¬ Three (2 * k) := fun h => three_not k (by omega) h hs
  by_cases hsm : ∀ q, q.Prime → q ∣ 2 * k → q < 11
  · exact absurd (smooth (2 * k) (dvd_mul_right _ _) (by omega) hsm) T
  push Not at hsm
  obtain ⟨q0, hq0, hd0, h0⟩ := hsm
  have hne : (2 * k).primeFactors.Nonempty :=
    ⟨q0, Nat.mem_primeFactors.2 ⟨hq0, hd0, by omega⟩⟩
  set p := (2 * k).primeFactors.max' hne with hpdef
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.1 ((2 * k).primeFactors.max'_mem hne)
  rw [← hpdef] at hp hpd
  have hmax : ∀ q, q.Prime → q ∣ 2 * k → q ≤ p := fun q h1 h2 =>
    Finset.le_max' _ _ (Nat.mem_primeFactors.2 ⟨h1, h2, by omega⟩)
  have h11 : 11 ≤ p := h0.trans (hmax q0 hq0 hd0)
  have h2p : 2 * p ∣ 2 * k :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)) (dvd_mul_right _ _) hpd
  have noq : ∀ q, q.Prime → 5 ≤ q → ¬ 2 * p * q ∣ 2 * k := fun q h1 h5 h =>
    T ((big p q hp h1 h11 h5 (hmax q h1 ((dvd_mul_left q (2 * p)).trans h))).mono h)
  obtain ⟨r, hr⟩ := h2p
  by_cases h3 : 3 ∣ 2 * k
  · have h3r : 3 ∣ r := by
      rw [hr] at h3
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
        · omega
        · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
          omega
      · exact h
    obtain ⟨t, ht⟩ := h3r
    have e6 : 2 * k = 6 * p * t := by rw [hr, ht]; ring
    by_cases ht1 : t = 1
    · rw [ht1] at e6
      exact ⟨p, hp, by omega, by omega⟩
    exfalso
    obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
    have d : 6 * p * q ∣ 2 * k := by rw [e6]; exact Nat.mul_dvd_mul_left _ hqt
    by_cases q2 : q = 2
    · subst q2
      exact T ((t12 p hp h11).mono (by
        have : 6 * p * 2 = 12 * p := by ring
        rwa [this] at d))
    by_cases q3 : q = 3
    · subst q3
      exact T ((t18 p hp h11).mono (by
        have : 6 * p * 3 = 18 * p := by ring
        rwa [this] at d))
    have q4 : q ≠ 4 := by
      rintro rfl; norm_num at hq
    have := hq.two_le
    refine noq q hq (by omega) (dvd_trans ⟨3, by ring⟩ d)
  · exfalso
    have only2 : ∀ q, q.Prime → q ∣ r → q = 2 := by
      intro q hq hqr
      by_contra q2
      have d : 2 * p * q ∣ 2 * k := by rw [hr]; exact Nat.mul_dvd_mul_left _ hqr
      have q3 : q ≠ 3 := by
        rintro rfl
        exact h3 ((dvd_mul_left 3 (2 * p)).trans d)
      have q4 : q ≠ 4 := by
        rintro rfl; norm_num at hq
      have := hq.two_le
      exact noq q hq (by omega) d
    have hr0 : r ≠ 0 := by
      rintro rfl; omega
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hr0 (fun {d} hd hdr => only2 d hd hdr)
    set e := r.primeFactorsList.length
    by_cases he : 3 ≤ e
    · have : 8 ∣ r := by rw [hpow]; exact pow_dvd_pow 2 he
      exact T ((t16 p hp h11).mono (by
        rw [hr]
        have : 2 * p * 8 ∣ 2 * p * r := Nat.mul_dvd_mul_left _ this
        have e16 : 2 * p * 8 = 16 * p := by ring
        rwa [e16] at this))
    by_cases he2 : e = 2
    · rw [he2] at hpow
      have e8 : 2 * k = 8 * p := by rw [hr, hpow]; ring
      exact T (e8 ▸ t8 p hp (by omega))
    have hr4 : 2 * k ∣ 4 * p := by
      have : r ∣ 2 := by
        rw [hpow]
        exact (pow_dvd_pow 2 (show e ≤ 1 by omega)).trans (by norm_num)
      rw [hr]
      have h := Nat.mul_dvd_mul_left (2 * p) this
      have e4 : 2 * p * 2 = 4 * p := by ring
      rwa [e4] at h
    have sub : R k ⊆ {0, ((p % 3 : ℕ) : ℚ) / ((3 : ℕ) : ℚ)} := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : v = 0
      · exact Or.inl h0
      obtain ⟨b, a, ev, g⟩ := rep _ v hv h0
      obtain ⟨rfl, rfl⟩ := four p b a hp h11 (g.mono hr4)
      exact Or.inr ev
    have c := (Finset.card_le_card sub).trans Finset.card_le_two
    change (R k).card = 3 at hs
    omega

end Bdr390100

public theorem solution : type_of% @_root_.OeisA390100.inSeq_iff := by
  intro k hk
  constructor
  · exact Bdr390100.forward k hk
  · rintro ⟨p, hp, h7, rfl⟩
    exact Bdr390100.backward p hp h7
