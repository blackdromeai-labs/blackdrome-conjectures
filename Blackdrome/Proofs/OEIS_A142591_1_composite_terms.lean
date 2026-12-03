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
import Blackdrome.Statements.OEIS_A142591_1

private lemma small_divisor_bound {n t d : ℕ}
    (h1 : t ∣ n + 1) (hd : d ∣ n) (hd2 : 2 ≤ d)
    (ht : t ∣ d + n / d) : t ≤ d * d - 1 := by
  have hm : t ∣ d * d + n := by
    have hh := dvd_mul_of_dvd_right ht d
    simpa only [Nat.mul_add, Nat.mul_div_cancel' hd] using hh
  have hs := Nat.dvd_sub hm h1
  have he : d * d + n - (n + 1) = d * d - 1 := by omega
  rw [he] at hs
  have hfour : 4 ≤ d * d := by nlinarith
  exact Nat.le_of_dvd (by omega) hs

private lemma prime_of_middle {n t m : ℕ} (hn : 0 < n)
    (h1 : t ∣ n + 1)
    (hD : ∀ d, d ∣ n → d * d ≤ n → t ∣ d + n / d)
    (hm : m ∣ n) (hm2 : 2 ≤ m) (hmt : m < t) : m.Prime := by
  by_contra hc
  have hd2 := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hsq : m.minFac * m.minFac ≤ m := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hd := (Nat.minFac_dvd m).trans hm
  have hmn := Nat.le_of_dvd hn hm
  have hb := small_divisor_bound h1 hd hd2 (hD _ hd (hsq.trans hmn))
  omega

private lemma forward (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (h : OeisA142591.P n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q ∧ (p + q) ∣ (p * q + 1) := by
  let D := n.divisors.filter (fun d => d * d ≤ n)
  let j := D.sup id
  have hmem (d : ℕ) : d ∈ D ↔ d ∣ n ∧ d * d ≤ n := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    have : n ≠ 0 := by omega
    tauto
  have hOne : 1 ∈ D := (hmem 1).mpr ⟨one_dvd n, by omega⟩
  have hjmem : j ∈ D := by
    have hs := Finset.sup_mem_of_nonempty (f := id) ⟨1, hOne⟩
    simpa only [Set.image_id, Finset.mem_coe] using hs
  obtain ⟨hjd, hjsq⟩ := (hmem j).mp hjmem
  have hmin : n.minFac ∈ D := (hmem _).mpr ⟨Nat.minFac_dvd n, by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hc⟩
  have hj2 : 2 ≤ j := le_trans (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    (Finset.le_sup (f := id) hmin)
  have hprod : j * (n / j) = n := Nat.mul_div_cancel' hjd
  have hq2 : 2 ≤ n / j := by nlinarith
  have ht1 : j + n / j ∣ n + 1 := by
    have hh := h 1 hOne
    simpa only [Nat.div_one, add_comm] using hh
  have hD : ∀ d, d ∣ n → d * d ≤ n → j + n / j ∣ d + n / d := by
    intro d hd hs
    exact h d ((hmem d).mpr ⟨hd, hs⟩)
  have hp := prime_of_middle (by omega : 0 < n) ht1 hD hjd hj2 (by omega)
  have hq := prime_of_middle (by omega : 0 < n) ht1 hD
    (Nat.div_dvd_of_dvd hjd) hq2 (by omega)
  exact ⟨j, n / j, hp, hq, hprod.symm, by simpa only [hprod] using ht1⟩

private lemma reverse_ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (ht : p + q ∣ p * q + 1) : OeisA142591.P (p * q) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hn : p * q ≠ 0 := by positivity
  have hD : ((p * q).divisors.filter (fun d => d * d ≤ p * q)) = {1, p} := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hkd, _⟩, hksq⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hkd
      rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).mp hb with rfl | rfl
      · simp
      · right
        simp only [one_mul] at *
        nlinarith
      · simp
      · exfalso
        have hsmall : a * b ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hksq) (by positivity)
        nlinarith
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, hn⟩, by nlinarith⟩
      · exact ⟨⟨dvd_mul_right _ _, hn⟩, by nlinarith⟩
  unfold OeisA142591.P
  rw [hD]
  dsimp only
  have hs : ({1, p} : Finset ℕ).sup id = p := by simp; omega
  rw [hs]
  intro k hk
  have hdiv : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
  rw [hdiv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · simpa only [Nat.div_one, add_comm] using ht
  · rw [hdiv]

theorem solution : type_of% @_root_.OeisA142591.composite_terms := by
  intro n hn hc
  constructor
  · exact forward n hn hc
  · rintro ⟨p, q, hp, hq, rfl, ht⟩
    rcases le_total p q with h | h
    · exact reverse_ordered p q hp hq h ht
    · rw [mul_comm]
      apply reverse_ordered q p hq hp h
      simpa only [add_comm, mul_comm] using ht
