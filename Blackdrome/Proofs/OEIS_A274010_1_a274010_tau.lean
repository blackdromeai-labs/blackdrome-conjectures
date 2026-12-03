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
import Blackdrome.Statements.OEIS_A274010_1

lemma a274010_key (n d : ℕ) (hd : 1 ≤ d) :
    d ∣ n * d / (d + 1) ↔ (d + 1) ∣ n ∨ (d + 1) ∣ (n - 1) ∧ 1 ≤ n := by
  have hpos : 0 < d + 1 := by omega
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < d + 1 ∧ n = (d + 1) * q + r :=
    ⟨n / (d+1), n % (d+1), Nat.mod_lt _ hpos, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have : (d + 1) * q * d / (d + 1) = q * d := by
      rw [show (d + 1) * q * d = (d + 1) * (q * d) by ring]
      exact Nat.mul_div_cancel_left _ hpos
    simp [this]
  · have h1 : ((d + 1) * q + r) * d / (d + 1) = q * d + (r - 1) := by
      apply Nat.div_eq_of_lt_le
      · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
    rw [h1]
    have e1 : ¬ (d + 1) ∣ ((d + 1) * q + r) := by
      intro h
      have := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
      exact absurd (Nat.le_of_dvd hr0 this) (by omega)
    simp only [e1, false_or]
    constructor
    · intro h
      have : d ∣ r - 1 := (Nat.dvd_add_right (dvd_mul_left _ _)).mp h
      have : r - 1 = 0 := by
        rcases Nat.eq_zero_or_pos (r-1) with h0 | h0
        · exact h0
        · have := Nat.le_of_dvd h0 this; omega
      have hr1 : r = 1 := by omega
      subst hr1
      refine ⟨?_, by nlinarith⟩
      simp
    · rintro ⟨h, -⟩
      have h2 : (d + 1) ∣ r - 1 := by
        have : (d+1) * q + r - 1 = (d+1) * q + (r - 1) := by omega
        rw [this] at h
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
      have : r - 1 = 0 := by
        rcases Nat.eq_zero_or_pos (r-1) with h0 | h0
        · exact h0
        · have := Nat.le_of_dvd h0 h2; omega
      rw [this]; simp

theorem solution : type_of% @_root_.OeisA274010.a274010_tau := by
  intro n hn
  unfold OeisA274010.a
  have hset : (Finset.Icc 2 n).filter (fun m => (m - 1) ∣ n * (m - 1) / m) =
      (n.divisors.erase 1) ∪ ((n-1).divisors.erase 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h2, hn'⟩, h⟩
      obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      have := (a274010_key n d (by omega)).mp (by simpa using h)
      rcases this with h | ⟨h, _⟩
      · exact Or.inl ⟨by omega, h, by omega⟩
      · exact Or.inr ⟨by omega, h, by omega⟩
    · intro h
      rcases h with ⟨h1, h, _⟩ | ⟨h1, h, _⟩
      · have := Nat.le_of_dvd (by omega) h
        have hm : 1 ≤ m := Nat.pos_of_dvd_of_pos h (by omega)
        refine ⟨⟨by omega, this⟩, ?_⟩
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
        simpa using (a274010_key n d (by omega)).mpr (Or.inl h)
      · have := Nat.le_of_dvd (by omega) h
        have hm : 1 ≤ m := Nat.pos_of_dvd_of_pos h (by omega)
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
        simpa using (a274010_key n d (by omega)).mpr (Or.inr ⟨h, by omega⟩)
  rw [hset, Finset.card_union_of_disjoint]
  · rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega)]
    have h1 : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, by simp; omega⟩
    have h2 : 0 < (n-1).divisors.card := Finset.card_pos.mpr ⟨1, by simp; omega⟩
    omega
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_erase, Nat.mem_divisors] at hm1 hm2
    have h1 := hm1.2.1
    have h2 := hm2.2.1
    have : m ∣ 1 := by
      have : n - (n - 1) = 1 := by omega
      rw [← this]; exact Nat.dvd_sub h1 h2
    exact hm1.1 (Nat.dvd_one.mp this)
