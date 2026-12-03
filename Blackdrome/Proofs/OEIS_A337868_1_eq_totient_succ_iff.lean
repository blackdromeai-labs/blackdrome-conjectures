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
import Blackdrome.Statements.OEIS_A337868_1

namespace BdrA337868

open Finset

def S (n : ℕ) : Finset ℕ :=
  ((Finset.range n) ×ˢ (Finset.Icc 2 n)).image (fun xr : ℕ × ℕ => xr.1 ^ xr.2 % n)

def T (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun y => y = 0 ∨ Nat.Coprime n y)

lemma coprime_mod_iff (n y : ℕ) : Nat.Coprime n (y % n) ↔ Nat.Coprime n y := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

lemma card_T (n : ℕ) (hn : 1 < n) : (T n).card = Nat.totient n + 1 := by
  have h : T n = insert 0 ((Finset.range n).filter (Nat.Coprime n)) := by
    ext y
    simp only [T, mem_filter, mem_range, mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · left; exact h2
      · right; exact ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · subst h; exact ⟨by omega, Or.inl rfl⟩
      · exact ⟨h1, Or.inr h2⟩
  rw [h, card_insert_of_notMem, Nat.totient]
  simp only [mem_filter, mem_range, not_and]
  intro _ h
  rw [Nat.coprime_zero_right] at h
  omega

lemma T_sub_S (n : ℕ) (hn : 1 < n) : T n ⊆ S n := by
  intro y hy
  simp only [T, mem_filter, mem_range] at hy
  simp only [S, mem_image, mem_product, mem_range, mem_Icc, Prod.exists]
  obtain ⟨hyn, h | h⟩ := hy
  · subst h
    exact ⟨0, 2, ⟨by omega, le_refl _, by omega⟩, by simp⟩
  · refine ⟨y, Nat.totient n + 1, ⟨hyn, ?_, ?_⟩, ?_⟩
    · have := Nat.totient_pos.2 (by omega : 0 < n); omega
    · have := Nat.totient_lt n hn; omega
    · have h1 : y ^ Nat.totient n ≡ 1 [MOD n] := Nat.ModEq.pow_totient h.symm
      have h2 : y ^ (Nat.totient n + 1) ≡ y [MOD n] := by
        rw [pow_succ]
        simpa using h1.mul_right y
      rw [h2]
      exact Nat.mod_eq_of_lt hyn

lemma a_eq_iff (n : ℕ) (hn : 1 < n) :
    OeisA337868.a n = Nat.totient n + 1 ↔ S n ⊆ T n := by
  have ha : OeisA337868.a n = (S n).card := rfl
  rw [ha, ← card_T n hn]
  constructor
  · intro h
    have := Finset.eq_of_subset_of_card_le (T_sub_S n hn) (le_of_eq h)
    rw [this]
  · intro h
    rw [Finset.Subset.antisymm h (T_sub_S n hn)]

lemma S_sub_T_iff (n : ℕ) :
    S n ⊆ T n ↔ ∀ x < n, ∀ r, 2 ≤ r → r ≤ n → x ^ r % n = 0 ∨ Nat.Coprime n (x ^ r) := by
  constructor
  · intro h x hx r hr1 hr2
    have : x ^ r % n ∈ T n := h (by
      simp only [S, mem_image, mem_product, mem_range, mem_Icc, Prod.exists]
      exact ⟨x, r, ⟨hx, hr1, hr2⟩, rfl⟩)
    simp only [T, mem_filter] at this
    rcases this.2 with h | h
    · left; exact h
    · right; exact (coprime_mod_iff n _).1 h
  · intro h y hy
    simp only [S, mem_image, mem_product, mem_range, mem_Icc, Prod.exists] at hy
    obtain ⟨x, r, ⟨hx, hr1, hr2⟩, rfl⟩ := hy
    simp only [T, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rcases h x hx r hr1 hr2 with h | h
    · left; exact h
    · right; exact (coprime_mod_iff n _).2 h

lemma backward (n : ℕ) (h : n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) :
    ∀ x < n, ∀ r, 2 ≤ r → r ≤ n → x ^ r % n = 0 ∨ Nat.Coprime n (x ^ r) := by
  intro x hx r hr1 hr2
  rcases h with hp | ⟨p, hp, rfl⟩
  · by_cases hd : n ∣ x
    · left
      exact Nat.mod_eq_zero_of_dvd (dvd_trans hd (dvd_pow_self x (by omega)))
    · right
      exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)
  · by_cases hd : p ∣ x
    · left
      apply Nat.mod_eq_zero_of_dvd
      have : p ^ 2 ∣ x ^ 2 := pow_dvd_pow_of_dvd hd 2
      exact dvd_trans this (pow_dvd_pow x hr1)
    · right
      exact Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)

lemma forward (n : ℕ) (hn : 1 < n) (h1 : ¬ n.Prime) (h2 : ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) :
    ∃ x < n, x ^ 2 % n ≠ 0 ∧ ¬ Nat.Coprime n (x ^ 2) := by
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.one_lt.ne'
  have he : e ≠ 0 := by
    rintro rfl
    simp at hnm
    exact hpm (hnm ▸ hpn)
  have hp1 : 1 < p := hp.one_lt
  have hpe : 1 < p ^ e := Nat.one_lt_pow he hp1
  by_cases hm : m = 1
  · subst hm
    simp only [mul_one] at hnm
    have he3 : 3 ≤ e := by
      rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with h | h | h
      · subst h; simp at hnm; exact absurd (hnm ▸ hp) h1
      · subst h; exact absurd ⟨p, hp, hnm⟩ h2
      · exact h
    have hlt2 : p ^ 2 < p ^ e := Nat.pow_lt_pow_right hp1 (by omega)
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hnm]
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ e := Nat.pow_lt_pow_right hp1 (by omega)
    · rw [hnm, Nat.mod_eq_of_lt hlt2]
      positivity
    · intro hc
      have := Nat.Coprime.coprime_dvd_left (dvd_pow_self p he) (hnm ▸ hc)
      have := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by norm_num : (2:ℕ) ≠ 0)) this
      rw [Nat.coprime_self] at this
      omega
  · have hm0 : m ≠ 0 := by rintro rfl; simp at hnm; omega
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [hnm]
      have : 1 * m < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe (by omega)
      omega
    · intro hc
      have hd : n ∣ m ^ 2 := Nat.dvd_of_mod_eq_zero hc
      have : p ∣ m ^ 2 := dvd_trans hpn hd
      exact hpm (hp.dvd_of_dvd_pow this)
    · intro hc
      have hmn : m ∣ n := ⟨p ^ e, by rw [hnm, mul_comm]⟩
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hmn hc) (dvd_pow_self m two_ne_zero)
      exact hm this

end BdrA337868

open BdrA337868 in
theorem solution : type_of% @_root_.OeisA337868.eq_totient_succ_iff := by
  intro n hn
  rw [a_eq_iff n hn, S_sub_T_iff n]
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨x, hx, h3, h4⟩ := forward n hn hc.1 hc.2
    rcases h x hx 2 le_rfl (by omega) with h5 | h5
    · exact h3 h5
    · exact h4 h5
  · exact backward n
