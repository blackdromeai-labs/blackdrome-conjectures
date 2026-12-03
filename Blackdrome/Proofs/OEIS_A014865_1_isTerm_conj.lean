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
import Blackdrome.Statements.OEIS_A014865_1

namespace BdrA014865

open OeisA014865

theorem closed (k : ℕ) : 196 * s k + 14 * k + 15 = 15 ^ (k + 1) := by
  induction k with
  | zero => simp [s]
  | succ n ih => rw [s, pow_succ, ← ih]; ring

theorem two_pow_dvd (v : ℕ) (hv : 1 ≤ v) : (2 : ℤ) ^ (v + 4) ∣ 15 ^ (2 ^ v) - 1 := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : (15 : ℤ) ^ (2 ^ n) = 1 + 2 ^ (n + 4) * t := by linarith
    refine ⟨t + 2 ^ (n + 3) * t ^ 2, ?_⟩
    rw [pow_succ 2 n, pow_mul, h1]
    ring

theorem odd_of_isTerm (k : ℕ) (hk : IsTerm k) : Odd k := by
  obtain ⟨hk0, hdvd⟩ := hk
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  rcases Nat.eq_zero_or_pos v with h0 | hv
  · subst h0; simpa using hm
  exfalso
  have hc : (196 : ℤ) * s (2 ^ v * m) + 14 * (2 ^ v * m : ℕ) + 15 = 15 ^ (2 ^ v * m + 1) := by
    exact_mod_cast closed (2 ^ v * m)
  have h1 : (2 : ℤ) ^ (v + 4) ∣ 15 ^ (2 ^ v * m) - 1 := by
    have := two_pow_dvd v hv
    refine this.trans ?_
    have := sub_dvd_pow_sub_pow ((15 : ℤ) ^ (2 ^ v)) 1 m
    simpa [← pow_mul] using this
  have h2 : (2 : ℤ) ^ v ∣ (s (2 ^ v * m) : ℤ) := by
    have : (2 ^ v : ℕ) ∣ s (2 ^ v * m) := (Dvd.intro m rfl).trans hdvd
    exact_mod_cast Int.natCast_dvd_natCast.mpr this
  have h3 : (2 : ℤ) ^ (v + 2) ∣ 196 * (s (2 ^ v * m) : ℤ) := by
    have : (2 : ℤ) ^ (v + 2) = 2 ^ v * 4 := by ring
    rw [this]
    have h196 : (196 : ℤ) * s (2 ^ v * m) = s (2 ^ v * m) * 4 * 49 := by ring
    rw [h196]
    exact Dvd.dvd.mul_right (mul_dvd_mul h2 (dvd_refl 4)) 49
  have h4 : (2 : ℤ) ^ (v + 2) ∣ 15 * (15 ^ (2 ^ v * m) - 1) := by
    have : (2 : ℤ) ^ (v + 2) ∣ 2 ^ (v + 4) := pow_dvd_pow 2 (by omega)
    exact Dvd.dvd.mul_left (this.trans h1) 15
  have h5 : (14 : ℤ) * (2 ^ v * m : ℕ) = 15 * (15 ^ (2 ^ v * m) - 1) - 196 * s (2 ^ v * m) := by
    rw [pow_succ] at hc; linarith
  have h6 : (2 : ℤ) ^ (v + 2) ∣ (2 ^ (v + 1)) * (7 * m) := by
    have : (2 : ℤ) ^ (v + 1) * (7 * m) = 14 * (2 ^ v * m : ℕ) := by push_cast; ring
    rw [this, h5]
    exact dvd_sub h4 h3
  rw [pow_succ 2 (v + 1)] at h6
  have h7 : (2 : ℤ) ∣ 7 * m := (mul_dvd_mul_iff_left (by positivity)).mp h6
  have h8 : (2 : ℤ) ∣ (m : ℤ) := by
    rcases (Int.prime_two.dvd_or_dvd h7) with h | h
    · norm_num at h
    · exact h
  have : 2 ∣ m := by exact_mod_cast h8
  obtain ⟨r, hr⟩ := hm
  omega

theorem minFac_mem (k : ℕ) (hk : IsTerm k) (hk1 : 1 < k) :
    k.minFac = 3 ∨ k.minFac = 5 ∨ k.minFac = 7 := by
  have hodd := odd_of_isTerm k hk
  obtain ⟨hk0, hdvd⟩ := hk
  obtain ⟨p, hpdef⟩ : ∃ p, p = k.minFac := ⟨_, rfl⟩
  rw [← hpdef]
  have hp : p.Prime := hpdef ▸ Nat.minFac_prime (by omega)
  have hpk : p ∣ k := hpdef ▸ Nat.minFac_dvd k
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpk
    obtain ⟨r, hr⟩ := hodd
    omega
  by_cases h15 : p ∣ 15
  · have hle : p < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) h15)
    have key : ∀ q < 16, q ∣ 15 → q.Prime → q = 3 ∨ q = 5 := by decide
    have := key p hle h15 hp
    omega
  · have := Fact.mk hp
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) (closed k)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    have hk' : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
    have hs' : (s k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (hpk.trans hdvd)
    rw [hk', hs'] at hc
    have h15ne : (15 : ZMod p) ≠ 0 := by
      intro h
      apply h15
      have : ((15 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      exact (ZMod.natCast_eq_zero_iff 15 p).mp this
    have hpow : (15 : ZMod p) ^ k = 1 := by
      rw [pow_succ] at hc
      have : (15 : ZMod p) * (15 ^ k - 1) = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h15ne
      · exact sub_eq_zero.mp h
    have hferm : (15 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h15ne
    have hcop : Nat.gcd k (p - 1) = 1 := by
      by_contra hne
      have hg := Nat.minFac_prime hne
      have hgk : (Nat.gcd k (p - 1)).minFac ∣ k :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hgp : (Nat.gcd k (p - 1)).minFac ∣ p - 1 :=
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have h1 : p ≤ (Nat.gcd k (p - 1)).minFac := hpdef.le.trans (Nat.minFac_le_of_dvd hg.two_le hgk)
      have h2 : (Nat.gcd k (p - 1)).minFac ≤ p - 1 :=
        Nat.le_of_dvd (by have := hp.two_le; omega) hgp
      have := hp.two_le
      omega
    have h1 : (15 : ZMod p) ^ 1 = 1 := by
      rw [← hcop]; exact pow_gcd_eq_one.mpr ⟨hpow, hferm⟩
    have h14 : ((14 : ℕ) : ZMod p) = 0 := by
      push_cast
      have : (15 : ZMod p) = 1 := by simpa using h1
      linear_combination this
    have hd : p ∣ 14 := (ZMod.natCast_eq_zero_iff 14 p).mp h14
    have hle : p < 15 := Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hd)
    have key : ∀ q < 15, q ∣ 14 → q.Prime → q = 2 ∨ q = 7 := by decide
    have := key p hle hd hp
    omega

end BdrA014865

theorem solution : type_of% @_root_.OeisA014865.isTerm_conj := by
  intro k hk
  have hodd := BdrA014865.odd_of_isTerm k hk
  refine ⟨hodd, ?_, ?_⟩
  · intro h7 hpr
    have := BdrA014865.minFac_mem k hk (by omega)
    rw [hpr.minFac_eq] at this
    omega
  · intro h1
    have hm := BdrA014865.minFac_mem k hk h1
    have hd := Nat.minFac_dvd k
    rcases hm with h | h | h <;> rw [h] at hd <;> simp [hd]
