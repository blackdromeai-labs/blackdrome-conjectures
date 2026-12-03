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
import Blackdrome.Statements.OEIS_A000680_1

lemma bd_pow_dvd_fact (n : ℕ) : 2 ^ n ∣ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h2 : (2 * k + 1 + 1) = 2 * (k + 1) := by ring
    rw [h2]
    obtain ⟨c, hc⟩ := ih
    exact ⟨(k + 1) * (2 * k + 1) * c, by rw [hc]; ring⟩

lemma bd_a_mul (n : ℕ) : OeisA000680.a n * 2 ^ n = (2 * n).factorial := by
  unfold OeisA000680.a
  exact Nat.div_mul_cancel (bd_pow_dvd_fact n)

theorem solution : type_of% @_root_.OeisA000680.a000680_dvd_iff_prime := by
  intro n hn
  constructor
  · intro hdvd
    by_contra hnp
    have hm : 2 ≤ 2 * n + 1 := by omega
    set p := (2 * n + 1).minFac with hp
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ 2 * n + 1 := Nat.minFac_dvd _
    have hplt : p < 2 * n + 1 := by
      rcases Nat.lt_or_ge p (2 * n + 1) with h | h
      · exact h
      · exfalso
        have := Nat.minFac_le (show 0 < 2 * n + 1 by omega)
        have hEq : p = 2 * n + 1 := le_antisymm this h
        exact hnp (hEq ▸ hpp)
    have hpf : p ∣ (2 * n).factorial := Nat.dvd_factorial hpp.pos (by omega)
    rw [← bd_a_mul] at hpf
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpm
      omega
    have hcop : Nat.Coprime p (2 ^ n) := by
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hpp Nat.prime_two).mpr hp2
    have hpa : p ∣ OeisA000680.a n := hcop.dvd_of_dvd_mul_right hpf
    have hsum : p ∣ OeisA000680.a n + 2 ^ n := dvd_trans hpm hdvd
    have hp2n : p ∣ 2 ^ n := (Nat.dvd_add_right hpa).mp hsum
    have : p ∣ 2 := hpp.dvd_of_dvd_pow hp2n
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this
    exact hp2 this
  · intro hprime
    have := Fact.mk hprime
    rw [← ZMod.natCast_eq_zero_iff]
    have hw : ((2 * n).factorial : ZMod (2 * n + 1)) = -1 := by
      have := ZMod.wilsons_lemma (p := 2 * n + 1)
      simpa using this
    have h2ne : (2 : ZMod (2 * n + 1)) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod (2 * n + 1)) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have hf : (2 : ZMod (2 * n + 1)) ^ (2 * n) = 1 := by
      have := ZMod.pow_card_sub_one_eq_one h2ne
      simpa using this
    have hmul : ((OeisA000680.a n : ZMod (2 * n + 1)) + 2 ^ n) * 2 ^ n = 0 := by
      have e : ((OeisA000680.a n * 2 ^ n : ℕ) : ZMod (2 * n + 1)) = -1 := by
        rw [bd_a_mul]; exact hw
      push_cast at e
      rw [add_mul, e, ← pow_add, ← two_mul, hf]
      ring
    push_cast
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) h2ne
