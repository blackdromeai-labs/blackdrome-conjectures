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
import Blackdrome.Statements.OEIS_A400454_1

open OeisA400454

theorem solution : type_of% @_root_.OeisA400454.prime_of_modEq := by
  intro k hk h
  set a : ℕ := 2 ^ k with ha_def
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  have h8 : 2 ^ (k + 3) = a * 8 := by rw [ha_def, pow_add]; norm_num
  have hN : N k = (a - 1) * (a * 8) + 1 := by unfold N; rw [h8]
  have hexp : (N k - 1) / 4 = (a - 1) * 2 ^ (k + 1) := by
    rw [hN, Nat.add_sub_cancel]
    have : 2 ^ (k + 1) = a * 2 := by rw [pow_succ]
    rw [this]
    have : (a - 1) * (a * 8) = 4 * ((a - 1) * (a * 2)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hexp] at h
  by_contra hnp
  have hNpos : 0 < N k := by rw [hN]; omega
  have hN1 : N k ≠ 1 := by
    rw [hN]; intro h1
    have : (a - 1) * (a * 8) = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h2 | h2
    ·
      have : a = 1 := by omega
      have : k = 0 := by
        rw [ha_def] at this
        exact (Nat.pow_eq_one.mp this).resolve_left (by norm_num)
      omega
    · omega
  set p := (N k).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpdvd : p ∣ N k := Nat.minFac_dvd _
  have hpsq : p ^ 2 ≤ N k := Nat.minFac_sq_le_self hNpos hnp
  have hNodd : N k % 2 = 1 := by
    rw [hN]
    have : (a - 1) * (a * 8) = 2 * ((a - 1) * (a * 4)) := by ring
    omega
  have hp2 : p ≠ 2 := by
    intro h2; rw [h2] at hpdvd; omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hmodp : (2 : ℤ) ^ ((a - 1) * 2 ^ (k + 1)) ≡ -1 [ZMOD (p : ℤ)] :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpdvd) h
  have hz : ((2 : ZMod p)) ^ ((a - 1) * 2 ^ (k + 1)) = -1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hmodp
    push_cast at this
    exact this
  set y : ZMod p := (2 : ZMod p) ^ (a - 1) with hy
  have hy1 : y ^ (2 ^ (k + 1)) = -1 := by rw [hy, ← pow_mul]; exact hz
  have hy2 : y ^ (2 ^ (k + 1 + 1)) = 1 := by
    rw [pow_succ, pow_mul, hy1]; norm_num
  have hord : orderOf y = 2 ^ (k + 1 + 1) :=
    orderOf_eq_prime_pow (by rw [hy1]; exact ZMod.neg_one_ne_one) hy2
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hy1
    exact zero_ne_one (neg_eq_zero.mp hy1.symm ▸ (by simp) : (0 : ZMod p) = 1) |>.elim
  have hdvd : 2 ^ (k + 1 + 1) ∣ p - 1 := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hy0)
  have h4 : 2 ^ (k + 1 + 1) = a * 4 := by rw [pow_add, pow_add]; norm_num; ring
  rw [h4] at hdvd
  have hp1 : 1 ≤ p := hp.one_le
  have hle : a * 4 ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  have hp' : a * 4 + 1 ≤ p := by omega
  rw [hN] at hpsq
  clear_value y p a
  have key : (a - 1) * (a * 8) + 1 < (a * 4 + 1) ^ 2 := by
    obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [hb, Nat.add_sub_cancel]; nlinarith
  have := Nat.pow_le_pow_left hp' 2
  omega
