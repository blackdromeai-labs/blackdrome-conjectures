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
import Blackdrome.Statements.OEIS_A066488_1

namespace BdrA066488

lemma key (k r : ℕ) (hk : 1 < k) (hr : r < 3 * k) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ ((2:ℤ)^k)^2 - 2^k - 1 ∧
      (2:ℤ)^r ≡ m [ZMOD (((2:ℤ)^k)^2 - 2^k + 1)] ∧ (m = 1 → r = 0) := by
  have hA : (4:ℤ) ≤ 2^k := by
    calc (4:ℤ) = 2^2 := by norm_num
      _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
  by_cases h2 : r < 2 * k
  · refine ⟨2^r, ?_, ?_, Int.ModEq.refl _, ?_⟩
    · exact one_le_pow₀ (by norm_num)
    · have : (2:ℤ) * 2^r ≤ ((2:ℤ)^k)^2 := by
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    · intro h
      rcases r with _ | s
      · rfl
      · have : (2:ℤ)^(s+1) = 2 * 2^s := by ring
        have : (1:ℤ) ≤ 2^s := one_le_pow₀ (by norm_num)
        omega
  · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * k + t := ⟨r - 2 * k, by omega⟩
    have ht : t < k := by omega
    have h2t : (2:ℤ) * 2^t ≤ 2^k := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1t : (1:ℤ) ≤ 2^t := one_le_pow₀ (by norm_num)
    refine ⟨(2^k - 1) * 2^t, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · rw [Int.modEq_iff_dvd]
      exact ⟨-(2^t), by rw [pow_add, pow_mul']; ring⟩
    · intro h
      nlinarith

lemma two_pow_3k (k : ℕ) : (2:ℤ)^(3*k) ≡ -1 [ZMOD (((2:ℤ)^k)^2 - 2^k + 1)] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-(2^k + 1), by rw [show 3 * k = k * 3 by ring, pow_mul]; ring⟩

lemma two_pow_6k (k : ℕ) : (2:ℤ)^(6*k) ≡ 1 [ZMOD (((2:ℤ)^k)^2 - 2^k + 1)] := by
  have := (two_pow_3k k).pow 2
  rw [show 6 * k = 3 * k * 2 by ring, pow_mul]
  simpa using this

lemma order_crit (k e : ℕ) (hk : 1 < k) :
    (2:ℤ)^e ≡ -1 [ZMOD (((2:ℤ)^k)^2 - 2^k + 1)] ↔ e % (6 * k) = 3 * k := by
  set N : ℤ := ((2:ℤ)^k)^2 - 2^k + 1 with hN
  have hred : (2:ℤ)^e ≡ 2^(e % (6*k)) [ZMOD N] := by
    conv_lhs => rw [← Nat.div_add_mod e (6*k), pow_add, pow_mul]
    have := ((two_pow_6k k).pow (e / (6*k))).mul_right (2^(e % (6*k)))
    simpa using this
  have hpos : 0 < 6 * k := by omega
  have hlt := Nat.mod_lt e hpos
  have hA : (4:ℤ) ≤ 2^k := by
    calc (4:ℤ) = 2^2 := by norm_num
      _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk

  have small : ∀ m c : ℤ, m ≡ c [ZMOD N] → 0 ≤ m - c → m - c < N → m = c := by
    intro m c h h0 h1
    have := (Int.modEq_iff_dvd.mp h.symm)
    obtain ⟨q, hq⟩ := this
    have hNpos : 0 < N := by nlinarith
    rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
    · nlinarith
    · subst hq0; linarith
    · nlinarith
  constructor
  · intro h
    have h' := hred.symm.trans h
    set r := e % (6*k)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hr | hr
    · obtain ⟨m, hm1, hm2, hm, -⟩ := key k r hk hr
      have := small m (-1) (hm.symm.trans h') (by linarith) (by rw [hN]; linarith)
      linarith
    · obtain ⟨m, hm1, hm2, hm, hm0⟩ := key k (r - 3*k) hk (by omega)
      have e1 : (2:ℤ)^r = 2^(3*k) * 2^(r - 3*k) := by rw [← pow_add]; congr 1; omega
      have e2 : (2:ℤ)^r ≡ -1 * m [ZMOD N] := by
        rw [e1]; exact (two_pow_3k k).mul hm
      have e3 : m ≡ 1 [ZMOD N] := by
        have := (e2.symm.trans h').neg
        simpa using this
      have := small m 1 e3 (by linarith) (by rw [hN]; linarith)
      have := hm0 this
      omega
  · intro h
    refine hred.trans ?_
    rw [h]; exact two_pow_3k k

lemma jac_crit (k : ℕ) (hk : 1 < k) :
    (k : ℤ) ∣ OeisA066488.jac (k - 1) ↔ (2 ^ (k - 1) - 1) % (6 * k) = 3 * k := by
  unfold OeisA066488.jac
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (k - 1) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hP ▸ Nat.one_le_two_pow
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  ·
    have hkm : k - 1 = 2 * (j - 1) + 1 := by omega
    have hPe : P = 2 * 2 ^ (2 * (j - 1)) := by rw [hP, hkm, pow_succ]; ring
    have hdiv : (3:ℤ) ∣ (P:ℤ) + 1 := by
      have := Odd.add_dvd_pow_add_pow (2:ℤ) 1 (n := k - 1) ⟨j - 1, hkm⟩
      simpa [hP] using this
    obtain ⟨c, hc⟩ := hdiv
    have hm1 : ((-1:ℤ))^(k-1) = -1 := by rw [hkm]; exact Odd.neg_one_pow ⟨_, rfl⟩
    rw [← hP, show ((2:ℤ))^(k-1) = (P:ℤ) by rw [hP]; push_cast; rfl, hm1, sub_neg_eq_add, hc,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    constructor
    · rintro ⟨d, hd⟩
      exfalso
      have : (P:ℤ) + 1 = 3 * (k * d) := by rw [hc, hd]
      have h2 : (k:ℤ) * d = 2 * (j * d) := by rw [hj]; push_cast; ring
      omega
    · intro h
      exfalso
      have := Nat.div_add_mod (P - 1) (6 * k)
      rw [h] at this
      have h2 : 6 * k * ((P - 1) / (6 * k)) = 2 * (6 * j * ((P - 1) / (6 * k))) := by rw [hj]; ring
      omega
  ·
    have hkm : k - 1 = 2 * j := by omega
    have hdiv : (3:ℤ) ∣ (P:ℤ) - 1 := by
      have := sub_dvd_pow_sub_pow (4:ℤ) 1 j
      simpa [hP, hkm, pow_mul] using this
    obtain ⟨c, hc⟩ := hdiv
    have hm1 : ((-1:ℤ))^(k-1) = 1 := by rw [hkm]; exact Even.neg_one_pow ⟨j, by ring⟩
    have hPodd : 2 ∣ P ∨ j = 0 := by
      rcases j with _ | j
      · right; rfl
      · left; rw [hP, hkm]; exact dvd_pow_self 2 (by omega)
    rw [← hP, show ((2:ℤ))^(k-1) = (P:ℤ) by rw [hP]; push_cast; rfl, hm1, hc,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    have hc0 : 0 ≤ c := by omega
    obtain ⟨c', rfl⟩ : ∃ c' : ℕ, c = c' := ⟨c.toNat, by omega⟩
    have hPc : P - 1 = 3 * c' := by omega
    rw [hPc, Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨d, hd⟩
      subst hd
      rcases hPodd with h | h
      · rcases Nat.even_or_odd d with ⟨i, hi⟩ | ⟨i, hi⟩
        · exfalso
          have h2 : k * d = 2 * (k * i) := by rw [hi]; ring
          omega
        · subst hi
          rw [show 3 * (k * (2 * i + 1)) = 3 * k + (6 * k) * i by ring, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
      · exfalso; omega
    · intro h
      have := Nat.div_add_mod (3 * c') (6 * k)
      rw [h] at this
      set q := 3 * c' / (6 * k)
      exact ⟨2 * q + 1, by linarith⟩

end BdrA066488

theorem solution : type_of% @_root_.OeisA066488.iff_mersenne := by
  intro k hk _
  rw [BdrA066488.jac_crit k hk, ← BdrA066488.order_crit k _ hk]
  have : ((2:ℤ)^k - 1)^2 + (2^k - 1) + 1 = ((2:ℤ)^k)^2 - 2^k + 1 := by ring
  rw [this]
