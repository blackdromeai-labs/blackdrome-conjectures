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

public import Blackdrome.Statements.OEIS_A123723_1
import Blackdrome.Statements.OEIS_A123723_1

open OeisA123723

namespace BdrA123723

lemma sq_mul_le (a b : ℕ) (h : Nat.Coprime a b) : OeisA123723.sq (a * b) ≤ OeisA123723.sq a * OeisA123723.sq b := by
  unfold OeisA123723.sq
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun r => (r % a, r % b))
  · intro r hr
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_image, Set.mem_image,
      Finset.coe_range, Set.mem_Iio]
    refine ⟨⟨x % a, Nat.mod_lt _ ha, ?_⟩, ⟨x % b, Nat.mod_lt _ hb, ?_⟩⟩
    · rw [Nat.mod_mul_right_mod, ← Nat.pow_mod]
    · rw [Nat.mod_mul_left_mod, ← Nat.pow_mod]
  · intro r hr s hs hrs
    simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio] at hr hs
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨y, hy, rfl⟩ := hs
    have hn : 0 < a * b := by omega
    simp only [Prod.mk.injEq] at hrs
    have := (Nat.modEq_and_modEq_iff_modEq_mul h).1 hrs
    exact Nat.ModEq.eq_of_lt_of_lt this (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)

lemma image_half (m : ℕ) :
    (Finset.range m).image (fun x => x ^ 2 % m) ⊆
      (Finset.range (m / 2 + 1)).image (fun x => x ^ 2 % m) := by
  intro r hr
  simp only [Finset.mem_image, Finset.mem_range] at hr ⊢
  obtain ⟨x, hx, rfl⟩ := hr
  by_cases h : x ≤ m / 2
  · exact ⟨x, by omega, rfl⟩
  · refine ⟨m - x, by omega, ?_⟩
    have key : (m - x) ^ 2 + m * (2 * x) = x ^ 2 + m * m := by
      obtain ⟨d, rfl⟩ : ∃ d, m = x + d := ⟨m - x, by omega⟩
      rw [Nat.add_sub_cancel_left]; ring
    have := congrArg (· % m) key
    simpa [Nat.add_mul_mod_self_left] using this

lemma sq_le_half (m : ℕ) : OeisA123723.sq m ≤ m / 2 + 1 := by
  unfold OeisA123723.sq
  refine (Finset.card_le_card (image_half m)).trans ?_
  exact Finset.card_image_le.trans (by simp)

lemma sq_primepow (p e : ℕ) (hp : 2 ≤ p) (he : 2 ≤ e) : OeisA123723.sq (p ^ e) ≤ p ^ e / 2 := by
  set m := p ^ e with hm
  set z := p ^ (e - 1) with hz
  have hz0 : 0 < z := pow_pos (by omega) _
  have hmz : m = z * p := by
    rw [hm, hz, ← pow_succ]; congr 1; omega
  have hzle : z ≤ m / 2 := by
    have : z * 2 ≤ z * p := Nat.mul_le_mul_left _ hp
    omega
  have hz2 : z ^ 2 % m = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [hm, hz, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hsub : (Finset.range m).image (fun x => x ^ 2 % m) ⊆
      ((Finset.range (m / 2 + 1)).erase z).image (fun x => x ^ 2 % m) := by
    intro r hr
    have := image_half m hr
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range] at this ⊢
    obtain ⟨x, hx, rfl⟩ := this
    by_cases h : x = z
    · refine ⟨0, ⟨by omega, by omega⟩, ?_⟩
      rw [h, hz2]; simp
    · exact ⟨x, ⟨h, hx⟩, rfl⟩
  unfold OeisA123723.sq
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_erase_of_mem (by simp; omega)]
  simp

lemma sq_two_rec (a : ℕ) : OeisA123723.sq (2 ^ (a + 3)) ≤ 2 ^ a + OeisA123723.sq (2 ^ (a + 1)) := by
  unfold OeisA123723.sq
  set M := 2 ^ (a + 3) with hM
  have hM8 : M = 8 * 2 ^ a := by rw [hM, pow_add]; ring
  have hM4 : M = 4 * 2 ^ (a + 1) := by rw [hM8, pow_succ]; ring
  have hsub : (Finset.range M).image (fun x => x ^ 2 % M) ⊆
      (Finset.range (2 ^ a)).image (fun j => 8 * j + 1) ∪
      ((Finset.range (2 ^ (a + 1))).image (fun x => x ^ 2 % 2 ^ (a + 1))).image (fun r => 4 * r) := by
    intro r hr
    simp only [Finset.mem_image, Finset.mem_range] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    rw [Finset.mem_union]
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · right
      simp only [Finset.mem_image, Finset.mem_range]
      refine ⟨y ^ 2 % 2 ^ (a + 1), ⟨y % 2 ^ (a + 1), Nat.mod_lt _ (by positivity), ?_⟩, ?_⟩
      · rw [← Nat.pow_mod]
      · rw [hM4, mul_pow, show (2:ℕ) ^ 2 = 4 by norm_num, Nat.mul_mod_mul_left]
    · left
      simp only [Finset.mem_image, Finset.mem_range]
      have h8 : (2 * y + 1) ^ 2 % 8 = 1 := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self y
        have : (2 * y + 1) ^ 2 = 8 * t + 1 := by
          have : (2 * y + 1) ^ 2 = 4 * (y * (y + 1)) + 1 := by ring
          omega
        omega
      have h1 : ((2 * y + 1) ^ 2 % M) % 8 = 1 := by
        rw [Nat.mod_mod_of_dvd _ ⟨2 ^ a, hM8⟩, h8]
      have h2 : (2 * y + 1) ^ 2 % M < M := Nat.mod_lt _ (by positivity)
      refine ⟨((2 * y + 1) ^ 2 % M) / 8, by omega, by omega⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) Finset.card_image_le

lemma sq_two (a : ℕ) : OeisA123723.sq (2 ^ (a + 4)) ≤ 2 ^ (a + 2) := by
  induction a using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more n ih _ =>
    have h := sq_two_rec (n + 3)
    have e1 : n + 3 + 3 = n + 2 + 4 := by ring
    have e2 : n + 3 + 1 = n + 4 := by ring
    rw [e1, e2] at h
    have e3 : 2 ^ (n + 2 + 2) = 2 ^ (n + 3) + 2 ^ (n + 3) := by
      rw [show n + 2 + 2 = (n + 3) + 1 by ring, pow_succ]; ring
    have e4 : 2 ^ (n + 2) ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma odd_composite (m : ℕ) (hodd : m % 2 = 1) (h1 : 1 < m) (hnp : ¬ m.Prime) :
    2 * OeisA123723.sq m ≤ m := by
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set e := m.factorization p with he
  set a := p ^ e with ha
  set b := m / a with hb
  have hab : a * b = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime a b :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp (by omega))
  have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
  by_cases hb1 : b = 1
  · have ham : a = m := by rw [hb1, mul_one] at hab; exact hab
    have he2 : 2 ≤ e := by
      by_contra hc
      have : e = 1 := by omega
      rw [ha, this, pow_one] at ham
      exact hnp (ham ▸ hp)
    have := sq_primepow p e hp.two_le he2
    rw [← ha, ham] at this
    omega
  · have ha2 : 2 ≤ a := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ a := Nat.pow_le_pow_right hp.pos he1
    have hodd' : Odd (a * b) := by rw [hab]; exact Nat.odd_iff.2 hodd
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.1 hodd'
    rw [Nat.odd_iff] at hao hbo
    have hb0 : b ≠ 0 := by intro h0; rw [h0] at hbo; simp at hbo
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by
      have : 0 < b := Nat.pos_of_ne_zero hb0
      omega
    have h := sq_mul_le a b hcop
    rw [hab] at h
    have hA : 2 * OeisA123723.sq a ≤ a + 1 := by have := sq_le_half a; omega
    have hB : 2 * OeisA123723.sq b ≤ b + 1 := by have := sq_le_half b; omega
    have h4 : 4 * OeisA123723.sq m ≤ (a + 1) * (b + 1) := by
      calc 4 * OeisA123723.sq m ≤ 4 * (OeisA123723.sq a * OeisA123723.sq b) := Nat.mul_le_mul_left _ h
        _ = (2 * OeisA123723.sq a) * (2 * OeisA123723.sq b) := by ring
        _ ≤ (a + 1) * (b + 1) := Nat.mul_le_mul hA hB
    have h5 : (a + 1) * (b + 1) ≤ 2 * (a * b) := by
      have h6 : 3 * b ≤ a * b := Nat.mul_le_mul_right _ ha3
      have h7 : a * 3 ≤ a * b := Nat.mul_le_mul_left _ hb3
      nlinarith
    rw [hab] at h5
    omega

end BdrA123723

open BdrA123723

public theorem solution : type_of% @_root_.OeisA123723.multiple_prime := by
  intro n hS h4 hdvd
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 1 < k := by omega
  have hsq : OeisA123723.sq (4 * k) = k + 1 := by
    have := hS.2
    omega
  rw [Nat.mul_div_cancel_left k (by norm_num)]
  obtain ⟨t, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  have hmo : m % 2 = 1 := Nat.odd_iff.1 hm
  have hcop : ∀ s : ℕ, Nat.Coprime (2 ^ s) m := fun s =>
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  have hfac : 4 * (2 ^ t * m) = 2 ^ (t + 2) * m := by rw [pow_add]; ring
  rw [hfac] at hsq
  have hle := sq_mul_le _ _ (hcop (t + 2))
  rw [hsq] at hle
  match t, hk, hle with
  | 0, hk, hle =>
    have h2 : OeisA123723.sq (2 ^ (0 + 2)) = 2 := by decide +kernel
    rw [h2] at hle
    simp only [pow_zero, one_mul] at hk hle ⊢
    by_contra hnp
    have := odd_composite m hmo hk hnp
    omega
  | 1, hk, hle =>
    have h3 : OeisA123723.sq (2 ^ (1 + 2)) = 3 := by decide +kernel
    rw [h3] at hle
    have := sq_le_half m
    have : m = 1 := by omega
    subst this
    norm_num
  | s + 2, _, hle =>
    exfalso
    have h2 := sq_two s
    have hm' : OeisA123723.sq m ≤ m := by
      unfold OeisA123723.sq
      exact Finset.card_image_le.trans (by simp)
    have e : s + 2 + 2 = s + 4 := by ring
    rw [e] at hle
    have := hle.trans (Nat.mul_le_mul h2 hm')
    omega
