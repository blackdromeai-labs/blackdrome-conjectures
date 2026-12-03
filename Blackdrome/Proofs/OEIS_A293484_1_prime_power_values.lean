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
import Blackdrome.Statements.OEIS_A293484_1

open OeisA293484

lemma a_eq_card (n : ℕ) [NeZero n] :
    a n = Nat.card (powMonoidHom 7 : (ZMod n)ˣ →* (ZMod n)ˣ).range := by
  have h1 : ((Finset.range n).filter (fun x => Nat.Coprime x n)).image (fun x => x ^ 7 % n)
      = (Finset.univ.image (fun u : (ZMod n)ˣ => u ^ 7)).image
          (fun u : (ZMod n)ˣ => (u : ZMod n).val) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      refine ⟨ZMod.unitOfCoprime x hc ^ 7, ⟨_, rfl⟩, ?_⟩
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ZMod.val_natCast]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨(u : ZMod n).val, ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩, ?_⟩
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  unfold a
  rw [h1, Finset.card_image_of_injective]
  · rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.setCongr ?_)
    ext u
    simp
  · intro u v huv
    exact Units.ext (ZMod.val_injective n huv)

lemma card_range_coprime {G : Type*} [CommGroup G] [Finite G] (h : (Nat.card G).Coprime 7) :
    Nat.card (powMonoidHom 7 : G →* G).range = Nat.card G := by
  have : (powMonoidHom 7 : G →* G).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    exact (powCoprime h).surjective
  rw [this, Subgroup.card_top]

lemma card_units_pp (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    Nat.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]

lemma coprime_case (p e : ℕ) (hp : p.Prime) (h7 : p % 7 ∈ ({2, 3, 4, 5, 6} : Set ℕ)) (he : 1 ≤ e) :
    a (p ^ e) = (p - 1) * p ^ (e - 1) := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h7' : p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    simpa using h7
  have hc : (p ^ (e - 1) * (p - 1)).Coprime 7 := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      rw [Nat.coprime_comm, (Nat.prime_seven).coprime_iff_not_dvd]
      omega
    · rw [Nat.coprime_comm, (Nat.prime_seven).coprime_iff_not_dvd]
      have := hp.two_le
      omega
  rw [a_eq_card, card_range_coprime (by rw [card_units_pp p e hp he]; exact hc),
    card_units_pp p e hp he, mul_comm]

lemma cyclic_case (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    a (p ^ e) = p ^ (e - 1) * (p - 1) / (p ^ (e - 1) * (p - 1)).gcd 7 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  rw [a_eq_card, IsCyclic.card_powMonoidHom_range, card_units_pp p e hp he]

theorem solution : type_of% @_root_.OeisA293484.prime_power_values := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simpa using coprime_case 2 e Nat.prime_two (by simp) he
  · decide +kernel
  · intro e he
    rw [cyclic_case 7 e Nat.prime_seven (by norm_num) (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
    have : (7 ^ (k + 2 - 1) * (7 - 1)).gcd 7 = 7 := by
      apply Nat.gcd_eq_right
      exact Dvd.dvd.mul_right (dvd_pow_self 7 (by omega)) _
    rw [this, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ]
    rw [show 7 ^ k * 7 * (7 - 1) = (6 * 7 ^ k) * 7 by ring, Nat.mul_div_cancel _ (by norm_num)]
  · exact coprime_case
  · intro p e hp h7 he
    have hp2 : p ≠ 2 := by rintro rfl; norm_num at h7
    rw [cyclic_case p e hp hp2 he]
    have : (p ^ (e - 1) * (p - 1)).gcd 7 = 7 := by
      apply Nat.gcd_eq_right
      apply Dvd.dvd.mul_left
      have := hp.two_le
      omega
    rw [this, mul_comm]
