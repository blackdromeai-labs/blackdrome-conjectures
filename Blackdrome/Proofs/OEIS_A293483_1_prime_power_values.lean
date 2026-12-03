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
import Blackdrome.Statements.OEIS_A293483_1

open OeisA293483

lemma a_eq_card (n : ℕ) [NeZero n] :
    a n = Nat.card (powMonoidHom 6 : (ZMod n)ˣ →* (ZMod n)ˣ).range := by
  classical
  have hinj : Function.Injective (fun u : (ZMod n)ˣ => (u : ZMod n).val) :=
    fun u v h => Units.ext (ZMod.val_injective n h)
  have key : ((Finset.range n).filter (fun x => Nat.Coprime x n)).image (fun x => x ^ 6 % n)
      = (Finset.univ.image (fun u : (ZMod n)ˣ => u ^ 6)).image
          (fun u : (ZMod n)ˣ => (u : ZMod n).val) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      refine ⟨_, ⟨ZMod.unitOfCoprime x hc, rfl⟩, ?_⟩
      simp only [ZMod.unitOfCoprime, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_pow, ZMod.val_natCast]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨(u : ZMod n).val, ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩, ?_⟩
      rw [Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
  unfold a
  rw [key, Finset.card_image_of_injective _ hinj, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun u => by simp [MonoidHom.mem_range]))

lemma cyc_case (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    a (p ^ (k + 1)) = p ^ k * (p - 1) / Nat.gcd (p ^ k * (p - 1)) 6 := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 (k + 1)
  rw [a_eq_card, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]

lemma coprime6 (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : Nat.Coprime p 6 := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> simp_all <;> norm_num at hp

lemma gcd_case (p k : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Nat.gcd (p ^ k * (p - 1)) 6 = Nat.gcd 6 ((p - 1) % 6) := by
  rw [Nat.Coprime.gcd_mul_left_cancel _ ((coprime6 p hp h2 h3).pow_left k), Nat.gcd_comm,
    Nat.gcd_rec, Nat.gcd_comm]

lemma two_ker (k : ℕ) :
    4 ≤ Nat.card (powMonoidHom 6 : (ZMod (2 ^ (k + 3)))ˣ →* (ZMod (2 ^ (k + 3)))ˣ).ker := by
  set N := 2 ^ (k + 3) with hNdef
  have hN : (2 : ZMod N) ^ (k + 3) = 0 := by
    have := ZMod.natCast_self N
    rw [hNdef] at this ⊢
    exact_mod_cast this
  let f : Fin 4 → ℤ := ![1, -1, 1 + 2 ^ (k + 2), -1 - 2 ^ (k + 2)]
  have h6 : ∀ i, ((f i : ℤ) : ZMod N) ^ 6 = 1 := by
    have hv : (1 + (2 : ZMod N) ^ (k + 2)) ^ 2 = 1 := by
      have : (1 + (2 : ZMod N) ^ (k + 2)) ^ 2 = 1 + 2 ^ (k + 3) * (1 + 2 ^ (k + 1)) := by ring
      rw [this, hN]; simp
    have hw : (-1 - (2 : ZMod N) ^ (k + 2)) ^ 2 = 1 := by
      rw [show (-1 - (2 : ZMod N) ^ (k + 2)) ^ 2 = (1 + (2 : ZMod N) ^ (k + 2)) ^ 2 by ring, hv]
    intro i
    fin_cases i
    · simp [f]
    · simp only [f]; push_cast; exact Even.neg_one_pow (by decide)
    · show (((1 + 2 ^ (k + 2) : ℤ)) : ZMod N) ^ 6 = 1
      push_cast
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hv, one_pow]
    · show (((-1 - 2 ^ (k + 2) : ℤ)) : ZMod N) ^ 6 = 1
      push_cast
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hw, one_pow]
  let g : Fin 4 → (powMonoidHom 6 : (ZMod N)ˣ →* (ZMod N)ˣ).ker := fun i =>
    ⟨Units.mkOfMulEqOne ((f i : ℤ) : ZMod N) (((f i : ℤ) : ZMod N) ^ 5)
      (by rw [← pow_succ', h6 i]), by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        ext; simp [h6 i]⟩
  have hM : (4 : ℤ) ≤ 2 ^ (k + 2) := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNz : ((N : ℕ) : ℤ) = 2 * 2 ^ (k + 2) := by rw [hNdef]; push_cast; ring
  have hg : Function.Injective g := by
    intro i j hij
    have h := congrArg (fun x : (powMonoidHom 6 : (ZMod N)ˣ →* (ZMod N)ˣ).ker =>
      ((x : (ZMod N)ˣ) : ZMod N)) hij
    simp only [g, Units.val_mkOfMulEqOne] at h
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hNz] at h
    obtain ⟨c, hc⟩ := h
    fin_cases i <;> fin_cases j <;> simp [f] at hc ⊢ <;>
      generalize (2 : ℤ) ^ (k + 2) = M at hM hc <;>
      rcases (by omega : c ≤ -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ 2 ≤ c) with h | h | h | h | h <;>
      first | (subst h; linarith) | nlinarith
  have := Nat.card_le_card_of_injective g hg
  simpa using this

lemma two_range_ge (k : ℕ) :
    2 ^ k ≤ Nat.card (powMonoidHom 6 : (ZMod (2 ^ (k + 3)))ˣ →* (ZMod (2 ^ (k + 3)))ˣ).range := by
  set G := (ZMod (2 ^ (k + 3)))ˣ
  have hc : Nat.Coprime 5 (2 ^ (k + 3)) := Nat.Coprime.pow_right _ (by norm_num)
  let u : G := ZMod.unitOfCoprime 5 hc
  have hu : orderOf u = 2 ^ (k + 1) := by
    rw [← orderOf_units]
    have := ZMod.orderOf_five (k + 1)
    simpa [u] using this
  let H := Subgroup.zpowers u
  have hH : Nat.card H = 2 ^ (k + 1) := by rw [Nat.card_zpowers, hu]
  have h1 : Nat.card (powMonoidHom 6 : H →* H).range = 2 ^ k := by
    rw [IsCyclic.card_powMonoidHom_range, hH]
    have : Nat.gcd (2 ^ (k + 1)) 6 = 2 := by
      rw [pow_succ, show (6 : ℕ) = 3 * 2 from rfl, Nat.gcd_mul_right]
      rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_left _ (by norm_num))]
    rw [this, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [← h1]
  let φ : (powMonoidHom 6 : H →* H).range → (powMonoidHom 6 : G →* G).range := fun x =>
    ⟨((x : H) : G), by
      obtain ⟨y, hy⟩ := x.2
      exact ⟨(y : G), by rw [← hy]; rfl⟩⟩
  apply Nat.card_le_card_of_injective φ
  intro x y h
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun z : (powMonoidHom 6 : G →* G).range => (z : G)) h

lemma two_case (k : ℕ) : a (2 ^ (k + 3)) = 2 ^ k := by
  rw [a_eq_card]
  have h1 := two_ker k
  have h2 := two_range_ge k
  have h3 := Subgroup.card_mul_index (powMonoidHom 6 : (ZMod (2 ^ (k + 3)))ˣ →* _).ker
  rw [Subgroup.index_ker, Nat.card_eq_fintype_card (α := (ZMod (2 ^ (k + 3)))ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two] at h3
  have h4 : 2 ^ (k + 2) * (2 - 1) = 4 * 2 ^ k := by ring
  rw [h4] at h3
  nlinarith

theorem solution : type_of% @_root_.OeisA293483.prime_power_values := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
    rw [two_case]; simp
  · intro e h1 h2
    interval_cases e <;> norm_num [a_2, a_4, a_8]
  · intro e h1 h2
    interval_cases e <;> norm_num [a_3, a_9]
  · intro e he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 + 1 := ⟨e - 2, by omega⟩
    rw [cyc_case 3 (k + 1) Nat.prime_three (by norm_num)]
    have : 3 ^ (k + 1) * (3 - 1) = 6 * 3 ^ k := by ring
    rw [this, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by norm_num)]
    congr 1
  · intro p e hp h5 he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [cyc_case p k hp (by omega), gcd_case p k hp (by omega) (by omega),
      show (p - 1) % 6 = 4 by omega]
    simp [mul_comm]
  · intro p e hp h1 he
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    have : p ≠ 1 := hp.one_lt.ne'
    rw [cyc_case p k hp (by omega), gcd_case p k hp (by omega) (by omega),
      show (p - 1) % 6 = 0 by omega]
    simp [mul_comm]
