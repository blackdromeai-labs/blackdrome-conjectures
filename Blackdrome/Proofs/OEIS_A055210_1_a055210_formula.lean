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
import Blackdrome.Statements.OEIS_A055210_1

open ArithmeticFunction Finset

namespace BdrSol

def Fk : ArithmeticFunction ℕ := ⟨fun k => ∑ e ∈ k.divisors, Nat.totient (e ^ 2), by simp⟩

def phiSq : ArithmeticFunction ℕ := ⟨fun k => Nat.totient (k ^ 2), by simp⟩

def sqc (f : ArithmeticFunction ℕ) : ArithmeticFunction ℕ := ⟨fun k => f (k ^ 2), by simp⟩

lemma Fk_apply (k : ℕ) : Fk k = ∑ e ∈ k.divisors, Nat.totient (e ^ 2) := rfl
lemma phiSq_apply (k : ℕ) : phiSq k = Nat.totient (k ^ 2) := rfl
lemma sqc_apply (f : ArithmeticFunction ℕ) (k : ℕ) : sqc f k = f (k ^ 2) := rfl

lemma phiSq_mult : phiSq.IsMultiplicative := by
  refine ⟨by simp [phiSq_apply], fun {m n} hmn => ?_⟩
  simp only [phiSq_apply]
  rw [mul_pow]
  exact Nat.totient_mul (hmn.pow 2 2)

lemma sqc_mult {f : ArithmeticFunction ℕ} (hf : f.IsMultiplicative) : (sqc f).IsMultiplicative := by
  refine ⟨by simp [sqc_apply, hf.map_one], fun {m n} hmn => ?_⟩
  simp only [sqc_apply]
  rw [mul_pow]
  exact hf.map_mul_of_coprime (hmn.pow 2 2)

lemma Fk_eq : Fk = phiSq * zeta := by
  ext k
  rw [mul_zeta_apply, Fk_apply]
  rfl

lemma Fk_mult : Fk.IsMultiplicative := by
  rw [Fk_eq]; exact phiSq_mult.mul isMultiplicative_zeta

lemma primepow_int (p : ℕ) (hp : p.Prime) (i : ℕ) :
    (∑ j ∈ range (i + 1), (Nat.totient (p ^ (2 * j)) : ℤ)) * ((p : ℤ) + 1)
      = (p : ℤ) ^ (2 * i + 1) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, add_mul, ih]
    have h2 : 2 * (i + 1) = (2 * i + 1) + 1 := by ring
    rw [h2, Nat.totient_prime_pow_succ hp]
    have h1 : 1 ≤ p := hp.one_lt.le
    push_cast [h1]
    ring

lemma primepow_id (p : ℕ) (hp : p.Prime) (i : ℕ) :
    Fk (p ^ i) * sigma 1 ((p ^ i) ^ 2) = sigma 2 ((p ^ i) ^ 2) := by
  rw [Fk_apply, Nat.divisors_prime_pow hp, sum_map, ← pow_mul,
    sigma_apply_prime_pow hp, sigma_apply_prime_pow hp]
  simp only [Function.Embedding.coeFn_mk, ← pow_mul]
  have hA := primepow_int p hp i
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hB := geom_sum_mul (p : ℤ) (i * 2 + 1)
  have hC := geom_sum_mul ((p : ℤ) ^ 2) (i * 2 + 1)
  have hne : ((p : ℤ) + 1) * ((p : ℤ) - 1) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply mul_right_cancel₀ hne
  have e1 : ∀ j : ℕ, (p : ℤ) ^ (j * 1) = (p : ℤ) ^ j := fun j => by rw [mul_one]
  have e2 : ∀ j : ℕ, (p : ℤ) ^ (j * 2) = ((p : ℤ) ^ 2) ^ j := fun j => by rw [← pow_mul, mul_comm]
  have e3 : ∀ j : ℕ, (Nat.totient (p ^ (j * 2)) : ℤ) = (Nat.totient (p ^ (2 * j)) : ℤ) :=
    fun j => by rw [mul_comm]
  simp only [e1, e2, e3]
  calc (∑ j ∈ range (i + 1), (Nat.totient (p ^ (2 * j)) : ℤ)) * (∑ j ∈ range (i * 2 + 1), (p : ℤ) ^ j)
        * (((p : ℤ) + 1) * ((p : ℤ) - 1))
      = ((∑ j ∈ range (i + 1), (Nat.totient (p ^ (2 * j)) : ℤ)) * ((p : ℤ) + 1))
        * ((∑ j ∈ range (i * 2 + 1), (p : ℤ) ^ j) * ((p : ℤ) - 1)) := by ring
    _ = ((p : ℤ) ^ (2 * i + 1) + 1) * ((p : ℤ) ^ (i * 2 + 1) - 1) := by rw [hA, hB]
    _ = ((p : ℤ) ^ 2) ^ (i * 2 + 1) - 1 := by
        rw [← pow_mul, show 2 * (i * 2 + 1) = (2 * i + 1) + (2 * i + 1) by ring, pow_add,
          show i * 2 + 1 = 2 * i + 1 by ring]
        ring
    _ = (∑ j ∈ range (i * 2 + 1), ((p : ℤ) ^ 2) ^ j) * ((p : ℤ) ^ 2 - 1) := hC.symm
    _ = _ := by ring

lemma main_id (k : ℕ) : Fk k * sigma 1 (k ^ 2) = sigma 2 (k ^ 2) := by
  have h : Fk.pmul (sqc (sigma 1)) = sqc (sigma 2) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (Fk_mult.pmul (sqc_mult isMultiplicative_sigma)) _ (sqc_mult isMultiplicative_sigma)]
    intro p i hp
    rw [pmul_apply, sqc_apply, sqc_apply]
    exact primepow_id p hp i
  have := congrArg (fun f => f k) h
  simpa [pmul_apply, sqc_apply] using this

lemma structure_lemma (n : ℕ) (hn : n ≠ 0) :
    ∃ k, k ≠ 0 ∧ k ^ 2 ∣ n ∧ ∀ e, e ^ 2 ∣ n → e ∣ k := by
  set T := n.divisors.filter (fun e => e ^ 2 ∣ n) with hT
  have h1 : 1 ∈ T := by simp [hT, hn]
  have hne : T.Nonempty := ⟨1, h1⟩
  set k := T.max' hne with hk
  have hkT : k ∈ T := T.max'_mem hne
  rw [hT, mem_filter, Nat.mem_divisors] at hkT
  have hk0 : k ≠ 0 := by
    intro h0; rw [h0] at hkT; exact hn (Nat.eq_zero_of_zero_dvd hkT.1.1)
  refine ⟨k, hk0, hkT.2, fun e he => ?_⟩
  have hl : (Nat.lcm e k) ^ 2 ∣ n := by
    rw [← Nat.pow_lcm_pow]; exact Nat.lcm_dvd he hkT.2
  have hlT : Nat.lcm e k ∈ T := by
    rw [hT, mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_trans (Dvd.intro _ (pow_two _).symm) hl, hn⟩, hl⟩
  have hle : Nat.lcm e k ≤ k := T.le_max' _ hlT
  have hge : k ≤ Nat.lcm e k :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (fun h => by
      rw [h] at hl; simp at hl; exact hn hl)) (Nat.dvd_lcm_right e k)
  have heq : Nat.lcm e k = k := le_antisymm hle hge
  rw [← heq]; exact Nat.dvd_lcm_left e k

lemma sqset (n k : ℕ) (hn : n ≠ 0) (hk0 : k ≠ 0) (hk : k ^ 2 ∣ n)
    (hmax : ∀ e, e ^ 2 ∣ n → e ∣ k) :
    n.divisors.filter (fun d => Nat.sqrt d * Nat.sqrt d = d) = k.divisors.image (fun e => e ^ 2) := by
  ext d
  rw [mem_filter, Nat.mem_divisors, mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hsq⟩
    refine ⟨Nat.sqrt d, Nat.mem_divisors.mpr ⟨hmax _ ?_, hk0⟩, ?_⟩
    · rw [pow_two, hsq]; exact hd
    · rw [pow_two, hsq]
  · rintro ⟨e, he, rfl⟩
    rw [Nat.mem_divisors] at he
    refine ⟨⟨dvd_trans (pow_dvd_pow_of_dvd he.1 2) hk, hn⟩, ?_⟩
    rw [Nat.sqrt_eq', pow_two]

end BdrSol

open BdrSol in
theorem solution : type_of% @_root_.OeisA055210.a055210_formula := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨k, hk0, hk, hmax⟩ := structure_lemma n hn0
  have hS := sqset n k hn0 hk0 hk hmax
  have hl : OeisA055210.lsq n = k ^ 2 := by
    unfold OeisA055210.lsq
    rw [hS, Finset.sup_image]
    apply le_antisymm
    · apply Finset.sup_le
      intro e he
      exact Nat.pow_le_pow_left (Nat.divisor_le he) 2
    · exact Finset.le_sup (f := id ∘ fun e => e ^ 2) (Nat.mem_divisors_self k hk0)
  have ha : OeisA055210.a n = Fk k := by
    unfold OeisA055210.a
    rw [hS, Finset.sum_image]
    · rfl
    · intro x _ y _ h
      exact Nat.pow_left_injective (by norm_num) h
  have hid := main_id k
  rw [sigma_apply, sigma_apply] at hid
  have hpos : (0 : ℚ) < ∑ d ∈ (k ^ 2).divisors, (d : ℚ) := by
    apply Finset.sum_pos
    · intro i hi; exact_mod_cast Nat.pos_of_mem_divisors hi
    · exact ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hk0)⟩
  rw [hl, ha, eq_div_iff hpos.ne']
  have hq : ((Fk k * ∑ d ∈ (k ^ 2).divisors, d ^ 1 : ℕ) : ℚ)
      = ((∑ d ∈ (k ^ 2).divisors, d ^ 2 : ℕ) : ℚ) := by rw [hid]
  push_cast at hq
  simpa using hq
