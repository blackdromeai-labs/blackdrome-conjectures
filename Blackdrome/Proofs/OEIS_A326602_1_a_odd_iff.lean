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

public import Blackdrome.Statements.OEIS_A326602_1
import Blackdrome.Statements.OEIS_A326602_1

@[expose] public section

namespace A326602Sol

def E (i j k : ℕ) : ℕ := 2 * i ^ 2 + 2 * i * (j + k) + 2 * j * k + j + k

def w (t : ℕ × ℕ × ℕ) : ZMod 2 :=
  (((t.1 + t.2.2).choose t.1 * (t.1 + t.2.2 + t.2.1).choose t.2.1 : ℕ) : ZMod 2)

def S (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    fun t => E t.1 t.2.1 t.2.2 = 2 * n

lemma key (i k j : ℕ) :
    (2 * (i + k) - 1) * i + (2 * (i + k) + 1) * j + (i + k) = E i j k := by
  unfold E
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp; ring
  · have h1 : 1 ≤ 2 * (i + k) := by omega
    zify [h1]
    ring

lemma bounds {n i j k : ℕ} (h : E i j k = 2 * n) :
    i ≤ n ∧ j ≤ 2 * n ∧ k ≤ 2 * n ∧ i + k ≤ 2 * n := by
  unfold E at h
  have h1 : i ≤ i ^ 2 := Nat.le_self_pow two_ne_zero i
  refine ⟨by omega, by omega, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos i with hi | hi
  · omega
  · omega

lemma cast_a (n : ℕ) : ((OeisA326602.a n : ℤ) : ZMod 2) = ∑ t ∈ S n, w t := by
  have h1 : ((OeisA326602.a n : ℤ) : ZMod 2) =
      ∑ x ∈ ((Finset.range (2 * n + 2)).sigma
          fun m => Finset.range (m + 1) ×ˢ Finset.range (2 * n + 1)).filter
          (fun x => (2 * x.1 - 1) * x.2.1 + (2 * x.1 + 1) * x.2.2 + x.1 = 2 * n),
        ((x.1.choose x.2.1 * (x.1 + x.2.2).choose x.2.2 : ℕ) : ZMod 2) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
    unfold OeisA326602.a
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.cast_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have : (-1 : ZMod 2) = 1 := by decide
      push_cast
      rw [this, one_pow, mul_one]
    · simp
  rw [h1]
  refine Finset.sum_bij' (fun x _ => (x.2.1, x.2.2, x.1 - x.2.1))
    (fun t _ => ⟨t.1 + t.2.2, (t.1, t.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨_, hi, _⟩, he⟩ := hx
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [key] at he
    have := bounds he
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.add_sub_cancel_left]
    exact ⟨⟨by omega, by omega, by omega⟩, he⟩
  · rintro ⟨i, j, k⟩ ht
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    have := bounds ht.2
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    rw [key]
    exact ht.2
  · rintro ⟨m, i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    have : i + (m - i) = m := by omega
    simp [this]
  · rintro ⟨i, j, k⟩ _
    simp
  · rintro ⟨m, i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product, Finset.mem_range] at hx
    have : i + (m - i) = m := by omega
    simp [w, this]

lemma sym (i j k : ℕ) :
    (i + k).choose i * (i + k + j).choose j = (i + j).choose i * (i + j + k).choose k := by
  have aux : ∀ i j k : ℕ, (i + k).choose i * (i + k + j).choose j
      = (i + j + k).choose i * (j + k).choose k := by
    intro i j k
    have h := Nat.choose_mul (n := i + j + k) (k := i + k) (s := i) (by omega)
    have e1 : (i + j + k).choose (i + k) = (i + k + j).choose j := by
      rw [show i + j + k = (i + k) + j by omega]
      exact Nat.choose_symm_add
    have e2 : i + j + k - i = j + k := by omega
    have e3 : i + k - i = k := by omega
    rw [e1, e2, e3] at h
    rw [mul_comm, h]
  rw [aux i j k, aux i k j, show i + k + j = i + j + k by omega, add_comm k j,
    Nat.choose_symm_add]

lemma diag (i j : ℕ) (hj : j ≠ 0) : w (i, j, j) = 0 := by
  unfold w
  rw [ZMod.natCast_eq_zero_iff_even]
  have h := Nat.choose_mul (n := i + j + j) (k := j + j) (s := j) (by omega)
  have e2 : i + j + j - j = i + j := by omega
  have e3 : j + j - j = j := by omega
  have e4 : (i + j).choose j = (i + j).choose i := Nat.choose_symm_add.symm
  rw [e2, e3, e4] at h
  rw [mul_comm, ← h]
  apply Even.mul_left
  have := Nat.two_dvd_centralBinom_of_one_le (Nat.pos_of_ne_zero hj)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at this
  exact even_iff_two_dvd.mpr this

lemma sum_eq (n : ℕ) :
    ∑ t ∈ S n, w t = ∑ t ∈ (S n).filter (fun t => t.2.1 = 0 ∧ t.2.2 = 0), w t := by
  rw [← Finset.sum_filter_add_sum_filter_not (S n) (fun t => t.2.1 = 0 ∧ t.2.2 = 0)]
  rw [add_eq_left]
  refine Finset.sum_involution (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j, k⟩ _
    have : w (i, k, j) = w (i, j, k) := by
      unfold w
      exact congrArg _ (sym i k j)
    simp only [this]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨i, j, k⟩ ht hne heq
    simp only [Prod.mk.injEq, true_and] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [Finset.mem_filter] at ht
    exact hne (diag i k (fun h => ht.2 ⟨h, h⟩))
  · rintro ⟨i, j, k⟩ ht
    simp only [S, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨⟨⟨hi, hj, hk⟩, he⟩, hn⟩ := ht
    refine ⟨⟨⟨hi, hk, hj⟩, ?_⟩, fun h => hn ⟨h.2, h.1⟩⟩
    rw [← he]; unfold E; ring
  · rintro ⟨i, j, k⟩ _
    rfl

lemma cast_eq (n : ℕ) [Decidable (∃ k : ℕ, n = k ^ 2)] :
    ((OeisA326602.a n : ℤ) : ZMod 2) = if ∃ k : ℕ, n = k ^ 2 then 1 else 0 := by
  rw [cast_a, sum_eq]
  have hmem : ∀ t, t ∈ (S n).filter (fun t => t.2.1 = 0 ∧ t.2.2 = 0) ↔
      n = t.1 ^ 2 ∧ t.2.1 = 0 ∧ t.2.2 = 0 := by
    rintro ⟨i, j, k⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, he⟩, rfl, rfl⟩
      simp [E] at he
      exact ⟨he.symm, rfl, rfl⟩
    · rintro ⟨h, rfl, rfl⟩
      have h1 : i ≤ i ^ 2 := Nat.le_self_pow two_ne_zero i
      refine ⟨⟨⟨by omega, by omega, by omega⟩, ?_⟩, rfl, rfl⟩
      simp [E, h]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : (S n).filter (fun t => t.2.1 = 0 ∧ t.2.2 = 0) = {(r, 0, 0)} := by
      ext ⟨i, j, k⟩
      rw [hmem, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hj, hk⟩
        exact ⟨Nat.pow_left_injective two_ne_zero (h.symm.trans hr), hj, hk⟩
      · rintro ⟨rfl, hj, hk⟩
        exact ⟨hr, hj, hk⟩
    rw [this, Finset.sum_singleton]
    simp [w]
  · refine Finset.sum_eq_zero fun t ht => ?_
    exact absurd ⟨t.1, ((hmem t).1 ht).1⟩ h

end A326602Sol

theorem solution : type_of% @_root_.OeisA326602.a_odd_iff := by
  intro n
  classical
  have h := A326602Sol.cast_eq n
  have h2 : OeisA326602.a n % 2 = 1 ↔ ((OeisA326602.a n : ℤ) : ZMod 2) = 1 := by
    have h3 := ZMod.intCast_eq_intCast_iff' (OeisA326602.a n) 1 2
    rw [Int.cast_one] at h3
    rw [h3]
    norm_num
  rw [h2, h]
  split_ifs with hs
  · simp [hs]
  · simp [hs]

