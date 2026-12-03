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
import Blackdrome.Statements.OEIS_A393172_1

namespace OeisA393172

open Finset

lemma bdA_step_len (L : List ℤ) : (step L).length = L.length + 1 := by
  simp [step]

lemma bdA_iter_len (m : ℕ) : (step^[m] [1]).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', bdA_step_len, ih]

lemma bdA_step_getD (L : List ℤ) (i : ℕ) (h : i < L.length) : (step L).getD i 0 = L.getD i 0 := by
  unfold step
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma bdA_step_last (L : List ℤ) : (step L).getD L.length 0 =
    ∑ k ∈ Finset.range (L.length + 1 - 1), L.getD k 0 * L.getD (L.length + 1 - 2 - k) 0
    + ∑ r ∈ Finset.Icc 1 ((L.length + 1) / 2), (-1) ^ (r + 1) * (Nat.choose (L.length + 1 - r) r : ℤ) * L.getD (L.length + 1 - r - 1) 0 := by
  unfold step
  simp [List.getD_eq_getElem?_getD]

lemma bdA_iter_stable (m i : ℕ) (h : i ≤ m) (d : ℕ) :
    (step^[m + d] [1]).getD i 0 = (step^[m] [1]).getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', bdA_step_getD _ _ (by rw [bdA_iter_len]; omega), ih]

lemma bdA_getD_iter (m i : ℕ) (h : i ≤ m) : (step^[m] [1]).getD i 0 = a (i + 1) := by
  have : a (i + 1) = (step^[i] [1]).getD i 0 := by
    rw [a, if_neg (by omega)]; rfl
  rw [this]
  obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
  exact bdA_iter_stable i i le_rfl d

lemma bdA_a_rec (n : ℕ) (hn : 2 ≤ n) :
    a n = ∑ k ∈ range (n - 1), a (k + 1) * a (n - 1 - k)
      + ∑ r ∈ Icc 1 (n / 2), (-1) ^ (r + 1) * (Nat.choose (n - r) r : ℤ) * a (n - r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [a, if_neg (by omega)]
  have e : m + 2 - 1 = m + 1 := by omega
  rw [e, Function.iterate_succ_apply']
  set L := step^[m] [1] with hL
  have hlen : L.length = m + 1 := bdA_iter_len m
  rw [show m + 1 = L.length from hlen.symm, bdA_step_last, hlen]
  simp only [show m + 1 + 1 = m + 2 by omega]
  congr 1
  · apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [bdA_getD_iter m k (by omega), bdA_getD_iter m (m + 2 - 2 - k) (by omega)]
    congr 2; omega
  · apply sum_congr rfl
    intro r hr
    simp only [mem_Icc] at hr
    rw [bdA_getD_iter m (m + 2 - r - 1) (by omega)]
    congr 2; omega

lemma bdA_a_one : a 1 = 1 := by
  rw [a, if_neg (by omega)]; rfl

def bdA_IsP2 (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

lemma bdA_choose_even (j r : ℕ) (h1 : 1 ≤ r) (h2 : r < 2 ^ j) : (2 : ℤ) ∣ (Nat.choose (2 ^ j) r : ℤ) := by
  have : 2 ∣ Nat.choose (2 ^ j) r :=
    Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)
  exact_mod_cast this

lemma bdA_key (n : ℕ) : 2 ≤ n → ((bdA_IsP2 n → a n % 4 = 2) ∧ (¬ bdA_IsP2 n → a n % 4 = 0)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have ev : ∀ m, 2 ≤ m → m < n → (2 : ℤ) ∣ a m := by
    intro m h1 h2
    by_cases hp : bdA_IsP2 m
    · have := (ih m h2 h1).1 hp; omega
    · have := (ih m h2 h1).2 hp; omega
  rcases Nat.lt_or_ge n 3 with h | h
  · have : n = 2 := by omega
    subst this
    have : a 2 = 2 := by rw [bdA_a_rec 2 le_rfl]; simp [bdA_a_one]
    refine ⟨fun _ => by rw [this]; rfl, fun hp => absurd ⟨1, rfl⟩ hp⟩

  have hconv : (4 : ℤ) ∣ ∑ k ∈ range (n - 1), a (k + 1) * a (n - 1 - k) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = (m + 1) + 1 by omega, sum_range_succ, sum_range_succ']
    have e1 : a (m + 1 + 1) * a (m + 1 + 1 - (m + 1)) = a (m + 2) := by
      rw [show m + 1 + 1 - (m + 1) = 1 by omega, bdA_a_one]; ring
    have e2 : a (0 + 1) * a (m + 1 + 1 - 0) = a (m + 2) := by
      rw [show m + 1 + 1 - 0 = m + 2 by omega, bdA_a_one]; ring
    rw [e1, e2]
    have hmid : (4 : ℤ) ∣ ∑ k ∈ range m, a (k + 1 + 1) * a (m + 1 + 1 - (k + 1)) := by
      apply dvd_sum
      intro k hk
      simp only [mem_range] at hk
      obtain ⟨x, hx⟩ := ev (k + 1 + 1) (by omega) (by omega)
      obtain ⟨y, hy⟩ := ev (m + 1 + 1 - (k + 1)) (by omega) (by omega)
      rw [hx, hy]; exact ⟨x * y, by ring⟩
    obtain ⟨z, hz⟩ := ev (m + 2) (by omega) (by omega)
    have : (4 : ℤ) ∣ a (m + 2) + a (m + 2) := ⟨z, by rw [hz]; ring⟩
    have := dvd_add hmid this
    rwa [add_assoc]

  have hterm : ∀ r ∈ Icc 1 (n / 2), r ≠ n - r →
      (4 : ℤ) ∣ (-1) ^ (r + 1) * (Nat.choose (n - r) r : ℤ) * a (n - r) := by
    intro r hr hne
    simp only [mem_Icc] at hr
    have hr2 : r < n - r := by
      have := Nat.div_mul_le_self n 2; omega
    rw [mul_assoc]
    apply Dvd.dvd.mul_left
    by_cases hp : bdA_IsP2 (n - r)
    · obtain ⟨j, hj⟩ := hp
      have hc := bdA_choose_even j r hr.1 (by omega)
      rw [hj]
      obtain ⟨x, hx⟩ := hc
      obtain ⟨y, hy⟩ := ev (2 ^ j) (by omega) (by omega)
      rw [hx, hy]; exact ⟨x * y, by ring⟩
    · have := (ih (n - r) (by omega) (by omega)).2 hp
      exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero this) _
  rw [bdA_a_rec n hn]
  constructor
  · rintro ⟨j, hj⟩

    have hj2 : 2 ≤ j := by
      by_contra hcon
      interval_cases j <;> simp_all
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hn2 : n / 2 = 2 ^ i := by rw [hj, pow_succ]; simp
    have hi : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hmem : 2 ^ i ∈ Icc 1 (n / 2) := by rw [mem_Icc]; omega
    rw [← add_sum_erase _ _ hmem]
    have hrest : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 (n / 2)).erase (2 ^ i),
        (-1) ^ (r + 1) * (Nat.choose (n - r) r : ℤ) * a (n - r) := by
      apply dvd_sum
      intro r hr
      rw [mem_erase] at hr
      apply hterm r hr.2
      intro h'
      apply hr.1
      have : n = 2 * 2 ^ i := by rw [hj, pow_succ]; ring
      omega
    have hnr : n - 2 ^ i = 2 ^ i := by
      have : n = 2 * 2 ^ i := by rw [hj, pow_succ]; ring
      omega
    rw [hnr, Nat.choose_self]
    have hai : a (2 ^ i) % 4 = 2 := (ih (2 ^ i) (by omega) (by omega)).1 ⟨i, rfl⟩
    have hsgn : ((-1 : ℤ) ^ (2 ^ i + 1) = 1) ∨ ((-1 : ℤ) ^ (2 ^ i + 1) = -1) := by
      rcases neg_one_pow_eq_or ℤ (2 ^ i + 1) with h | h
      · exact Or.inl h
      · exact Or.inr h
    obtain ⟨u, hu⟩ := hconv
    obtain ⟨v, hv⟩ := hrest
    rw [hu, hv]
    rcases hsgn with hs | hs <;> rw [hs] <;> push_cast <;> omega
  · intro hp
    have hrest : (4 : ℤ) ∣ ∑ r ∈ Icc 1 (n / 2),
        (-1) ^ (r + 1) * (Nat.choose (n - r) r : ℤ) * a (n - r) := by
      apply dvd_sum
      intro r hr
      by_cases hne : r = n - r
      · have hr' := mem_Icc.mp hr
        by_cases hq : bdA_IsP2 r
        · obtain ⟨j, hj⟩ := hq
          exact absurd ⟨j + 1, by rw [pow_succ]; omega⟩ hp
        · apply Dvd.dvd.mul_left
          rw [← hne]
          exact Int.dvd_of_emod_eq_zero ((ih r (by omega) (by omega)).2 hq)
      · exact hterm r hr hne
    exact Int.emod_eq_zero_of_dvd (dvd_add hconv hrest)
end OeisA393172

theorem solution : type_of% @_root_.OeisA393172.a_mod_four := by
  intro n hn
  have h := OeisA393172.bdA_key n hn
  refine ⟨⟨fun h2 => ?_, h.1⟩, h.2⟩
  by_contra hc
  have := h.2 hc
  omega
