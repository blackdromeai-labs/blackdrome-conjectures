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
import Blackdrome.Statements.ARXIV_2606_12880_2

open Arxiv.«2606.12880»

lemma bd_key (k : ℕ) [NeZero k] (A : Finset (ZMod k × ZMod k))
    (hA : MeetsEveryLineExactlyTwice k A)
    (f : ZMod k × ZMod k → ZMod k) (d : ZMod k × ZMod k) (hd : IsDirection k d)
    (p : ZMod k → ZMod k × ZMod k)
    (h1 : ∀ c (t : ZMod k), f (p c + t.val • d) = c)
    (h2 : ∀ c q, f q = c → ∃ t : ZMod k, p c + t.val • d = q) :
    ∑ a ∈ A, f a ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
  have hfib : ∀ c, (A.filter (fun a => f a = c)).card = 2 := by
    intro c
    have hL := hA _ ⟨p c, d, hd, rfl⟩
    have : A.filter (fun a => f a = c)
        = (Finset.range k).image (fun i : ℕ => p c + i • d) ∩ A := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hq, hf⟩
        obtain ⟨t, ht⟩ := h2 c q hf
        exact ⟨⟨t.val, ZMod.val_lt t, ht⟩, hq⟩
      · rintro ⟨⟨i, hi, rfl⟩, hq⟩
        refine ⟨hq, ?_⟩
        have := h1 c (i : ZMod k)
        rwa [ZMod.val_natCast_of_lt hi] at this
    rw [this]; exact hL
  rw [← Finset.sum_fiberwise A f (fun a => f a ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => c ^ 2)
    (fun a ha => by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const, hfib c]
  simp [two_mul, two_nsmul]

lemma bd_nat (n : ℕ) :
    6 * ∑ i ∈ Finset.range (n + 1), i ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma bd_cast (n : ℕ) :
    ∑ c : ZMod (n + 1), c ^ 2
      = ((∑ i ∈ Finset.range (n + 1), i ^ 2 : ℕ) : ZMod (n + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => i ^ 2), Nat.cast_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Nat.cast_pow]
  exact congrArg (· ^ 2) (ZMod.natCast_zmod_val (n := n + 1) c).symm

theorem solution : type_of% @_root_.Arxiv.«2606.12880».ku_conjecture_5_3 := by
  intro k hk0 hk
  rintro ⟨A, hA⟩
  have : NeZero k := ⟨by omega⟩
  have hx : ∑ a ∈ A, a.1 ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
    refine bd_key k A hA (fun a => a.1) (0, 1)
      ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr one_ne_zero, by simp⟩
      (fun c => (c, 0)) ?_ ?_
    · intro c t; simp
    · intro c q h
      refine ⟨q.2, ?_⟩
      ext <;> simp [← h]
  have hy : ∑ a ∈ A, a.2 ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
    refine bd_key k A hA (fun a => a.2) (1, 0)
      ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl one_ne_zero, by simp⟩
      (fun c => (0, c)) ?_ ?_
    · intro c t; simp
    · intro c q h
      refine ⟨q.1, ?_⟩
      ext <;> simp [← h]
  have hm : ∑ a ∈ A, (a.2 - a.1) ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
    refine bd_key k A hA (fun a => a.2 - a.1) (1, 1)
      ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl one_ne_zero, by simp⟩
      (fun c => (0, c)) ?_ ?_
    · intro c t; simp
    · intro c q h
      refine ⟨q.1, ?_⟩
      ext <;> simp [← h]
  have hp : ∑ a ∈ A, (a.2 + a.1) ^ 2 = 2 * ∑ c : ZMod k, c ^ 2 := by
    refine bd_key k A hA (fun a => a.2 + a.1) (1, -1)
      ⟨1, -1, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl one_ne_zero, by simp⟩
      (fun c => (0, c)) ?_ ?_
    · intro c t; simp
    · intro c q h
      refine ⟨q.1, ?_⟩
      ext <;> simp [← h]
  have hpar : ∑ a ∈ A, (a.2 + a.1) ^ 2 + ∑ a ∈ A, (a.2 - a.1) ^ 2
      = 2 * ∑ a ∈ A, a.1 ^ 2 + 2 * ∑ a ∈ A, a.2 ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [hx, hy, hm, hp] at hpar
  have h4 : 4 * ∑ c : ZMod k, c ^ 2 = 0 := by linear_combination -hpar
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [bd_cast] at h4
  have hdvd : n + 1 ∣ 4 * ∑ i ∈ Finset.range (n + 1), i ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul]
    simpa using h4
  obtain ⟨m, hm'⟩ := hdvd
  have h6 := bd_nat n
  have hcancel : 6 * m = 4 * (n * (2 * n + 1)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    calc (n + 1) * (6 * m) = 6 * ((n + 1) * m) := by ring
      _ = 4 * (6 * ∑ i ∈ Finset.range (n + 1), i ^ 2) := by rw [← hm']; ring
      _ = (n + 1) * (4 * (n * (2 * n + 1))) := by rw [h6]; ring
  obtain ⟨s, rfl⟩ : ∃ s, n = 3 * s + 2 := ⟨n / 3, by omega⟩
  have e : 4 * ((3 * s + 2) * (2 * (3 * s + 2) + 1))
      = 3 * (24 * (s * s) + 36 * s + 13) + 1 := by ring
  omega
