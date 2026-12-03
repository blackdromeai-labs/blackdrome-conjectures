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
import Blackdrome.Statements.OEIS_A193237_1

namespace OeisA193237Sol
open OeisA193237

def L (c : ℤ) (n : ℕ) : List ℤ := (List.range n).foldl (fun l _ => step c l) [1]

lemma L_succ (c : ℤ) (n : ℕ) : L c (n+1) = step c (L c n) := by
  simp [L, List.range_succ, List.foldl_append]

lemma L_len (c : ℤ) (n : ℕ) : (L c n).length = n + 1 := by
  induction n with
  | zero => simp [L]
  | succ n ih => rw [L_succ]; simp [step, ih]

lemma L_get (c : ℤ) (n i : ℕ) (h : i ≤ n) : (L c n).getD i 0 = coef c i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [L, coef]
  | succ n ih =>
    rcases Nat.lt_or_ge i (n+1) with h' | h'
    · rw [L_succ, ← ih (by omega)]
      simp only [step, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [L_len]; omega)]
    · have : i = n + 1 := by omega
      subst this; rfl

lemma coef_rec (c : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    coef c n = (∑ k ∈ Finset.Icc 1 n, ((2 * (k : ℤ)) - 3 * n) * bco c k * coef c (n - k)) / (3 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : coef c (m+1) = (L c (m+1)).getD (m+1) 0 := rfl
  rw [h1, L_succ]
  simp only [step, L_len, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [L_len])]
  simp only [L_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [← List.getD_eq_getElem?_getD, L_get c m _ (by omega)]

open PowerSeries

lemma supp_mul {R : Type*} [CommSemiring R] (f g : R⟦X⟧) (Pf Pg Pk : ℕ → Prop)
    (h : ∀ i j, Pf i → Pg j → Pk (i + j))
    (hf : ∀ i, ¬ Pf i → coeff i f = 0) (hg : ∀ j, ¬ Pg j → coeff j g = 0) :
    ∀ k, ¬ Pk k → coeff k (f * g) = 0 := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : Pf x.1
  · by_cases h2 : Pg x.2
    · exact absurd (hx ▸ h _ _ h1 h2) hk
    · rw [hg _ h2, mul_zero]
  · rw [hf _ h1, zero_mul]

lemma frob_supp (p : ℕ) [Fact p.Prime] (f : (ZMod p)⟦X⟧) :
    ∀ i, ¬ p ∣ i → coeff i (f ^ p) = 0 := by
  intro i hi
  have h1 : coeff i (f ^ p) = ((trunc (i+1)) (f ^ p)).coeff i := by
    rw [coeff_trunc]; simp
  rw [h1, ← trunc_trunc_pow, coeff_trunc, if_pos (by omega), ← Polynomial.coe_pow,
    Polynomial.coeff_coe, ← ZMod.expand_card, Polynomial.coeff_expand (Fact.out : p.Prime).pos,
    if_neg hi]

lemma two_tri (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) :=
  Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self m)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def B : ℤ⟦X⟧ := mk (bco 3)

lemma B5 : ∀ k, ¬ (k % 5 = 0 ∨ k % 5 = 1) → coeff k (map (Int.castRingHom (ZMod 5)) B) = 0 := by
  intro k hk
  simp only [coeff_map, B, coeff_mk, bco]
  split_ifs with h
  · set m := (Nat.sqrt (8 * k + 1) - 1) / 2
    have h2 := two_tri m
    rw [h] at h2
    have hm : (2 * k) % 5 = ((m % 5) * ((m + 1) % 5)) % 5 := by
      rw [show 2 * k = m * (m+1) by omega, Nat.mul_mod]
    have : m % 5 = 2 := by
      have := Nat.mod_lt m (show 5 > 0 by norm_num)
      interval_cases hr : m % 5 <;> omega
    have h5 : (2 * (m : ZMod 5) + 1) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (m:ℤ) + 1) 5).mpr (by omega)
      push_cast at this; exact this
    push_cast
    simp [h5]
  · simp

lemma B7 : ∀ k, ¬ (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 3) →
    coeff k (map (Int.castRingHom (ZMod 7)) B) = 0 := by
  intro k hk
  simp only [coeff_map, B, coeff_mk, bco]
  split_ifs with h
  · set m := (Nat.sqrt (8 * k + 1) - 1) / 2
    have h2 := two_tri m
    rw [h] at h2
    have hm : (2 * k) % 7 = ((m % 7) * ((m + 1) % 7)) % 7 := by
      rw [show 2 * k = m * (m+1) by omega, Nat.mul_mod]
    have : m % 7 = 3 := by
      have := Nat.mod_lt m (show 7 > 0 by norm_num)
      interval_cases hr : m % 7 <;> omega
    have h5 : (2 * (m : ZMod 7) + 1) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (m:ℤ) + 1) 7).mpr (by omega)
      push_cast at this; exact this
    push_cast
    simp [h5]
  · simp

def A : ℤ⟦X⟧ := mk a

def bq (k : ℕ) : ℚ := (bco 3 k : ℚ)
def Bq : ℚ⟦X⟧ := mk bq

def r : ℕ → ℚ
  | 0 => 1
  | (n+1) => (∑ k ∈ Finset.range (n+1),
      (2 * ((k:ℚ) + 1) - 3 * ((n:ℚ) + 1)) * bq (k+1) * r (n - k)) / (3 * ((n:ℚ) + 1))
decreasing_by omega

lemma r_rec (n : ℕ) : 3 * ((n:ℚ) + 1) * r (n+1) = ∑ k ∈ Finset.range (n+1),
      (2 * ((k:ℚ) + 1) - 3 * ((n:ℚ) + 1)) * bq (k+1) * r (n - k) := by
  rw [r]; field_simp

def R : ℚ⟦X⟧ := mk r

noncomputable def E (f : ℚ⟦X⟧) : ℚ⟦X⟧ := mk fun n => (n:ℚ) * coeff n f

lemma E_mul (f g : ℚ⟦X⟧) : E (f * g) = E f * g + f * E g := by
  ext n
  simp only [E, coeff_mk, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

lemma E_eq_zero (F : ℚ⟦X⟧) (h : E F = 0) : F = C (coeff 0 F) := by
  ext n
  rcases n with _ | n
  · simp
  · have := congrArg (coeff (n+1)) h
    simp only [E, coeff_mk, map_zero] at this
    rw [coeff_C, if_neg (by omega)]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1

lemma bq0 : bq 0 = 1 := by simp [bq, bco]

lemma H : 3 * E R * Bq + R * E Bq = 0 := by
  ext n
  rcases n with _ | n
  · simp [E, R, Bq]
  · rw [map_add, show (3 : ℚ⟦X⟧) = C 3 by rfl, mul_assoc, coeff_C_mul, coeff_mul, coeff_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => 3 * ((coeff j) (E R) * (coeff i) Bq)
        + (coeff j) R * (coeff i) (E Bq)), Finset.sum_range_succ']
    simp only [E, R, Bq, coeff_mk, map_zero, Nat.cast_zero, zero_mul, bq0, Nat.sub_zero]
    have h1 := r_rec n
    have h2 : ∑ k ∈ Finset.range (n+1), (3 * (((n + 1 - (k + 1) : ℕ) : ℚ) * r (n + 1 - (k + 1)) * bq (k + 1)) +
        r (n + 1 - (k + 1)) * (((k + 1 : ℕ) : ℚ) * bq (k + 1))) =
        - ∑ k ∈ Finset.range (n+1),
          (2 * ((k:ℚ) + 1) - 3 * ((n:ℚ) + 1)) * bq (k+1) * r (n - k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [h2, ← h1]; push_cast; ring

lemma F_eq : R ^ 3 * Bq = 1 := by
  have hE : E (R ^ 3 * Bq) = 0 := by
    rw [E_mul, pow_succ, pow_succ, pow_one, E_mul, E_mul]
    linear_combination R ^ 2 * H
  rw [E_eq_zero _ hE]
  simp [coeff_zero_eq_constantCoeff, R, Bq, bq0, r]

lemma sum_Icc_range (n : ℕ) (h : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 n, h k = ∑ k ∈ Finset.range n, h (k + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' h 0 n 1]
  rfl

lemma bco9 (k : ℕ) (hk : k ≠ 0) : (9 : ℤ) ∣ bco 3 k := by
  dsimp only [bco]
  split_ifs with h
  · set m := (Nat.sqrt (8 * k + 1) - 1) / 2
    rcases m with _ | _ | m
    · simp at h; omega
    · norm_num
    · apply Dvd.dvd.mul_right
      apply Dvd.dvd.mul_right
      rw [show (9:ℤ) = 3 ^ 2 by norm_num]
      exact pow_dvd_pow 3 (by omega)
  · simp

lemma C9 : (C (9:ℤ) : ℤ⟦X⟧) = C 3 * C 3 := by rw [← map_mul]; norm_num

lemma B_eq : B = 1 + C 9 * mk (fun i => if i = 0 then 0 else bco 3 i / 9) := by
  ext i
  rw [map_add, coeff_C_mul, coeff_mk, coeff_one, B, coeff_mk]
  split_ifs with h
  · subst h; simp [bco]
  · simp only [zero_add]; rw [Int.mul_ediv_cancel' (bco9 i h)]

lemma integral (n : ℕ) : r n = a n ∧ (1 ≤ n → (3 : ℤ) ∣ a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [r, a_0]
  set P : ℤ⟦X⟧ := ((trunc n A : Polynomial ℤ) : ℤ⟦X⟧)
  set S : ℚ⟦X⟧ := mk (fun i => r (i + n))
  set U : ℤ⟦X⟧ := mk (fun i => if i = 0 then 0 else coeff i P / 3)
  obtain ⟨D, hD⟩ : ∃ D, B = 1 + C 9 * D := ⟨_, B_eq⟩
  have hP : ∀ i, coeff i P = if i < n then a i else 0 := by
    intro i; simp [P, Polynomial.coeff_coe, coeff_trunc, A]
  have hPU : P = 1 + C 3 * U := by
    ext i
    rw [map_add, coeff_C_mul, coeff_mk, coeff_one]
    split_ifs with h
    · subst h; rw [hP, if_pos hn]; simp [a_0]
    · simp only [zero_add]
      apply (Int.mul_ediv_cancel' _).symm
      rw [hP]; split_ifs with h2
      · exact (ih i h2).2 (by omega)
      · simp
  have hR : R = map (Int.castRingHom ℚ) P + X ^ n * S := by
    ext i
    rw [map_add, coeff_map, hP, coeff_X_pow_mul', R, coeff_mk]
    split_ifs with h1 h2 h2
    · omega
    · simp [(ih i h1).1]
    · simp [S, coeff_mk, show i - n + n = i by omega]
    · omega
  have hW : P ^ 3 * B = 1 + C 9 * ((U + C 3 * U ^ 2 + C 3 * U ^ 3) * (1 + C 9 * D) + D) := by
    rw [hPU, hD, C9]; simp only [map_ofNat]; ring
  have hF := congrArg (coeff n) F_eq
  rw [hR, coeff_one, if_neg (by omega)] at hF
  have hexp : (map (Int.castRingHom ℚ) P + X ^ n * S) ^ 3 * Bq =
      map (Int.castRingHom ℚ) (P ^ 3 * B) + X ^ n * (3 * (map (Int.castRingHom ℚ) P) ^ 2 * S * Bq)
      + X ^ n * (X ^ n * (S ^ 2 * (3 * map (Int.castRingHom ℚ) P + X ^ n * S) * Bq)) := by
    have : map (Int.castRingHom ℚ) B = Bq := by
      ext i; simp [B, Bq, bq]
    rw [map_mul, map_pow, this]; ring
  rw [hexp, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul', if_pos le_rfl, if_pos le_rfl,
    Nat.sub_self, coeff_X_pow_mul', if_neg (by omega), add_zero, coeff_map, hW, map_add, coeff_one,
    if_neg (by omega), zero_add, coeff_C_mul] at hF
  have h0 : coeff 0 (3 * (map (Int.castRingHom ℚ) P) ^ 2 * S * Bq) = 3 * r n := by
    simp [coeff_zero_eq_constantCoeff, S, Bq, bq0]
    left
    have hP0 : coeff 0 P = 1 := by rw [hP, if_pos hn]; exact a_0
    have : constantCoeff ((map (Int.castRingHom ℚ)) P) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, hP0]; simp
    rw [this, map_ofNat]; simp
  rw [h0] at hF
  set w := coeff n ((U + C 3 * U ^ 2 + C 3 * U ^ 3) * (1 + C 9 * D) + D)
  have hr : r n = ((-3 * w : ℤ) : ℚ) := by
    simp only [eq_intCast] at hF
    push_cast at hF ⊢; linarith
  have ha : a n = -3 * w := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show coef 3 (m+1) = _
    rw [coef_rec 3 (m+1) (by omega), sum_Icc_range]
    have hs : ∑ k ∈ Finset.range (m+1), (2 * ((k + 1 : ℕ) : ℤ) - 3 * ((m + 1 : ℕ) : ℤ)) * bco 3 (k + 1) *
        coef 3 (m + 1 - (k + 1)) = 3 * ((m + 1 : ℕ) : ℤ) * (-3 * w) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [show (3 * ((m:ℚ)+1) * (-3 * (w:ℚ))) = 3 * ((m:ℚ)+1) * r (m+1) by rw [hr]; push_cast; ring,
        r_rec m]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have := (ih (m - k) (by omega)).1
      rw [a] at this
      rw [← this, bq]
    rw [hs, Int.mul_ediv_cancel_left _ (by positivity)]
  refine ⟨by rw [hr, ha], fun _ => ⟨-w, by rw [ha]; ring⟩⟩

lemma key : A ^ 3 * B = 1 := by
  have hRA : map (Int.castRingHom ℚ) A = R := by
    ext i; simp [A, R, (integral i).1]
  have hB : map (Int.castRingHom ℚ) B = Bq := by
    ext i; simp [B, Bq, bq]
  ext i
  have := congrArg (coeff i) F_eq
  rw [← hRA, ← hB, ← map_pow, ← map_mul, coeff_map] at this
  apply Int.cast_injective (α := ℚ)
  simp only [eq_intCast] at this
  rw [this]; simp [coeff_one]

lemma part5 (n : ℕ) : (5 : ℤ) ∣ a (5 * n + 4) := by
  have hA : A = (A ^ 5) ^ 2 * (B * B * B) := by
    calc A = A * (A ^ 3 * B) ^ 3 := by rw [key]; ring
      _ = _ := by ring
  have h := congrArg (fun f => coeff (5 * n + 4) (map (Int.castRingHom (ZMod 5)) f)) hA
  simp only [map_mul, map_pow] at h
  rw [supp_mul _ _ (fun i => i % 5 = 0) (fun i => i % 5 ≠ 4) (fun i => i % 5 ≠ 4)
    (by intros; omega) ?_ ?_ _ (by omega)] at h
  · rw [coeff_map, A, coeff_mk] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h
  · rw [sq]
    exact supp_mul (map (Int.castRingHom (ZMod 5)) A ^ 5) (map (Int.castRingHom (ZMod 5)) A ^ 5) (fun i => i % 5 = 0) (fun i => i % 5 = 0) (fun i => i % 5 = 0)
      (by intros; omega) (fun i hi => frob_supp 5 _ i (by omega))
      (fun i hi => frob_supp 5 _ i (by omega))
  · have h2 := supp_mul _ _ _ _ (fun i => i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2) (by intros; omega) B5 B5
    exact supp_mul _ _ _ (fun i => i % 5 = 0 ∨ i % 5 = 1) _ (by intros; omega) h2 B5

lemma part7 (n : ℕ) : (7 : ℤ) ∣ a (7 * n + 5) := by
  have hA : A = A ^ 7 * (B * B) := by
    calc A = A * (A ^ 3 * B) ^ 2 := by rw [key]; ring
      _ = _ := by ring
  have h := congrArg (fun f => coeff (7 * n + 5) (map (Int.castRingHom (ZMod 7)) f)) hA
  simp only [map_mul, map_pow] at h
  rw [supp_mul _ _ (fun i => i % 7 = 0) (fun i => i % 7 ≠ 5) (fun i => i % 7 ≠ 5)
    (by intros; omega) (fun i hi => frob_supp 7 _ i (by omega)) ?_ _ (by omega)] at h
  · rw [coeff_map, A, coeff_mk] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h
  · exact supp_mul _ _ _ _ _ (by intros; omega) B7 B7

end OeisA193237Sol

theorem solution : type_of% @_root_.OeisA193237.a_dvd := by
  intro n
  exact ⟨OeisA193237Sol.part5 n, OeisA193237Sol.part7 n⟩
