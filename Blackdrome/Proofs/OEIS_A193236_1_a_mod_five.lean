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
import Blackdrome.Statements.OEIS_A193236_1

open PowerSeries Finset

namespace BdrA193236

noncomputable def T : PowerSeries ℤ := PowerSeries.mk (fun k => OeisA193236.tc k)

noncomputable def u : PowerSeries ℤ := PowerSeries.mk (fun k => if k = 0 then 0 else -(OeisA193236.tc k) / 9)

lemma tc_zero : OeisA193236.tc 0 = 1 := by simp [OeisA193236.tc]

lemma nine_dvd_tc (k : ℕ) (hk : k ≠ 0) : (9 : ℤ) ∣ OeisA193236.tc k := by
  unfold OeisA193236.tc
  simp only
  split_ifs with h
  · generalize (Nat.sqrt (8 * k + 1) - 1) / 2 = m at h ⊢
    have hm : m ≠ 0 := by
      rintro h0; rw [h0] at h; simp at h; exact hk h.symm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rcases j with _ | j
    · norm_num
    · refine Dvd.dvd.mul_right ?_ _
      rw [pow_succ, pow_succ]
      exact ⟨(-3) ^ j, by ring⟩
  · simp

lemma T_eq : T = 1 - 9 * u := by
  ext k
  simp only [T, u, coeff_mk, map_sub, coeff_one, map_mul]
  rw [show (9 : PowerSeries ℤ) = C (9 : ℤ) by simp, coeff_C_mul, coeff_mk]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [tc_zero]
  · simp only [hk, if_false]
    obtain ⟨c, hc⟩ := nine_dvd_tc k hk
    rw [hc, show -(9 * c) = 9 * (-c) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring

lemma u_X_dvd : (X : PowerSeries ℤ) ∣ u := by
  rw [← pow_one X, X_pow_dvd_iff]
  intro m hm
  have : m = 0 := by omega
  subst this; simp [u]

noncomputable def G (B : PowerSeries ℤ) : PowerSeries ℤ := u * (1 + 3 * B) ^ 3 - 3 * B ^ 2 - 3 * B ^ 3

noncomputable def Bc : ℕ → ℤ
  | n => if n = 0 then 0 else
      coeff n (G (PowerSeries.mk (fun i => if h : i < n then Bc i else 0)))
decreasing_by exact h

lemma X_dvd_G (P : PowerSeries ℤ) (hP : X ∣ P) : X ∣ G P := by
  obtain ⟨p, rfl⟩ := hP; obtain ⟨v, hv⟩ := u_X_dvd
  unfold G; rw [hv]; exact ⟨v * (1 + 3 * (X * p)) ^ 3 - 3 * X * p ^ 2 - 3 * X ^ 2 * p ^ 3, by ring⟩

lemma G_congr (n : ℕ) (B P : PowerSeries ℤ) (hB : X ∣ B) (hP : X ∣ P) (h : X ^ n ∣ B - P) :
    X ^ (n + 1) ∣ G B - G P := by
  have e : G B - G P = (B - P) * (u * (3 * ((1 + 3 * B) ^ 2 + (1 + 3 * B) * (1 + 3 * P) + (1 + 3 * P) ^ 2))
      - 3 * (B + P) - 3 * (B ^ 2 + B * P + P ^ 2)) := by unfold G; ring
  rw [e, pow_succ]
  apply mul_dvd_mul h
  obtain ⟨b, rfl⟩ := hB; obtain ⟨p, rfl⟩ := hP; obtain ⟨v, hv⟩ := u_X_dvd
  rw [hv]
  exact ⟨v * (3 * ((1 + 3 * (X * b)) ^ 2 + (1 + 3 * (X * b)) * (1 + 3 * (X * p)) + (1 + 3 * (X * p)) ^ 2))
      - 3 * (b + p) - 3 * X * (b ^ 2 + b * p + p ^ 2), by ring⟩

noncomputable def B : PowerSeries ℤ := PowerSeries.mk Bc

lemma Bc_zero : Bc 0 = 0 := by rw [Bc]; simp

lemma X_dvd_B : (X : PowerSeries ℤ) ∣ B := by
  rw [← pow_one X, X_pow_dvd_iff]; intro m hm
  obtain rfl : m = 0 := by omega
  simp [B, Bc_zero]

lemma B_fix : B = G B := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · have := X_dvd_G B X_dvd_B
    rw [← pow_one X, X_pow_dvd_iff] at this
    rw [this 0 (by norm_num)]; simp [B, Bc_zero]
  · set P := PowerSeries.mk (fun i => if h : i < n then Bc i else 0) with hPdef
    have h1 : coeff n B = coeff n (G P) := by
      simp only [B, coeff_mk]; rw [Bc]; simp [hn, hPdef]
    have hP : X ∣ P := by
      rw [← pow_one X, X_pow_dvd_iff]; intro m hm
      obtain rfl : m = 0 := by omega
      simp [P, Bc_zero]
    have hBP : X ^ n ∣ B - P := by
      rw [X_pow_dvd_iff]; intro m hm
      simp [B, P, hm]
    have := G_congr n B P X_dvd_B hP hBP
    rw [X_pow_dvd_iff] at this
    have := this n (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [h1, this]

noncomputable def A : PowerSeries ℤ := 1 + 3 * B

lemma A_cube : A ^ 3 * T = 1 := by
  have hfix := B_fix
  unfold G at hfix
  rw [T_eq, A]
  linear_combination 9 * hfix

noncomputable def th (f : PowerSeries ℤ) : PowerSeries ℤ := PowerSeries.mk (fun n => (n : ℤ) * coeff n f)

lemma th_mul (f g : PowerSeries ℤ) : th (f * g) = th f * g + f * th g := by
  ext n
  simp only [th, coeff_mk, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = n := by simpa using hx
  rw [← hx']; push_cast; ring

lemma th_one : th 1 = 0 := by
  ext n; simp only [th, coeff_mk, coeff_one, map_zero]; split_ifs with h <;> simp [h]

lemma A_ne_zero : A ≠ 0 := by
  intro h0
  have := congrArg (coeff 0) h0
  simp [A, B, Bc_zero] at this

lemma E_zero : T * th A + T * th A + T * th A + th T * A = 0 := by
  have h := congrArg th A_cube
  rw [th_one, pow_succ, pow_succ, pow_one, th_mul, th_mul, th_mul] at h
  have h2 : A ^ 2 * (T * th A + T * th A + T * th A + th T * A) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h3) A_ne_zero
  · exact h3

lemma key (n : ℕ) : ∑ k ∈ Finset.range (n + 1),
    (3 * ((n - k : ℕ) : ℤ) + k) * OeisA193236.tc k * coeff (n - k) A = 0 := by
  have hE := congrArg (coeff n) E_zero
  simp only [map_add, coeff_mul, th, coeff_mk, map_zero, T] at hE
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib] at hE
  rw [← hE]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma recur (n : ℕ) : ∑ k ∈ Finset.Icc (1 : ℕ) n,
    (-1 * (k : ℤ) - 3 * ((n : ℤ) - (k : ℤ))) * OeisA193236.tc k * coeff (n - k) A
      = ((3 * n : ℕ) : ℤ) * coeff n A := by
  have h := key n
  rw [Finset.sum_range_succ'] at h
  have hI : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, tc_zero, Nat.sub_zero, CharP.cast_eq_zero, add_zero, mul_one] at h ⊢
  have : ∑ k ∈ Finset.range n, (-1 * ((1 + k : ℕ) : ℤ) - 3 * ((n : ℤ) - ((1 + k : ℕ) : ℤ))) *
      OeisA193236.tc (1 + k) * coeff (n - (1 + k)) A =
      -∑ k ∈ Finset.range n, (3 * ((n - (k + 1) : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ)) *
        OeisA193236.tc (k + 1) * coeff (n - (k + 1)) A := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [add_comm 1 k, Nat.cast_sub (by omega : k + 1 ≤ n)]
    push_cast; ring
  rw [this]
  push_cast at h ⊢
  linear_combination -h

lemma coeffs_eq (N : ℕ) : OeisA193236.coeffs N = (List.range (N + 1)).map (fun i => coeff i A) := by
  induction N with
  | zero =>
    simp [OeisA193236.coeffs, A]
    right; rw [← coeff_zero_eq_constantCoeff_apply]; simp [B, Bc_zero]
  | succ N ih =>
    unfold OeisA193236.coeffs at ih ⊢
    rw [List.range_succ (n := N), List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [List.range_succ (n := N + 1), List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hs : ∀ k ∈ Finset.Icc (1 : ℕ) (N + 1),
        (-1 * (k : ℤ) - 3 * (((N + 1 : ℕ) : ℤ) - (k : ℤ))) * OeisA193236.tc k *
          ((List.range (N + 1)).map (fun i => coeff i A)).getD (N + 1 - k) 0 =
        (-1 * (k : ℤ) - 3 * (((N + 1 : ℕ) : ℤ) - (k : ℤ))) * OeisA193236.tc k * coeff (N + 1 - k) A := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    rw [Finset.sum_congr rfl hs, recur, Int.mul_ediv_cancel_left]
    omega

lemma a_eq (n : ℕ) : OeisA193236.a n = coeff n A := by
  rw [OeisA193236.a, coeffs_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

open Pointwise in
def supp (S : Finset (ZMod 5)) (f : PowerSeries (ZMod 5)) : Prop :=
  ∀ n, coeff n f ≠ 0 → ((n : ℕ) : ZMod 5) ∈ S

open Pointwise in
lemma supp_mul {S S' : Finset (ZMod 5)} {f g : PowerSeries (ZMod 5)} (hf : supp S f) (hg : supp S' g) :
    supp (S + S') (f * g) := by
  intro n hn
  rw [coeff_mul] at hn
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 := hf p.1 (left_ne_zero_of_mul hne)
  have h2 := hg p.2 (right_ne_zero_of_mul hne)
  have hp' : p.1 + p.2 = n := by simpa using hp
  rw [← hp', Nat.cast_add]
  exact Finset.add_mem_add h1 h2

noncomputable def Ab : PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5)) A
noncomputable def Tb : PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5)) T

lemma cube_b : Ab ^ 3 * Tb = 1 := by
  rw [Ab, Tb, ← map_pow, ← map_mul, A_cube, map_one]

lemma tri_key : ∀ x y : ZMod 5, 2 * y = x * (x + 1) → 2 * x + 1 ≠ 0 → y ∈ ({0, 1} : Finset (ZMod 5)) := by
  decide

lemma supp_T : supp {0, 1} Tb := by
  intro n hn
  simp only [Tb, coeff_map, T, coeff_mk, eq_intCast] at hn
  unfold OeisA193236.tc at hn
  simp only at hn
  split_ifs at hn with h
  · generalize (Nat.sqrt (8 * n + 1) - 1) / 2 = m at h hn
    have h2 : 2 * n = m * (m + 1) := by
      rw [← h]; exact (Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd)
    have h2' : (2 : ZMod 5) * (n : ZMod 5) = (m : ZMod 5) * ((m : ZMod 5) + 1) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 5) h2
    push_cast at hn
    exact tri_key _ _ h2' (right_ne_zero_of_mul hn)
  · simp at hn

lemma frob (f : PowerSeries (ZMod 5)) : supp {0} (f ^ 5) := by
  intro n hn
  have e : coeff n (f ^ 5) = Polynomial.coeff ((trunc (n + 1) f) ^ 5) n := by
    rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self n), ← trunc_trunc_pow,
      coeff_coe_trunc_of_lt (Nat.lt_succ_self n), ← Polynomial.coe_pow, Polynomial.coeff_coe]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [e, ← ZMod.expand_card, Polynomial.coeff_expand (by norm_num)] at hn
  split_ifs at hn with h
  · simp only [Finset.mem_singleton]
    obtain ⟨k, rfl⟩ := h
    push_cast
    rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]
  · exact absurd rfl hn

lemma supp_A : supp {0, 1, 2, 3} Ab := by
  have e : Ab = Ab ^ 5 * Ab ^ 5 * Tb * Tb * Tb := by
    linear_combination (-(Ab * ((Ab ^ 3 * Tb) ^ 2 + Ab ^ 3 * Tb + 1))) * cube_b
  have h := supp_mul (supp_mul (supp_mul (supp_mul (frob Ab) (frob Ab)) supp_T) supp_T) supp_T
  rw [← e] at h
  intro n hn
  have := h n hn
  revert this
  generalize ((n : ℕ) : ZMod 5) = x
  decide +revert

end BdrA193236

theorem solution : type_of% @_root_.OeisA193236.a_mod_five := by
  intro n
  rw [BdrA193236.a_eq, Int.ModEq]
  have h : ((coeff (5 * n + 4) BdrA193236.A : ℤ) : ZMod 5) = 0 := by
    by_contra hne
    have := BdrA193236.supp_A (5 * n + 4) (by simpa [BdrA193236.Ab, coeff_map] using hne)
    push_cast at this
    revert this
    rw [show (5 : ZMod 5) = 0 from rfl, zero_mul, zero_add]
    decide
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  simp only [Int.zero_emod]
  exact Int.emod_eq_zero_of_dvd h
