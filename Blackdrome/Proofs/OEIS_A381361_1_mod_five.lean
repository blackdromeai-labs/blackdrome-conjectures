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
import Blackdrome.Statements.OEIS_A381361_1

namespace BdrA381361

open OeisA381361

def G (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m : ℕ) : List ℤ :=
  (List.range m).foldl (fun l n => l ++ [f l n]) l0

theorem G_succ (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m : ℕ) :
    G f l0 (m + 1) = G f l0 m ++ [f (G f l0 m) m] := by
  simp [G, List.range_succ, List.foldl_append]

theorem G_length (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m : ℕ) :
    (G f l0 m).length = l0.length + m := by
  induction m with
  | zero => simp [G]
  | succ m ih => rw [G_succ]; simp [ih]; omega

theorem app_left (l : List ℤ) (x : ℤ) (k : ℕ) (h : k < l.length) : (l ++ [x])[k]! = l[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem app_last (l : List ℤ) (x : ℤ) : (l ++ [x])[l.length]! = x := by
  simp

theorem G_prefix (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m : ℕ) (k : ℕ) (h : k < l0.length + m) :
    (G f l0 (m + 1))[k]! = (G f l0 m)[k]! := by
  rw [G_succ, app_left]; rw [G_length]; exact h

theorem G_prefix_le (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m m' : ℕ) (hm : m ≤ m') (k : ℕ)
    (h : k < l0.length + m) : (G f l0 m')[k]! = (G f l0 m)[k]! := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ m' hm ih => rw [G_prefix _ _ _ _ (by omega), ih]

theorem G_last (f : List ℤ → ℕ → ℤ) (l0 : List ℤ) (m : ℕ) :
    (G f l0 (m + 1))[l0.length + m]! = f (G f l0 m) m := by
  rw [G_succ, ← G_length f l0 m, app_last]

def fB (l : List ℤ) (n : ℕ) : ℤ := 8 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * l[i]! * l[n - i]!

def LB (m : ℕ) : List ℤ := G fB [1, 2] m

def B (k : ℕ) : ℤ := (LB k)[k]!

theorem LB_get (m k : ℕ) (h : k < m + 2) : (LB m)[k]! = B k := by
  unfold B LB
  rw [← G_prefix_le fB [1, 2] m (m + k) (by omega) k (by simp; omega),
    G_prefix_le fB [1, 2] k (m + k) (by omega) k (by simp)]

theorem B_rec (n : ℕ) :
    B (n + 2) = 8 * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * B i * B (n - i) := by
  have h1 : B (n + 2) = (LB (n + 1))[n + 2]! := by
    unfold B LB; rw [G_prefix _ _ _ _ (by simp; omega)]
  have h2 : (LB (n + 1))[n + 2]! = fB (LB n) n := by
    have := G_last fB [1, 2] n
    simp only [List.length_cons, List.length_nil] at this
    unfold LB; rw [show n + 2 = 0 + 1 + 1 + n by omega, this]
  rw [h1, h2, fB]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [LB_get _ _ (by omega), LB_get _ _ (by omega)]

theorem betaList_eq (N : ℕ) : betaList N = LB (N - 1) := rfl

def fA (l : List ℤ) (i : ℕ) : ℤ :=
  (B (i + 1) - ∑ k ∈ Finset.Ico 1 (i + 1), ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2

def LA (m : ℕ) : List ℤ := G fA [1] m

def A (k : ℕ) : ℤ := (LA k)[k]!

theorem aList_eq_aux (N m : ℕ) (hm : m ≤ N) :
    (List.range m).foldl (fun (l : List ℤ) (i : ℕ) =>
      l ++ [((betaList N)[i + 1]! - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2]) [1] = LA m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    show _ = G fA [1] (m + 1)
    rw [G_succ]
    show _ = LA m ++ _
    simp only [List.foldl_cons, List.foldl_nil, fA]
    rw [betaList_eq, LB_get _ _ (by omega)]
    rfl

theorem a_eq (n : ℕ) : a n = A n := by
  unfold a aList A
  rw [aList_eq_aux n n le_rfl]

theorem LA_get (m k : ℕ) (h : k < m + 1) : (LA m)[k]! = A k := by
  unfold A LA
  rw [← G_prefix_le fA [1] m (m + k) (by omega) k (by simp; omega),
    G_prefix_le fA [1] k (m + k) (by omega) k (by simp)]

theorem A_rec (i : ℕ) :
    A (i + 1) = (B (i + 1) - ∑ k ∈ Finset.Ico 1 (i + 1),
      ((i + 1).choose k : ℤ) * A k * A (i + 1 - k)) / 2 := by
  have h := G_last fA [1] i
  rw [show [(1:ℤ)].length + i = i + 1 by simp; omega] at h
  have h1 : A (i + 1) = fA (LA i) i := h
  rw [h1, fA]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  rw [LA_get _ _ (by omega), LA_get _ _ (by omega)]

theorem B_small : ∀ m, 5 ≤ m → m ≤ 10 → (5 : ℤ) ∣ B m := by decide +kernel

theorem A_small : ∀ m, 5 ≤ m → m ≤ 10 → (5 : ℤ) ∣ A m := by decide +kernel

theorem B_five (m : ℕ) (hm : 5 ≤ m) : (5 : ℤ) ∣ B m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h10 : m ≤ 10
    · exact B_small m hm h10
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [B_rec]
    apply Dvd.dvd.mul_left
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases hi5 : 5 ≤ i
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (ih i (by omega) hi5) _) _
    · exact Dvd.dvd.mul_left (ih (n - i) (by omega) (by omega)) _

theorem B_even (n : ℕ) : (2 : ℤ) ∣ B (n + 2) := by
  rw [B_rec]; exact Dvd.dvd.mul_right (by norm_num) _

theorem S_even (m : ℕ) :
    (2 : ℤ) ∣ ∑ k ∈ Finset.Ico 1 m, (m.choose k : ℤ) * A k * A (m - k) := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
  push_cast
  apply Finset.sum_involution (fun k _ => m - k)
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [Nat.choose_symm (by omega), show m - (m - k) = k by omega, mul_right_comm]
    exact CharTwo.add_self_eq_zero _
  · intro k hk hne heq
    apply hne
    simp only [Finset.mem_Ico] at hk
    have hm : m = 2 * k := by omega
    have : (2 : ℕ) ∣ m.choose k := by
      rw [hm, ← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.two_dvd_centralBinom_of_one_le (by omega)
    obtain ⟨c, hc⟩ := this
    rw [hc]; push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]; ring
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega

theorem A_five (m : ℕ) (hm : 5 ≤ m) : (5 : ℤ) ∣ A m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h10 : m ≤ 10
    · exact A_small m hm h10
    obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
    rw [A_rec]
    have h5 : (5 : ℤ) ∣ B (i + 1) - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * A k * A (i + 1 - k) := by
      apply dvd_sub (B_five _ hm)
      apply Finset.dvd_sum
      intro k hk
      simp only [Finset.mem_Ico] at hk
      by_cases hk5 : 5 ≤ k
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (ih k (by omega) hk5) _) _
      · exact Dvd.dvd.mul_left (ih (i + 1 - k) (by omega) (by omega)) _
    have h2 : (2 : ℤ) ∣ B (i + 1) - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * A k * A (i + 1 - k) := by
      apply dvd_sub _ (S_even _)
      obtain ⟨j, hj⟩ : ∃ j, i + 1 = j + 2 := ⟨i - 1, by omega⟩
      rw [hj]; exact B_even j
    omega

end BdrA381361

theorem solution : type_of% @_root_.OeisA381361.mod_five := by
  intro n hn
  rw [BdrA381361.a_eq]
  exact (Int.modEq_zero_iff_dvd).mpr (BdrA381361.A_five n (by omega))
