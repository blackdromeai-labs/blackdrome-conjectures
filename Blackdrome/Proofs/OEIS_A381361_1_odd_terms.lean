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

open Finset

lemma get_app (l : List ℤ) (x : ℤ) (i : ℕ) :
    (l ++ [x])[i]! = if i < l.length then l[i]! else if i = l.length then x else 0 := by
  split_ifs with h1 h2
  · rw [getElem!_pos (l ++ [x]) i (by simp; omega), getElem!_pos l i h1]
    simp [List.getElem_append_left h1]
  · subst h2; simp
  · rw [getElem!_neg (l ++ [x]) i (by simp; omega)]
    rfl

lemma beta_inv (s : List ℤ → ℕ → ℤ) (m : ℕ) :
    2 ≤ ((List.range m).foldl (fun l n => l ++ [8 * s l n]) [1, 2]).length ∧
    ((List.range m).foldl (fun l n => l ++ [8 * s l n]) [1, 2])[1]! = 2 ∧
    ∀ i, 2 ≤ i → (4:ℤ) ∣ ((List.range m).foldl (fun l n => l ++ [8 * s l n]) [1, 2])[i]! := by
  induction m with
  | zero =>
    refine ⟨by simp, rfl, ?_⟩
    intro i hi
    rw [getElem!_neg _ i (by simp; omega)]
    exact ⟨0, rfl⟩
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3⟩ := ih
    set l := (List.range m).foldl (fun l n => l ++ [8 * s l n]) [1, 2]
    refine ⟨by simp; omega, ?_, ?_⟩
    · rw [get_app, if_pos (by omega)]; exact h2
    · intro i hi
      rw [get_app]
      split_ifs
      · exact h3 i hi
      · exact ⟨2 * s l m, by ring⟩
      · exact ⟨0, rfl⟩

lemma choose_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Ico 1 n, (n.choose k : ℤ) = 2 ^ n - 2 := by
  have h := Nat.sum_range_choose n
  have h2 : ((∑ k ∈ range (n + 1), n.choose k : ℕ) : ℤ) = 2 ^ n := by exact_mod_cast h
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h2
  push_cast at h2
  simp at h2
  linarith

lemma key (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℤ) (hf : ∀ k, 1 ≤ k → k < n → Odd (f k)) :
    ∃ q, ∑ k ∈ Ico 1 n, (n.choose k : ℤ) * f k * f (n - k) = 4 * q + 2 := by
  set F : ℕ → ℤ := fun k => (n.choose k : ℤ) * (f k * f (n - k) - 1) with hF
  have hsplit : ∑ k ∈ Ico 1 n, (n.choose k : ℤ) * f k * f (n - k)
      = ∑ k ∈ Ico 1 n, (n.choose k : ℤ) + ∑ k ∈ Ico 1 n, F k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hF]; ring
  have hg : ∀ k ∈ Ico 1 n, 2 ∣ f k * f (n - k) - 1 := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    obtain ⟨a, ha⟩ := hf k hk.1 hk.2
    obtain ⟨b, hb⟩ := hf (n - k) (by omega) (by omega)
    exact ⟨2 * a * b + a + b, by rw [ha, hb]; ring⟩
  have hB : (4:ℤ) ∣ ∑ k ∈ Ico 1 n, F k := by
    show ((4:ℕ):ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    refine Finset.sum_involution (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hk' := Finset.mem_Ico.mp hk
      have e1 : F (n - k) = F k := by
        simp only [hF]
        rw [Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), mul_comm (f (n - k))]
      rw [e1]
      obtain ⟨r, hr⟩ := hg k hk
      exact ⟨(n.choose k : ℤ) * r, by push_cast; simp only [hF]; rw [hr]; ring⟩
    · intro k hk hne heq
      apply hne
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hk' := Finset.mem_Ico.mp hk
      have hn2 : n = 2 * k := by omega
      have hc : 2 ∣ n.choose k := by
        rw [hn2, ← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.two_dvd_centralBinom_of_one_le hk'.1
      have hc' : (2 : ℤ) ∣ (n.choose k : ℤ) := by exact_mod_cast hc
      simp only [hF]
      have := mul_dvd_mul hc' (hg k hk)
      push_cast
      exact (by norm_num : (4:ℤ) = 2 * 2) ▸ this
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
  obtain ⟨p, hp⟩ := hB
  have hc := choose_sum n (by omega)
  obtain ⟨t, ht⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  refine ⟨2 ^ t - 1 + p, ?_⟩
  rw [hsplit, hc, hp, ht, pow_add]
  ring

lemma a_inv (B : List ℤ) (hB1 : B[1]! = 2) (hB : ∀ i, 2 ≤ i → (4:ℤ) ∣ B[i]!) (m : ℕ) :
    ((List.range m).foldl (fun (l : List ℤ) (i : ℕ) =>
      l ++ [(B[i + 1]! - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2]) [1]).length = m + 1 ∧
    ∀ j, 1 ≤ j → j ≤ m → Odd ((List.range m).foldl (fun (l : List ℤ) (i : ℕ) =>
      l ++ [(B[i + 1]! - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2]) [1])[j]! := by
  induction m with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro j h1 h2; omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih
    set l := (List.range m).foldl (fun (l : List ℤ) (i : ℕ) =>
      l ++ [(B[i + 1]! - ∑ k ∈ Finset.Ico 1 (i + 1),
        ((i + 1).choose k : ℤ) * l[k]! * l[i + 1 - k]!) / 2]) [1]
    refine ⟨by simp [h1], ?_⟩
    intro j hj1 hj2
    rw [get_app]
    split_ifs with c1 c2
    · exact h2 j hj1 (by omega)
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [zero_add, Finset.Ico_self, Finset.sum_empty, hB1]
        exact ⟨0, rfl⟩
      · obtain ⟨q, hq⟩ := key (m + 1) (by omega) (fun k => l[k]!)
          (fun k hk1 hk2 => h2 k hk1 (by omega))
        obtain ⟨p, hp⟩ := hB (m + 1) (by omega)
        rw [hq, hp]
        exact ⟨p - q - 1, by omega⟩
    · omega

theorem main (n : ℕ) : Odd (OeisA381361.a n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [OeisA381361.a_0]; exact odd_one
  · have hb := beta_inv (fun (l : List ℤ) (n : ℕ) =>
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℤ) * l[i]! * l[n - i]!) (n - 1)
    have := (a_inv (OeisA381361.betaList n) hb.2.1 hb.2.2 n).2 n hn le_rfl
    exact this

end BdrA381361

theorem solution : type_of% @_root_.OeisA381361.odd_terms := by
  intro n
  exact BdrA381361.main n
