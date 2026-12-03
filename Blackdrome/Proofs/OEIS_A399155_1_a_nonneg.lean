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
import Blackdrome.Statements.OEIS_A399155_1

namespace OeisA399155Sol
open OeisA399155

lemma steps_true_succ (fuel n : ℕ) (h : n ≠ 0) : steps true (fuel + 1) n =
    1 + steps true fuel (n - n.primeFactorsList.getLastD 1) := by simp [steps, h]

lemma steps_false_succ (fuel n : ℕ) (h : n ≠ 0) : steps false (fuel + 1) n =
    1 + steps false fuel (n - n.minFac) := by simp [steps, h]

lemma bigP (m : ℕ) (hm : 2 ≤ m) :
    (m.primeFactorsList.getLastD 1).Prime ∧ m.primeFactorsList.getLastD 1 ∣ m := by
  have hne : m.primeFactorsList ≠ [] := by
    intro h
    rw [Nat.primeFactorsList_eq_nil] at h
    omega
  have hmem : m.primeFactorsList.getLastD 1 ∈ m.primeFactorsList := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
    exact List.getLast_mem hne
  exact ⟨Nat.prime_of_mem_primeFactorsList hmem, Nat.dvd_of_mem_primeFactorsList hmem⟩

lemma sub_ne_one (m P : ℕ) (hP : P.Prime) (hd : P ∣ m) : m - P ≠ 1 := by
  intro h
  have : P ∣ m - P := Nat.dvd_sub hd dvd_rfl
  rw [h] at this
  exact hP.ne_one (Nat.dvd_one.mp this)

lemma g_le : ∀ fuel m, m ≠ 1 → steps true fuel m ≤ m / 2 := by
  intro fuel
  induction fuel with
  | zero => intro m _; simp [steps]
  | succ k ih =>
    intro m hm1
    rcases eq_or_ne m 0 with h0 | h0
    · subst h0; simp [steps]
    · rw [steps_true_succ _ _ h0]
      have hm : 2 ≤ m := by omega
      obtain ⟨hP, hd⟩ := bigP m hm
      have h2 := hP.two_le
      have hle := Nat.le_of_dvd (by omega) hd
      have := ih _ (sub_ne_one m _ hP hd)
      omega

lemma f_even : ∀ fuel m, Even m → m / 2 ≤ fuel → steps false fuel m = m / 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m he h
    obtain ⟨r, hr⟩ := he
    simp [steps]; omega
  | succ k ih =>
    intro m he h
    rcases eq_or_ne m 0 with h0 | h0
    · subst h0; simp [steps]
    · rw [steps_false_succ _ _ h0]
      have h2 : m.minFac = 2 := Nat.minFac_eq_two_iff m |>.mpr (even_iff_two_dvd.mp he)
      rw [h2]
      obtain ⟨r, hr⟩ := he
      have := ih (m - 2) ⟨r - 1, by omega⟩ (by omega)
      omega

theorem main (n : ℕ) (hn : 2 ≤ n) : 0 ≤ a n := by
  unfold a
  have key : steps true n n ≤ steps false n n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [f_even n n he (by omega)]
      exact g_le n n (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [steps_true_succ _ _ (by omega), steps_false_succ _ _ (by omega)]
      obtain ⟨hP, hd⟩ := bigP (k + 1) hn
      have hpo : Odd (k + 1).minFac := Odd.of_dvd_nat ho (Nat.minFac_dvd _)
      have hple : (k + 1).minFac ≤ k + 1 := Nat.minFac_le (by omega)
      have hpP := Nat.minFac_le_of_dvd hP.two_le hd
      have hPle := Nat.le_of_dvd (by omega) hd
      have hev : Even (k + 1 - (k + 1).minFac) := Nat.Odd.sub_odd ho hpo
      have hp2 : 1 ≤ (k + 1).minFac := hpo.pos
      rw [f_even k _ hev (by omega)]
      have := g_le k _ (sub_ne_one _ _ hP hd)
      omega
  omega

end OeisA399155Sol

theorem solution : type_of% @_root_.OeisA399155.a_nonneg := by
  intro n hn
  exact OeisA399155Sol.main n hn
