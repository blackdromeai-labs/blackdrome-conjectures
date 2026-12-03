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
import Blackdrome.Statements.OEIS_A006472_1

namespace BdrA006472
open OeisA006472

lemma two_pow_dvd (k : ℕ) : 2 ^ k ∣ (k + 1).factorial * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 ∣ (k + 1) * (k + 1 + 1) := (Nat.even_mul_succ_self (k + 1)).two_dvd
    have heq : (k + 1 + 1).factorial * (k + 1).factorial
        = ((k + 1).factorial * k.factorial) * ((k + 1) * (k + 1 + 1)) := by
      simp only [Nat.factorial_succ]; ring
    rw [heq, pow_succ]
    exact Nat.mul_dvd_mul ih h2

lemma key (k : ℕ) : a (k + 1) * 2 ^ k = (k + 1).factorial * k.factorial := by
  unfold a
  simp only [Nat.add_sub_cancel]
  exact Nat.div_mul_cancel (two_pow_dvd k)

lemma rec_a (k : ℕ) : a (k + 2) * 2 = (k + 1) * (k + 2) * a (k + 1) := by
  have h1 := key (k + 1)
  have h0 := key k
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) k)
  calc a (k + 2) * 2 * 2 ^ k = a (k + 1 + 1) * 2 ^ (k + 1) := by ring
    _ = (k + 1 + 1).factorial * (k + 1).factorial := h1
    _ = (k + 1) * (k + 2) * ((k + 1).factorial * k.factorial) := by
      simp only [Nat.factorial_succ]; ring
    _ = _ := by rw [← h0]; ring

lemma four_dvd (m : ℕ) (hm : 5 ≤ m) : 4 ∣ a m := by
  induction m, hm using Nat.le_induction with
  | base => rw [a_5]; norm_num
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hr := rec_a k
    have h2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
    have h8 : 2 * 4 ∣ (k + 1) * (k + 2) * a (k + 1) := Nat.mul_dvd_mul h2 ih
    rw [← hr] at h8
    show 4 ∣ a (k + 2)
    omega

lemma prime_dir (p : ℕ) (hp : p.Prime) : p ∣ 2 * a (p - 1) + 4 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [show 2 - 1 = 1 from rfl, a_1]; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have := Fact.mk hp
  have hw := @ZMod.wilsons_lemma (k + 2) _
  rw [show k + 2 - 1 = k + 1 from rfl] at hw ⊢
  rw [← ZMod.natCast_eq_zero_iff]
  have hk : ((k : ℕ) : ZMod (k + 2)) + 2 = 0 := by
    have := ZMod.natCast_self (k + 2)
    push_cast at this
    exact this
  have hfac : (((k + 1).factorial : ℕ) : ZMod (k + 2))
      = ((k : ZMod (k + 2)) + 1) * ((k.factorial : ℕ) : ZMod (k + 2)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hF0 : ((k.factorial : ℕ) : ZMod (k + 2)) = 1 := by
    linear_combination hfac - hw + ((k.factorial : ℕ) : ZMod (k + 2)) * hk
  have hkey := congrArg (Nat.cast : ℕ → ZMod (k + 2)) (key k)
  push_cast at hkey
  have hpow : (2 : ZMod (k + 2)) ^ (k + 2) = 2 := ZMod.pow_card 2
  have h2ne : (2 : ZMod (k + 2)) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod (k + 2)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have : k = 0 := by omega
    subst this
    exact absurd hodd (by decide)
  have hmul : ((2 * a (k + 1) + 4 : ℕ) : ZMod (k + 2)) * (2 : ZMod (k + 2)) ^ k = 0 := by
    push_cast
    linear_combination 2 * hkey + 2 * ((k.factorial : ℕ) : ZMod (k + 2)) * hw
      - 2 * hF0 + hpow
  rcases mul_eq_zero.mp hmul with h | h
  · exact h
  · exact absurd h (pow_ne_zero k h2ne)

lemma composite_dir (n : ℕ) (hn : 1 < n) (hnp : ¬ n.Prime)
    (h : n ∣ 2 * a (n - 1) + 4) : False := by
  have honly : ∀ {q : ℕ}, q.Prime → q ∣ n → q = 2 := by
    intro q hq hqn
    by_contra hq2
    have hqlt : q < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqn)
      (fun e => hnp (e ▸ hq))
    have hqf : q ∣ (n - 1).factorial := Nat.dvd_factorial hq.pos (by omega)
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    subst hk
    have hkey := key k
    rw [show k + 2 - 1 = k + 1 from rfl] at hqf h
    have hq1 : q ∣ a (k + 1) * 2 ^ k := by
      rw [hkey]; exact Dvd.dvd.mul_right hqf _
    have hqa : q ∣ a (k + 1) := by
      rcases (Nat.Prime.dvd_mul hq).mp hq1 with h1 | h1
      · exact h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow h1)) hq2
    have hq4 : q ∣ 4 := by
      have h' := dvd_trans hqn h
      have : q ∣ 2 * a (k + 1) := Dvd.dvd.mul_left hqa 2
      exact (Nat.dvd_add_right this).mp h'
    have : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 by norm_num; exact hq4)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : n ≠ 0) honly
  obtain ⟨e, hpow⟩ : ∃ e, n = 2 ^ e := ⟨_, hpow⟩
  rcases e with _ | _ | _ | e
  · simp at hpow; omega
  · simp at hpow; subst hpow; exact hnp Nat.prime_two
  · norm_num at hpow; subst hpow
    rw [show 4 - 1 = 3 from rfl, a_3] at h
    norm_num at h
  · have h8 : 8 ∣ n := by
      rw [hpow, show e + 1 + 1 + 1 = e + 3 by ring, pow_add]
      exact Dvd.dvd.mul_left (by norm_num) _
    have hn8 : 8 ≤ n := Nat.le_of_dvd (by omega) h8
    have h4 := four_dvd (n - 1) (by omega)
    have := dvd_trans h8 h
    omega

end BdrA006472

theorem solution : type_of% @_root_.OeisA006472.dvd_iff_prime := by
  intro n hn
  constructor
  · intro h
    by_contra hnp
    exact BdrA006472.composite_dir n hn hnp h
  · exact BdrA006472.prime_dir n
