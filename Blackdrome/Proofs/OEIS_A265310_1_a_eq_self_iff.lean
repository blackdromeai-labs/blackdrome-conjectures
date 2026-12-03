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
import Blackdrome.Statements.OEIS_A265310_1

open Finset

namespace BdSol

def P (n : ℕ) : ℕ := ∏ d ∈ Nat.divisors n, d

lemma a_def (n : ℕ) : OeisA265310.a n =
    ((List.range' 1 n).find? (fun (k : ℕ) => k.factorial % P n == 0)).getD n := rfl

lemma char (n : ℕ) (hn : 2 ≤ n) : OeisA265310.a n = n ↔ ¬ P n ∣ (n-1).factorial := by
  rw [a_def]
  constructor
  · intro h hd
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsplit : List.range' 1 (m + 2) = List.range' 1 (m + 1) ++ [1 + 1 * (m + 1)] :=
      List.range'_concat
    rw [hsplit, List.find?_append] at h
    have hsome : ((List.range' 1 (m + 1)).find?
        (fun (k : ℕ) => k.factorial % P (m+2) == 0)).isSome := by
      rw [List.find?_isSome]
      refine ⟨m + 1, ?_, ?_⟩
      · rw [List.mem_range'_1]; omega
      · simp only [beq_iff_eq]
        exact Nat.mod_eq_zero_of_dvd (by simpa using hd)
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hsome
    rw [hk] at h
    simp only [Option.some_or, Option.getD_some] at h
    have := List.mem_of_find?_eq_some hk
    rw [List.mem_range'_1] at this
    omega
  · intro h
    by_contra hne
    cases hf : (List.range' 1 n).find? (fun (k : ℕ) => k.factorial % P n == 0) with
    | none => rw [hf] at hne; simp at hne
    | some k =>
      rw [hf] at hne
      simp only [Option.getD_some] at hne
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      rw [List.mem_range'_1] at hm
      simp only [beq_iff_eq] at hp
      apply h
      exact dvd_trans (Nat.dvd_of_mod_eq_zero hp) (Nat.factorial_dvd_factorial (by omega))

lemma dvd_of_pair (n x y : ℕ) (hn : 2 ≤ n) (hx1 : 1 ≤ x) (hxn : x < n) (hy1 : 1 ≤ y)
    (hyn : y < n) (hxy : x ≠ y) (hxd : ¬ x ∣ n) (hyd : ¬ y ∣ n) (hdiv : n ∣ x * y) :
    P n ∣ (n-1).factorial := by
  have hn0 : n ≠ 0 := by omega
  have hP : P n = n * ∏ d ∈ n.properDivisors, d := by
    unfold P
    rw [← Nat.insert_self_properDivisors hn0, Finset.prod_insert Nat.self_notMem_properDivisors]
  have hfac : (n-1).factorial = ∏ k ∈ Ico 1 n, k := by
    rw [← Finset.prod_Ico_id_eq_factorial]; congr 2; omega
  have hxQ : x ∉ insert y n.properDivisors := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hxy, fun h => hxd (Nat.mem_properDivisors.1 h).1⟩
  have hyQ : y ∉ n.properDivisors := fun h => hyd (Nat.mem_properDivisors.1 h).1
  have hsub : insert x (insert y n.properDivisors) ⊆ Ico 1 n := by
    intro k hk
    rw [Finset.mem_insert, Finset.mem_insert] at hk
    rw [Finset.mem_Ico]
    rcases hk with rfl | rfl | hk
    · omega
    · omega
    · rw [Nat.mem_properDivisors] at hk
      exact ⟨Nat.pos_of_dvd_of_pos hk.1 (by omega), hk.2⟩
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun k => k) hsub
  rw [Finset.prod_insert hxQ, Finset.prod_insert hyQ] at h1
  rw [hP, hfac]
  refine dvd_trans ?_ h1
  rw [← mul_assoc]
  exact mul_dvd_mul_right hdiv _

lemma not_dvd_aux (a b : ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b) : ¬ (a-1)*b ∣ a*b := by
  intro h
  have h2 := Nat.dvd_of_mul_dvd_mul_right (by omega) h
  obtain ⟨c, hc⟩ := h2
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith

lemma dvd_of_ab (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a ≠ b) :
    P (a*b) ∣ (a*b-1).factorial := by
  apply dvd_of_pair (a*b) ((a-1)*b) (a*(b-1)) (by nlinarith)
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    intro h
    apply hab
    have : a' = b' := by nlinarith
    omega
  · exact not_dvd_aux a b ha (by omega)
  · rw [mul_comm a b, mul_comm a (b-1)]
    exact not_dvd_aux b a hb (by omega)
  · exact ⟨(a-1)*(b-1), by ring⟩

lemma dvd_of_sq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    P (p*p) ∣ (p*p-1).factorial := by
  apply dvd_of_pair (p*p) (2*p) (3*p) (by nlinarith) (by omega) (by nlinarith) (by omega)
    (by nlinarith) (by omega)
  · intro h
    have := Nat.dvd_of_mul_dvd_mul_right (by omega) h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 this
    omega
  · intro h
    have := Nat.dvd_of_mul_dvd_mul_right (by omega) h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this
    omega
  · exact ⟨6, by ring⟩

lemma main (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) (h2p : ∀ p, p.Prime → n ≠ 2 * p)
    (h8 : n ≠ 8) (h9 : n ≠ 9) (h16 : n ≠ 16) : P n ∣ (n-1).factorial := by
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hn1
  have hp2 := hp.two_le
  set m := n / p with hmdef
  have hnm : n = p * m := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  have hpm : p ≤ m := Nat.minFac_le_div (by omega) hnp
  by_cases hp3 : 3 ≤ p
  · rcases Nat.lt_or_ge p m with hlt | hge
    · rw [hnm]; exact dvd_of_ab p m hp3 (by omega) (by omega)
    · have hmp : m = p := by omega
      rw [hmp] at hnm
      have hp4 : p ≠ 4 := by rintro h; rw [h] at hp; norm_num at hp
      have hp3' : p ≠ 3 := by rintro h; rw [h] at hnm; omega
      rw [hnm]; exact dvd_of_sq p hp (by omega)
  · have hp2' : p = 2 := by omega
    rw [hp2'] at hnm
    have hmnp : ¬ m.Prime := fun h => h2p m h hnm
    have hm2 : 2 ≤ m := by omega
    have hm1 : m ≠ 1 := by omega
    set q := m.minFac with hqdef
    have hq : q.Prime := Nat.minFac_prime hm1
    have hq2 := hq.two_le
    set r := m / q with hrdef
    have hmq : m = q * r := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have hqr : q ≤ r := Nat.minFac_le_div (by omega) hmnp
    by_cases hq3 : 3 ≤ q
    · have : n = q * (2 * r) := by rw [hnm, hmq]; ring
      rw [this]; exact dvd_of_ab q (2*r) hq3 (by omega) (by omega)
    · have hq2' : q = 2 := by omega
      have : n = 4 * r := by rw [hnm, hmq, hq2']; ring
      have hr2 : r ≠ 2 := by rintro h; rw [h] at this; omega
      have hr4 : r ≠ 4 := by rintro h; rw [h] at this; omega
      rw [this]; exact dvd_of_ab 4 r (by norm_num) (by omega) (by omega)

lemma not_dvd_2p (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : ¬ P (2*p) ∣ (2*p-1).factorial := by
  intro h
  have hsub : ({p, 2*p} : Finset ℕ) ⊆ Nat.divisors (2*p) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Nat.mem_divisors]
    rcases hk with rfl | rfl
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun k => k) hsub
  rw [Finset.prod_pair (by omega)] at h1
  have h2 : p ^ 2 ∣ (2*p-1).factorial :=
    dvd_trans ⟨2, by ring⟩ (dvd_trans h1 h)
  rw [hp.pow_dvd_factorial_iff (b := 2)] at h2
  · simp at h2
    have : (2*p-1)/p < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega
  · apply Nat.log_lt_of_lt_pow (by omega)
    have : 3 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp3
    omega

end BdSol

open BdSol in
theorem solution : type_of% @_root_.OeisA265310.a_eq_self_iff := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this; simp [OeisA265310.a_1]
  rw [char n h]
  constructor
  · intro hnd
    by_contra hc
    simp only [not_or, not_exists, not_and] at hc
    obtain ⟨hnp, h2p, h1, h8, h9⟩ := hc
    by_cases h16 : n = 16
    · subst h16
      exact (char 16 (by norm_num)).not.mp (by rw [OeisA265310.a_16]; norm_num) hnd
    exact hnd (main n h hnp h2p h8 h9 h16)
  · rintro (hp | ⟨p, hp, rfl⟩ | rfl | rfl | rfl)
    · intro hd
      have : n ∣ P n := Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n (by omega))
      have := (Nat.Prime.dvd_factorial hp).1 (dvd_trans this hd)
      omega
    · by_cases hp2 : p = 2
      · subst hp2
        exact (char 4 (by norm_num)).mp OeisA265310.a_4
      · exact not_dvd_2p p hp (by have := hp.two_le; omega)
    · omega
    · exact (char 8 (by norm_num)).mp OeisA265310.a_8
    · exact (char 9 (by norm_num)).mp OeisA265310.a_9
