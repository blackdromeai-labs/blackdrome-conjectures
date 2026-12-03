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
import Blackdrome.Statements.OEIS_A074882_1

namespace BdrSol

open Finset

def g (n N : ℕ) : ℕ := ((Finset.Ico 1 (1 + N)).filter (fun k => Nat.Coprime n k)).card

lemma g_split (n s d : ℕ) :
    g n (s + d) = g n s + ((Finset.Ico (1 + s) (1 + s + d)).filter (fun k => Nat.Coprime n k)).card := by
  unfold g
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
      show 1 + (s + d) = 1 + s + d by omega]
  · apply Finset.disjoint_filter_filter
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _

lemma block_le (n t d : ℕ) (hd : d ∣ n) :
    ((Finset.Ico t (t + d)).filter (fun k => Nat.Coprime n k)).card ≤ Nat.totient d := by
  rw [← Nat.filter_coprime_Ico_eq_totient d t]
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, Nat.Coprime.coprime_dvd_left hd hk.2⟩

lemma g_add_le (n s d : ℕ) (hd : d ∣ n) : g n (s + d) ≤ g n s + Nat.totient d := by
  rw [g_split]
  have := block_le n (1 + s) d hd
  omega

lemma g_sum_le (n : ℕ) (S : Finset ℕ) (hS : ∀ d ∈ S, d ∣ n) (b : ℕ) :
    g n (b + ∑ d ∈ S, d) ≤ g n b + ∑ d ∈ S, Nat.totient d := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have h1 := ih (fun d hd => hS d (Finset.mem_insert_of_mem hd)) b
    have h2 := g_add_le n (b + ∑ d ∈ S, d) x (hS x (Finset.mem_insert_self _ _))
    have : b + (x + ∑ d ∈ S, d) = b + ∑ d ∈ S, d + x := by ring
    rw [this]
    omega

theorem main (n : ℕ) (hn : 2 ≤ n) (h : ¬ IsPrimePow n) : OeisA074882.a n < n := by
  set p := n.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hn0 : n ≠ 0 := by omega
  set m := n / p ^ n.factorization p with hmdef
  have hmn : m ∣ n := Nat.ordCompl_dvd n p
  have hcop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn0
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hm1 : m ≠ 1 := by
    intro hm
    apply h
    have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
    have := Nat.ordProj_mul_ordCompl_eq_self n p
    rw [← hmdef, hm, mul_one] at this
    rw [isPrimePow_def]
    exact ⟨p, n.factorization p, hp.prime, hk, this⟩
  have hm0 : m ≠ 0 := by
    rintro hm; rw [hm] at hmn; exact hn0 (Nat.eq_zero_of_zero_dvd hmn)
  have hm2 : 2 ≤ m := (Nat.two_le_iff m).mpr ⟨hm0, hm1⟩
  have hpm : p ≤ m := by
    have h1 : p ≤ m.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime hm1).two_le ((Nat.minFac_dvd m).trans hmn)
    have h2 : m.minFac ≤ m := Nat.minFac_le (by omega)
    omega
  have hmne : m ≠ n := by
    intro he
    have : p ∣ m := he ▸ hpn
    have := Nat.Coprime.eq_one_of_dvd hcop this
    exact hp.one_lt.ne' this

  have hkey : g n (n + m) + 1 ≤ Nat.totient n + Nat.totient m := by
    rw [g_split]
    have hfirst : g n n = Nat.totient n := by
      unfold g; exact Nat.filter_coprime_Ico_eq_totient n 1
    rw [hfirst]
    have hsub : ((Finset.Ico (1 + n) (1 + n + m)).filter (fun k => Nat.Coprime n k)) ⊂
        ((Finset.Ico (1 + n) (1 + n + m)).filter (fun k => Nat.Coprime m k)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨n + p, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by have := hp.one_lt; omega, by omega⟩, ?_⟩
          obtain ⟨c, hc⟩ := hmn
          rw [hc, Nat.coprime_mul_left_add_right]
          exact hcop.symm
        · simp only [Finset.mem_filter, not_and]
          intro _ hc
          have h1 : p ∣ Nat.gcd n (n + p) := Nat.dvd_gcd hpn (dvd_add hpn dvd_rfl)
          rw [hc] at h1
          exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h1)
      · intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, Nat.Coprime.coprime_dvd_left hmn hk.2⟩
    have := Finset.card_lt_card hsub
    have h3 := Nat.filter_coprime_Ico_eq_totient m (1 + n)
    rw [h3] at this
    omega

  set S := (n.divisors.erase n).erase m with hS
  have hSd : ∀ d ∈ S, d ∣ n := by
    intro d hd
    simp only [hS, Finset.mem_erase, Nat.mem_divisors] at hd
    exact hd.2.2.1
  have hnmem : n ∈ n.divisors := Nat.mem_divisors_self n hn0
  have hmmem : m ∈ n.divisors.erase n := by
    simp [Finset.mem_erase, Nat.mem_divisors, hmne, hmn, hn0]
  have hsig : OeisA074882.sigma n = n + m + ∑ d ∈ S, d := by
    unfold OeisA074882.sigma
    rw [← Finset.add_sum_erase _ _ hnmem, ← Finset.add_sum_erase _ _ hmmem]
    ring
  have htot : n = Nat.totient n + Nat.totient m + ∑ d ∈ S, Nat.totient d := by
    conv_lhs => rw [← Nat.sum_totient n]
    rw [← Finset.add_sum_erase _ _ hnmem, ← Finset.add_sum_erase _ _ hmmem]
    ring
  have ha : OeisA074882.a n = g n (OeisA074882.sigma n) := by
    unfold OeisA074882.a g
    congr 1
    congr 1
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have := g_sum_le n S hSd (n + m)
  rw [ha, hsig]
  omega

end BdrSol

theorem solution : type_of% @_root_.OeisA074882.a_lt_of_not_primePow := by
  intro n hn h
  exact BdrSol.main n hn h
