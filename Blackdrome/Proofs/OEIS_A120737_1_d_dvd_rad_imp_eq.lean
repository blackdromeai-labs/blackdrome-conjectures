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
import Blackdrome.Statements.OEIS_A120737_1

theorem solution : type_of% @_root_.OeisA120737.d_dvd_rad_imp_eq := by
  intro k hk h
  have hk0 : k ≠ 0 := by omega
  set S := k.primeFactors with hS
  have hd : OeisA120737.d k = ∏ p ∈ S, (k.factorization p + 1) := Nat.card_divisors hk0
  have hrad : OeisA120737.rad k = ∏ p ∈ S, p := rfl
  have hsq : Squarefree (OeisA120737.rad k) := by
    rw [hrad]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).2 hab)
    · intro a ha
      exact (Nat.prime_of_mem_primeFactors ha).squarefree
  have hradk : OeisA120737.rad k ∣ k := Nat.prod_primeFactors_dvd k
  have hdvd_d : ∀ p ∈ S, k.factorization p + 1 ∣ OeisA120737.d k := by
    intro p hp
    rw [hd]
    exact Finset.dvd_prod_of_mem _ hp
  let f : ℕ → ℕ := fun p => (k.factorization p + 1).minFac
  have hfprime : ∀ p ∈ S, (f p).Prime := by
    intro p hp
    apply Nat.minFac_prime
    have : 0 < k.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hfdvd : ∀ p ∈ S, f p ∣ k.factorization p + 1 := fun p _ => Nat.minFac_dvd _
  have hmaps : ∀ p ∈ S, f p ∈ S := by
    intro p hp
    have h1 : f p ∣ k := ((hfdvd p hp).trans (hdvd_d p hp)).trans (h.trans hradk)
    exact Nat.mem_primeFactors.2 ⟨hfprime p hp, h1, hk0⟩
  have hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
    intro a ha b hb hab
    by_contra hne
    have h2 : (k.factorization a + 1) * (k.factorization b + 1) ∣ OeisA120737.d k := by
      rw [hd]
      have hsub : ({a, b} : Finset ℕ) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.prod_dvd_prod_of_subset _ _ (fun p => k.factorization p + 1) hsub
      rwa [Finset.prod_pair hne] at this
    have h3 : f a * f a ∣ OeisA120737.rad k := by
      refine (Nat.mul_dvd_mul (hfdvd a ha) ?_).trans (h2.trans h)
      rw [hab]; exact hfdvd b hb
    have := hsq (f a) h3
    exact (hfprime a ha).one_lt.ne' (Nat.isUnit_iff.1 this)
  have hsurj : ∀ p ∈ S, ∃ a ∈ S, f a = p := by
    intro p hp
    obtain ⟨a, ha, he⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := S)
      (fun a ha => f a) (fun a ha => hmaps a ha)
      (fun a b ha hb hab => hinj a ha b hb hab) le_rfl p hp
    exact ⟨a, ha, he.symm⟩
  have hrd : OeisA120737.rad k ∣ OeisA120737.d k := by
    rw [hrad]
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      obtain ⟨a, ha, rfl⟩ := hsurj p hp
      exact (hfdvd a ha).trans (hdvd_d a ha)
  exact Nat.dvd_antisymm h hrd
