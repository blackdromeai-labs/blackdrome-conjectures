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
import Blackdrome.Statements.OEIS_A387426_1

open OeisA387426

private def F (k m : ℕ) : ℚ := (2 * k % m : ℕ) / (m : ℚ)

private lemma seq_iff (k : ℕ) : InSeq k ↔
    ∀ m, 1 ≤ m → m ≤ k → ∀ n, 1 ≤ n → n ≤ k →
      F k m ≠ 0 → F k n ≠ 0 → F k m = F k n → m = n := by
  unfold InSeq fracs
  rw [List.filter_map, List.nodup_map_iff_inj_on ((List.nodup_range (n := k)).filter _)]
  simp only [List.mem_filter, List.mem_range, Function.comp_apply, decide_eq_true_eq]
  constructor
  · intro h m hm hmk n hn hnk hm0 hn0 he
    have hh := h (m-1) ⟨by omega, by simpa [F, Nat.sub_add_cancel hm] using hm0⟩
      (n-1) ⟨by omega, by simpa [F, Nat.sub_add_cancel hn] using hn0⟩
      (by simpa [F, Nat.sub_add_cancel hm, Nat.sub_add_cancel hn] using he)
    omega
  · intro h i hi j hj he
    have := h (i+1) (by omega) (by omega) (j+1) (by omega) (by omega)
      hi.2 hj.2 he
    omega

private lemma F_scale (k m d : ℕ) (hd : d ≠ 0) : F (d*k) (d*m) = F k m := by
  unfold F
  rw [show 2 * (d*k) = d*(2*k) by ring, Nat.mul_mod_mul_left]
  push_cast
  field_simp

private lemma seq_scale_down (k d : ℕ) (hd : 1 ≤ d) (h : InSeq (d*k)) : InSeq k := by
  rw [seq_iff] at h ⊢
  intro m hm hmk n hn hnk hm0 hn0 he
  have de : d ≠ 0 := by omega
  have hh := h (d*m) (by nlinarith) (Nat.mul_le_mul_left d hmk)
    (d*n) (by nlinarith) (Nat.mul_le_mul_left d hnk)
    (by simpa [F_scale _ _ _ de] using hm0)
    (by simpa [F_scale _ _ _ de] using hn0)
    (by simpa [F_scale _ _ _ de] using he)
  exact Nat.eq_of_mul_eq_mul_left (by omega) hh

private lemma collision (k m n : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hn : 1 ≤ n) (hnk : n ≤ k) (hmn : m ≠ n)
    (hm0 : F k m ≠ 0) (he : F k m = F k n) : ¬ InSeq k := by
  intro h
  exact hmn ((seq_iff k).mp h m hm hmk n hn hnk hm0 (by rwa [← he]) he)

private lemma odd_collision (a b : ℕ) (ha : 2 ≤ a) (hb : 4 ≤ b)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) : ¬ InSeq (a*b) := by
  apply collision (a*b) 4 (4*a) (by omega) (by nlinarith) (by omega)
    (by nlinarith) (by omega)
  · unfold F
    have hr : 2 * (a*b) % 4 = 2 := by
      have hab : (a*b)%2 = 1 := by simp [Nat.mul_mod, hao, hbo]
      omega
    rw [hr]
    norm_num
  · unfold F
    have hr : 2 * (a*b) % 4 = 2 := by
      have hab : (a*b)%2 = 1 := by simp [Nat.mul_mod, hao, hbo]
      omega
    have hs : 2*b % 4 = 2 := by omega
    rw [hr, show 2*(a*b) = (2*b)*a by ring, Nat.mul_mod_mul_right, hs]
    push_cast
    field_simp

private lemma even_collision (k : ℕ) (hk : 12 ≤ k) (he : k % 2 = 0)
    (h3 : k % 3 ≠ 0) : ¬ InSeq k := by
  apply collision k 3 12 (by omega) (by omega) (by omega) hk (by omega)
  · unfold F
    have : 2*k%3 ≠ 0 := by omega
    exact div_ne_zero (by exact_mod_cast this) (by norm_num)
  · unfold F
    have : 2*k%12 = 4*(2*k%3) := by omega
    rw [this]
    push_cast
    ring

private lemma prime_injective (p m n : ℕ) (hp : p.Prime)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ n) (hnp : n ≤ p)
    (hm0 : F p m ≠ 0) (hn0 : F p n ≠ 0) (he : F p m = F p n) : m = n := by
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    norm_num [this, F] at hm0
    omega
  have hnp' : n < p := by
    have : n ≠ p := by
      intro h
      simp [h, F] at hn0
    omega
  have hmp : m < p := by omega
  have hcross : (2*p % m) * n = (2*p % n) * m := by
    unfold F at he
    have := (div_eq_div_iff (by positivity : (m : ℚ) ≠ 0)
      (by positivity : (n : ℚ) ≠ 0)).mp he
    exact_mod_cast this
  have hq : 2*p/n ≤ 2*p/m := Nat.div_le_div_left hmn (by omega)
  let d := 2*p/m - 2*p/n
  have hd : 2*p/m = 2*p/n + d := by omega
  have hqn : 2 ≤ 2*p/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hqm : 2*p/m ≤ p := by
    have hh := Nat.div_le_div_left hm2 (by omega) (a := 2*p)
    simpa using hh
  have hdp : d < p := by omega
  have heq : 2*p*n = 2*p*m + m*n*d := by
    have h1 := congrArg (fun x : ℕ => x*n) (Nat.mod_add_div (2*p) m)
    have h2 := congrArg (fun x : ℕ => x*m) (Nat.mod_add_div (2*p) n)
    rw [hd] at h1
    nlinarith
  have hdvd : p ∣ m*n*d := by
    have h1 : p ∣ 2*p*n := ⟨2*n, by ring⟩
    have h2 : p ∣ 2*p*m := ⟨2*m, by ring⟩
    rw [heq] at h1
    exact (Nat.dvd_add_iff_right h2).mpr h1
  have hpd : p ∣ d := by
    rcases hp.dvd_mul.mp hdvd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by omega : 0 < m) h
        omega
      · have := Nat.le_of_dvd (by omega : 0 < n) h
        omega
    · exact h
  have hd0 : d = 0 := by
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < d) hpd
    omega
  rw [hd0] at heq
  nlinarith [hp.two_le]

private lemma prime_inSeq (p : ℕ) (hp : p.Prime) : InSeq p := by
  rw [seq_iff]
  intro m hm hmp n hn hnp hm0 hn0 he
  rcases le_total m n with h | h
  · exact prime_injective p m n hp hm hn h hnp hm0 hn0 he
  · exact (prime_injective p n m hp hn hm h hmp hn0 hm0 he.symm).symm

private lemma odd_composite (k : ℕ) (hk : 25 ≤ k) (ho : k%2 = 1)
    (h : ¬ k.Prime) : ¬ InSeq k := by
  have hex : ∃ a b, a < k ∧ b < k ∧ a*b = k := by
    simpa [Nat.prime_iff_not_exists_mul_eq, show 2 ≤ k by omega] using h
  obtain ⟨a, b, hak, hbk, hab⟩ := hex
  have ha : 2 ≤ a := by nlinarith
  have hb : 2 ≤ b := by nlinarith
  have hao : a%2 = 1 := by
    by_contra h
    have hz : a%2 = 0 := by omega
    rw [← hab, Nat.mul_mod, hz] at ho
    simp at ho
  have hbo : b%2 = 1 := by
    simpa [← hab, Nat.mul_mod, hao] using ho
  rw [← hab]
  by_cases hb4 : 4 ≤ b
  · exact odd_collision a b ha hb4 hao hbo
  · rw [Nat.mul_comm]
    apply odd_collision b a hb (by nlinarith) hbo hao

private lemma small_cases : ∀ k ∈ Finset.Ico 25 50, InSeq k → k.Prime := by
  decide +kernel

private lemma seq_prime (k : ℕ) (hk : 25 ≤ k) (hs : InSeq k) : k.Prime := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 50
    · exact small_cases k (by simp; omega) hs
    by_cases ho : k%2 = 1
    · by_contra hnp
      exact odd_composite k hk ho hnp hs
    have he : k%2 = 0 := by omega
    have hke : 2*(k/2) = k := by omega
    have hhalf : InSeq (k/2) := seq_scale_down (k/2) 2 (by omega) (by rwa [hke])
    have hp : (k/2).Prime := ih (k/2) (by omega) (by omega) hhalf
    have h3 : k%3 ≠ 0 := by
      intro h3
      have hd : 3 ∣ k/2 := by omega
      have heq := (hp.dvd_iff_eq (by omega : 3 ≠ 1)).mp hd
      omega
    exact (even_collision k (by omega) he h3 hs).elim

theorem solution : type_of% @_root_.OeisA387426.inSeq_iff := by
  intro k hk
  exact ⟨seq_prime k hk, prime_inSeq k⟩
