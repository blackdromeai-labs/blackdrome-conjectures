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
module

public import Blackdrome.Statements.OEIS_A183068_1
import Blackdrome.Statements.OEIS_A183068_1

namespace BdrSol

open Finset
open scoped Nat

def g (p x : ℕ) : ℕ := if p ∣ x then 1 else x

def F (p N : ℕ) : ℕ := ∏ x ∈ range (p * N), g p x

def T (n i : ℕ) : ℕ :=
  (2 * n).choose n * (n.choose i ^ 2 * (2 * n + 2 * i).choose (2 * i) * (2 * i).choose i)

lemma a_eq (n : ℕ) : OeisA183068.a n = ∑ i ∈ range (n + 1), T n i := by
  unfold OeisA183068.a T
  rw [mul_sum]

lemma fact_split (p : ℕ) (hp : 0 < p) (M : ℕ) :
    M ! = (∏ x ∈ range (M + 1), g p x) * p ^ (M / p) * (M / p) ! := by
  induction M with
  | zero => simp [g]
  | succ M ih =>
    rw [prod_range_succ _ (M + 1), Nat.factorial_succ]
    by_cases h : p ∣ M + 1
    · have h1 : (M + 1) / p = M / p + 1 := by rw [Nat.succ_div, if_pos h]
      have h2 : p * (M / p + 1) = M + 1 := by rw [← h1]; exact Nat.mul_div_cancel' h
      have hg : g p (M + 1) = 1 := if_pos h
      rw [h1, hg, pow_succ, Nat.factorial_succ (M / p)]
      conv_lhs => rw [ih]
      rw [← h2]; ring
    · have h1 : (M + 1) / p = M / p := by rw [Nat.succ_div, if_neg h, add_zero]
      have hg : g p (M + 1) = M + 1 := if_neg h
      rw [h1, hg]
      conv_lhs => arg 2; rw [ih]
      ring

lemma fact_mul (p : ℕ) (hp : 0 < p) (N : ℕ) : (p * N)! = F p N * p ^ N * N ! := by
  have h := fact_split p hp (p * N)
  rw [Nat.mul_div_cancel_left N hp] at h
  rw [h, prod_range_succ]
  have : g p (p * N) = 1 := if_pos (dvd_mul_right _ _)
  rw [this, mul_one]; rfl

lemma T_fact (n i : ℕ) (h : i ≤ n) : T n i * (i ! ^ 4 * (n - i)! ^ 2) = (2 * n + 2 * i)! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial h
  have h3 := Nat.choose_mul_factorial_mul_factorial (show 2 * i ≤ 2 * n + 2 * i by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2 * i by omega)
  rw [show 2 * n - n = n by omega] at h1
  rw [show 2 * n + 2 * i - 2 * i = 2 * n by omega] at h3
  rw [show 2 * i - i = i by omega] at h4
  rw [← h3, ← h4, ← h1, ← h2]
  unfold T; ring

lemma prod_blocks (f : ℕ → ℕ) (q c : ℕ) :
    ∏ x ∈ range (c * q), f x = ∏ j ∈ range c, ∏ x ∈ range q, f (j * q + x) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ _ c]

lemma pair {M : Type*} [CommMonoid M] (h : ℕ → M) (q : ℕ) (h0 : h 0 = 1) (hq : h q = 1)
    (hmid : ∀ x, 2 * x = q → h x = 1) :
    ∏ x ∈ range q, h x = ∏ x ∈ (range q).filter (fun x => 2 * x < q), (h x * h (q - x)) := by
  rw [prod_mul_distrib,
    ← prod_filter_mul_prod_filter_not (range q) (fun x => 2 * x < q) h]
  congr 1
  have e1 : ∏ x ∈ (range q).filter (fun x => ¬ 2 * x < q), h x
      = ∏ x ∈ (range q).filter (fun x => q < 2 * x), h x := by
    symm
    apply prod_subset
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      omega
    · intro x hx hx'
      simp only [mem_filter, mem_range] at hx hx'
      exact hmid x (by omega)
  have e2 : ∏ x ∈ (range q).filter (fun x => 2 * x < q), h (q - x)
      = ∏ x ∈ (range q).filter (fun x => 2 * x < q ∧ x ≠ 0), h (q - x) := by
    symm
    apply prod_subset
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      omega
    · intro x hx hx'
      simp only [mem_filter, mem_range] at hx hx'
      have : x = 0 := by omega
      subst this
      simpa using hq
  rw [e1, e2]
  refine prod_nbij' (fun x => q - x) (fun x => q - x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_range, mem_coe] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_coe] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_coe] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_coe] at hx ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    show h x = h (q - (q - x))
    rw [show q - (q - x) = x by omega]

lemma block (p s j : ℕ) (hp : p.Prime) (h2 : 2 < p ^ (s + 1)) :
    ((∏ x ∈ range (p ^ (s+1)), g p (j * p ^ (s+1) + x) : ℕ) : ZMod ((p ^ (s+1))^2))
      = ((∏ x ∈ range (p ^ (s+1)), g p x : ℕ) : ZMod ((p ^ (s+1))^2)) := by
  set q := p ^ (s + 1) with hqdef
  have hpq : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero s)
  have hmid : ∀ x, 2 * x = q → p ∣ x := by
    intro x hx
    have : p ∣ 2 * x := hx ▸ hpq
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      cases s with
      | zero => simp [hqdef, hp2] at h2
      | succ t =>
        have hx' : x = 2 ^ (t + 1) := by
          have : q = 2 * 2 ^ (t+1) := by rw [hqdef, hp2, pow_succ]; ring
          omega
        rw [hx', hp2]
        exact dvd_pow_self 2 (Nat.succ_ne_zero t)
    · exact h
  have key : ∀ j : ℕ, ((∏ x ∈ range q, g p (j * q + x) : ℕ) : ZMod (q^2))
      = ∏ x ∈ (range q).filter (fun x => 2 * x < q),
          (if p ∣ x then 1 else (x : ZMod (q^2)) * ((q - x : ℕ) : ZMod (q^2))) := by
    intro j
    have hdv : ∀ x, p ∣ j * q + x ↔ p ∣ x := fun x =>
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq j))
    rw [Nat.cast_prod]
    rw [pair (fun x => ((g p (j * q + x) : ℕ) : ZMod (q^2))) q]
    · apply prod_congr rfl
      intro x hx
      simp only [mem_filter, mem_range] at hx
      have hxq : x ≤ q := by omega
      have hiff : p ∣ q - x ↔ p ∣ x := by
        constructor
        · intro h
          have := Nat.dvd_sub hpq h
          rwa [Nat.sub_sub_self hxq] at this
        · intro h
          exact Nat.dvd_sub hpq h
      unfold g
      simp only [hdv, hiff]
      split_ifs
      · simp
      · have hz : ((q : ZMod (q^2)))^2 = 0 := by
          rw [← Nat.cast_pow]; exact ZMod.natCast_self _
        push_cast [Nat.cast_sub hxq]
        linear_combination ((j : ZMod (q^2)) * (j + 1)) * hz
    · have : p ∣ j * q := dvd_mul_of_dvd_right hpq j
      simp [g, this]
    · simp [g, hdv, hpq]
    · intro x hx
      simp [g, hdv, hmid x hx]
  have h0 := key 0
  simp only [zero_mul, zero_add] at h0
  rw [key j, h0]

lemma F_mod (p s c : ℕ) (hp : p.Prime) (h2 : 2 < p ^ (s + 1)) :
    ((F p (c * p ^ s) : ℕ) : ZMod ((p ^ (s+1))^2))
      = ((∏ x ∈ range (p ^ (s+1)), g p x : ℕ) : ZMod ((p ^ (s+1))^2)) ^ c := by
  unfold F
  rw [show p * (c * p ^ s) = c * p ^ (s+1) by rw [pow_succ]; ring, prod_blocks, Nat.cast_prod]
  rw [prod_congr rfl (fun j _ => block p s j hp h2), prod_const, card_range]

lemma F_coprime (p N k : ℕ) (hp : p.Prime) : Nat.Coprime (p ^ k) (F p N) := by
  apply Nat.Coprime.pow_left
  unfold F
  refine Finset.prod_induction _ (Nat.Coprime p) (fun a b ha hb => Nat.Coprime.mul_right ha hb)
    (Nat.coprime_one_right _) ?_
  intro x _
  unfold g
  split_ifs with h
  · exact Nat.coprime_one_right _
  · exact (Nat.Prime.coprime_iff_not_dvd hp).2 h

lemma choose_dvd (p : ℕ) (hp : p.Prime) (n i r s : ℕ) (hn : p ^ r ∣ n) (hi : i ≠ 0)
    (hs : ¬ p ^ (s+1) ∣ i) (hin : i ≤ n) : p ^ (r - s) ∣ n.choose i := by
  rcases Nat.eq_zero_or_pos (n.choose i) with h | hc
  · rw [h]; exact dvd_zero _
  have hnpos : 0 < n := by omega
  have key : n * (n-1).choose (i-1) = n.choose i * i := by
    have := Nat.add_one_mul_choose_eq (n-1) (i-1)
    rwa [show n - 1 + 1 = n by omega, show i - 1 + 1 = i by omega] at this
  have hd : p ^ r ∣ n.choose i * i := key ▸ dvd_mul_of_dvd_left hn _
  haveI : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_dvd_iff_le (by positivity)] at hd
  rw [padicValNat_dvd_iff_le hc.ne', ]
  rw [padicValNat.mul hc.ne' hi] at hd
  have : padicValNat p i < s + 1 := by
    by_contra hcon
    apply hs
    rw [padicValNat_dvd_iff_le hi]
    omega
  omega

lemma step (p r m i : ℕ) (hp : p.Prime) (hm : 0 < m) (hi : i ≤ m * p ^ r) :
    T (p * (m * p ^ r)) (p * i) ≡ T (m * p ^ r) i [MOD p ^ (2 * (r+1))] := by
  set n := m * p ^ r with hn
  have hp0 : 0 < p := hp.pos

  obtain ⟨s, hsr, hsi, hI⟩ : ∃ s, s ≤ r ∧ p ^ s ∣ i ∧ p ^ (2 * (r - s)) ∣
      (n.choose i ^ 2 * (2 * n + 2 * i).choose (2 * i) * (2 * i).choose i) := by
    by_cases h : p ^ r ∣ i
    · exact ⟨r, le_rfl, h, by simp⟩
    have hi0 : i ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    haveI : Fact p.Prime := ⟨hp⟩
    refine ⟨padicValNat p i, ?_, pow_padicValNat_dvd, ?_⟩
    · by_contra hc
      apply h
      exact (pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd
    · have hc := choose_dvd p hp n i r (padicValNat p i) (dvd_mul_left _ _) hi0
        (pow_succ_padicValNat_not_dvd hi0) hi
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd hc 2
  have hT : p ^ (2 * (r - s)) ∣ T n i := dvd_mul_of_dvd_right hI _
  have hsn : p ^ s ∣ n := dvd_mul_of_dvd_right (pow_dvd_pow p hsr) _

  set U := F p i ^ 4 * F p (n - i) ^ 2 with hU
  have main : T (p * n) (p * i) * U = T n i * F p (2 * n + 2 * i) := by
    have e1 := T_fact (p * n) (p * i) (Nat.mul_le_mul_left p hi)
    have e2 := T_fact n i hi
    rw [show 2 * (p * n) + 2 * (p * i) = p * (2 * n + 2 * i) by ring, ← Nat.mul_sub,
      fact_mul p hp0, fact_mul p hp0, fact_mul p hp0, ← e2] at e1
    have hpow : (p ^ i) ^ 4 * (p ^ (n - i)) ^ 2 = p ^ (2 * n + 2 * i) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hpos : 0 < p ^ (2 * n + 2 * i) * (i ! ^ 4 * (n - i)! ^ 2) :=
      Nat.mul_pos (pow_pos hp0 _)
        (Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (pow_pos (Nat.factorial_pos _) _))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc T (p * n) (p * i) * U * (p ^ (2 * n + 2 * i) * (i ! ^ 4 * (n - i)! ^ 2))
        = T (p * n) (p * i) * ((F p i * p ^ i * i !) ^ 4 *
            (F p (n-i) * p ^ (n-i) * (n-i)!) ^ 2) := by rw [← hpow, hU]; ring
      _ = F p (2 * n + 2 * i) * p ^ (2 * n + 2 * i) * (T n i * (i ! ^ 4 * (n - i)! ^ 2)) := e1
      _ = _ := by ring
  have cop : Nat.Coprime (p ^ (2 * (r+1))) U :=
    Nat.Coprime.mul_right ((F_coprime p _ _ hp).pow_right _) ((F_coprime p _ _ hp).pow_right _)
  suffices h : T (p * n) (p * i) * U ≡ T n i * U [MOD p ^ (2 * (r+1))] from
    Nat.ModEq.cancel_right_of_coprime cop h
  rw [main]
  by_cases h2 : 2 < p ^ (s + 1)
  · have hF : F p (2 * n + 2 * i) ≡ U [MOD (p ^ (s+1))^2] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      obtain ⟨c, hc⟩ := hsi
      obtain ⟨d, hd⟩ := Nat.dvd_sub hsn ⟨c, hc⟩
      have hn' : n = p ^ s * (c + d) := by rw [mul_add, ← hc, ← hd]; omega
      have e : 2 * n + 2 * i = (4 * c + 2 * d) * p ^ s := by
        rw [hn', hc]; ring
      rw [hU, e, hd, hc, mul_comm (p^s) c, mul_comm (p^s) d]
      push_cast [Nat.cast_mul, Nat.cast_pow]
      have a1 := F_mod p s (4 * c + 2 * d) hp h2
      have a2 := F_mod p s c hp h2
      have a3 := F_mod p s d hp h2
      rw [a1, a2, a3]
      ring
    have := Nat.ModEq.mul_left' (T n i) hF
    refine this.of_dvd ?_
    have : p ^ (2 * (r+1)) = p ^ (2 * (r - s)) * (p ^ (s+1))^2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [this]
    exact mul_dvd_mul_right hT _
  · have hlt : p ^ (s+1) ≤ 2 := by omega
    have hp2 : p = 2 := by
      have : p ≤ p ^ (s+1) := Nat.le_self_pow (Nat.succ_ne_zero s) p
      have := hp.two_le
      omega
    have hs0 : s = 0 := by
      by_contra hc
      have : 2 ^ 2 ≤ p ^ (s+1) := by
        rw [hp2]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hs0
    have hodd : ∀ N, F p N % 2 = 1 := by
      intro N
      have := F_coprime p N 1 hp
      rw [pow_one, hp2, Nat.coprime_two_left] at this
      rw [hp2]; exact Nat.odd_iff.1 this
    have hF : F p (2 * n + 2 * i) ≡ U [MOD 2] := by
      have hUodd : U % 2 = 1 := by
        rw [hU, Nat.mul_mod, Nat.pow_mod, hodd, Nat.pow_mod (F p (n-i)), hodd]
      unfold Nat.ModEq
      rw [hodd, hUodd]
    have hC : 2 ∣ (2 * n).choose n := by
      have hnpos : 0 < n := Nat.mul_pos hm (pow_pos hp0 _)
      exact Nat.two_dvd_centralBinom_of_one_le hnpos
    have hT' : 2 ^ (2 * r + 1) ∣ T n i := by
      rw [Nat.sub_zero, hp2] at hI
      rw [pow_succ']
      exact mul_dvd_mul hC hI
    have := Nat.ModEq.mul_left' (T n i) hF
    refine this.of_dvd ?_
    rw [hp2, show 2 * (r+1) = (2 * r + 1) + 1 by ring, pow_succ]
    exact mul_dvd_mul_right hT' _

end BdrSol

open BdrSol Finset in
public theorem solution : type_of% @_root_.OeisA183068.a_mul_prime_pow := by
  intro p n k hp _ hn hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hp0 : 0 < p := hp.pos
  rw [show n * p ^ (r+1) = p * (n * p ^ r) by rw [pow_succ]; ring, a_eq, a_eq]
  set M := n * p ^ r with hM
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M+1)).image (fun i => p * i) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      have : c ≤ M := Nat.le_of_mul_le_mul_left (by omega) hp0
      omega
    · rintro ⟨c, hc, rfl⟩
      have : p * c ≤ p * M := Nat.mul_le_mul_left p (by omega)
      exact ⟨by omega, dvd_mul_right _ _⟩
  rw [himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  have h1 : ∑ i ∈ range (M+1), T (p * M) (p * i) ≡ ∑ i ∈ range (M+1), T M i
      [MOD p ^ (2 * (r+1))] := by
    apply Nat.ModEq.sum
    intro i hi
    rw [mem_range] at hi
    exact step p r n i hp hn (by omega)
  have h2 : ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), T (p * M) j ≡ 0
      [MOD p ^ (2 * (r+1))] := by
    rw [Nat.modEq_zero_iff_dvd]
    apply dvd_sum
    intro j hj
    simp only [mem_filter, mem_range] at hj
    have hj0 : j ≠ 0 := by rintro rfl; exact hj.2 (dvd_zero _)
    have hd : p ^ (r+1) ∣ p * M := by
      rw [pow_succ']; exact mul_dvd_mul_left _ (dvd_mul_left _ _)
    have hc := choose_dvd p hp (p * M) j (r+1) 0 hd hj0 (by simpa using hj.2) (by omega)
    unfold T
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (by simpa using hc) 2
  simpa using h1.add h2
