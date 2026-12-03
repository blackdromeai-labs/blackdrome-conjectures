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
import Blackdrome.Statements.OEIS_A172_1

open Finset

namespace Sol

lemma pfac (n : ℕ) : ∏ x ∈ range n, (x + 1) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ, mul_comm]

def P (n : ℕ) : ℕ := ∏ j ∈ range n, (n + 3 * (j + 1))

def s (p L : ℕ) : Finset ℕ := (range L).filter (fun j => ¬ p ∣ j)

lemma prod_s_add {M : Type*} [CommMonoid M] (p A B : ℕ) (h : p ∣ A) (g : ℕ → M) :
    ∏ j ∈ s p (A + B), g j = (∏ j ∈ s p A, g j) * ∏ j ∈ s p B, g (A + j) := by
  unfold s
  rw [prod_filter, prod_filter, prod_filter, prod_range_add]
  congr 1
  refine prod_congr rfl (fun x _ => ?_)
  simp only [Nat.dvd_add_right h]

lemma sum_s_add {M : Type*} [AddCommMonoid M] (p A B : ℕ) (h : p ∣ A) (g : ℕ → M) :
    ∑ j ∈ s p (A + B), g j = (∑ j ∈ s p A, g j) + ∑ j ∈ s p B, g (A + j) :=
  prod_s_add (M := Multiplicative M) p A B h g

lemma split_mult {M : Type*} [CommMonoid M] (p m : ℕ) (hp : 0 < p) (g : ℕ → M) :
    ∏ j ∈ range (p * m), g (j + 1) =
      (∏ i ∈ range m, g (p * (i + 1))) * ∏ j ∈ s p (p * m), g j := by
  induction m with
  | zero => simp [s]
  | succ m ih =>
    rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ,
      prod_s_add p (p * m) p (dvd_mul_right p m)]
    have key : ∏ x ∈ range p, g (p * m + x + 1) = g (p * (m + 1)) * ∏ j ∈ s p p, g (p * m + j) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have hs : s (q+1) (q+1) = (range q).image (fun x => x + 1) := by
        ext j
        simp only [s, mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨h1, h2⟩
          have : j ≠ 0 := by rintro rfl; simp at h2
          exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨by omega, fun h => ?_⟩
          have := Nat.le_of_dvd (by omega) h
          omega
      rw [hs, prod_image (by intro a _ b _ h; exact Nat.succ_injective h), prod_range_succ, mul_comm]
      congr 1
    rw [key]
    ac_rfl

lemma fact_split (p m : ℕ) (hp : 0 < p) :
    (p * m).factorial = p ^ m * m.factorial * ∏ j ∈ s p (p * m), j := by
  have h := split_mult p m hp (fun x => x)
  rw [pfac] at h
  rw [h, prod_mul_distrib, prod_const, card_range, pfac]

lemma P_split (p M : ℕ) (hp : 0 < p) :
    P (p * M) = p ^ M * P M * ∏ j ∈ s p (p * M), (p * M + 3 * j) := by
  have h := split_mult p M hp (fun x => p * M + 3 * x)
  unfold P
  rw [h]
  congr 1
  have : ∀ i ∈ range M, p * M + 3 * (p * (i + 1)) = p * (M + 3 * (i+1)) := fun i _ => by ring
  rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]

lemma card_s (p M : ℕ) (hp : 0 < p) : M + (s p (p * M)).card = p * M := by
  have h := split_mult (M := Multiplicative ℕ) p M hp (fun _ => Multiplicative.ofAdd 1)
  rw [prod_const, prod_const, prod_const, card_range, card_range, ← pow_add] at h
  have := congrArg Multiplicative.toAdd h
  simp at this
  omega

lemma count_le (n d : ℕ) (hd : 0 < d) (h3 : Nat.Coprime d 3) :
    ((range n).filter (fun j => d ∣ n + 3 * (j + 1))).card + 3 * n / d + 2 * n / d ≤ 6 * n / d := by
  set w := n / d with hw
  set v := n % d with hv
  have hn : n = d * w + v := (Nat.div_add_mod n d).symm
  have hvd : v < d := Nat.mod_lt _ hd
  have inj : ∀ a b : ℕ, d ∣ n + 3 * (a + 1) → d ∣ n + 3 * (b + 1) → a ≡ b [MOD d] := by
    intro a b ha hb
    have h1 : n + 3 * (a+1) ≡ n + 3 * (b+1) [MOD d] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd ha, Nat.mod_eq_zero_of_dvd hb]
    have h2 := Nat.ModEq.add_left_cancel' n h1
    have h3' := Nat.ModEq.cancel_left_of_coprime h3 h2
    exact Nat.ModEq.add_right_cancel' 1 h3'
  have block : ∀ t len : ℕ, len ≤ d →
      ((Ico t (t + len)).filter (fun j => d ∣ n + 3 * (j + 1))).card ≤ 1 := by
    intro t len hlen
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_Ico] at ha hb
    have h := inj a b ha.2 hb.2
    rcases le_total a b with hab | hab
    · have := (Nat.modEq_iff_dvd' hab).1 h
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    · have := (Nat.modEq_iff_dvd' hab).1 h.symm
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
  have blocks : ∀ k : ℕ, ((range (d * k)).filter (fun j => d ∣ n + 3 * (j + 1))).card ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hu : range (d * (k+1)) = range (d * k) ∪ Ico (d*k) (d*k + d) := by
        rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
          Nat.mul_succ]
      rw [hu, filter_union]
      exact le_trans (card_union_le _ _) (Nat.add_le_add ih (block _ _ le_rfl))
  have total : ((range n).filter (fun j => d ∣ n + 3 * (j + 1))).card ≤ w + (if d ≤ 4 * v then 1 else 0) := by
    have hu : range n = range (d * w) ∪ Ico (d*w) (d*w + v) := by
      rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
        ← hn]
    conv_lhs => arg 1; arg 2; rw [hu]
    rw [filter_union]
    refine le_trans (card_union_le _ _) (Nat.add_le_add (blocks w) ?_)
    split_ifs with hc
    · exact block _ _ hvd.le
    · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro j hj hdv
      rw [mem_Ico] at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = d * w + i := ⟨j - d * w, by omega⟩
      have e : n + 3 * (d * w + i + 1) = d * (4 * w) + (v + 3 * (i+1)) := by
        conv_lhs => arg 1; rw [hn]
        ring
      rw [e, Nat.dvd_add_right (dvd_mul_right _ _)] at hdv
      have := Nat.le_of_dvd (by omega) hdv
      omega
  have e : ∀ c, c * n / d = c * w + c * v / d := by
    intro c
    conv_lhs => rw [hn]
    rw [show c * (d * w + v) = c * v + d * (c * w) by ring, Nat.add_mul_div_left _ _ hd, add_comm]
  rw [e 3, e 2, e 6]
  have g : 3 * v / d + 2 * v / d + (if d ≤ 4 * v then 1 else 0) ≤ 6 * v / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have q : ∀ c k : ℕ, k * d ≤ c * v → c * v < (k+1) * d → c * v / d = k :=
      fun c k h1 h2 => Nat.div_eq_of_lt_le h1 h2
    by_cases h2 : d ≤ 2 * v
    · rw [q 2 1 (by omega) (by omega)]
      by_cases h3 : 2 * d ≤ 3 * v
      · rw [q 3 2 (by omega) (by omega)]; split_ifs <;> omega
      · rw [q 3 1 (by omega) (by omega)]; split_ifs <;> omega
    · rw [q 2 0 (by omega) (by omega)]
      by_cases h3 : d ≤ 3 * v
      · rw [q 3 1 (by omega) (by omega)]; split_ifs <;> omega
      · rw [q 3 0 (by omega) (by omega)]; split_ifs <;> omega
  omega

lemma landau (m d : ℕ) (hd : 0 < d) :
    9 * m / d + 6 * m / d + 4 * m / d ≤ 18 * m / d + m / d := by
  set w := m / d with hw
  set v := m % d with hv
  have hn : m = d * w + v := (Nat.div_add_mod m d).symm
  have hvd : v < d := Nat.mod_lt _ hd
  have e : ∀ c, c * m / d = c * w + c * v / d := by
    intro c
    conv_lhs => rw [hn]
    rw [show c * (d * w + v) = c * v + d * (c * w) by ring, Nat.add_mul_div_left _ _ hd, add_comm]
  rw [e 9, e 6, e 4, e 18]
  have key : 9 * v / d + 6 * v / d + 4 * v / d ≤ 18 * v / d := by
    rw [Nat.le_div_iff_mul_le hd]
    set x := 9 * v / d with hx
    set y := 6 * v / d with hy
    set z := 4 * v / d with hz
    have a1 : x * d ≤ 9 * v := Nat.div_mul_le_self _ _
    have a2 : y * d ≤ 6 * v := Nat.div_mul_le_self _ _
    have a3 : z * d ≤ 4 * v := Nat.div_mul_le_self _ _
    have b1 : x < 9 := Nat.div_lt_of_lt_mul (by omega)
    have b2 : y < 6 := Nat.div_lt_of_lt_mul (by omega)
    have b3 : z < 4 := Nat.div_lt_of_lt_mul (by omega)
    clear_value x y z
    interval_cases x <;> interval_cases y <;> interval_cases z <;> omega
  omega

lemma dvd_main (n : ℕ) :
    (3*n).factorial * (2*n).factorial * P n ∣ 3^n * (6*n).factorial := by
  have hP : P n ≠ 0 := by
    unfold P; rw [prod_ne_zero_iff]; intro i _; omega
  have h0 : (3*n).factorial * (2*n).factorial * P n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) hP
  have h1 : 3^n * (6*n).factorial ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_prime_le_iff_dvd h0 h1]
  intro q hq
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) hP,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply]
  set B := 100 * n + 100 with hB
  have hlog : ∀ k, k ≤ 18 * n → Nat.log q k < B := fun k hk =>
    lt_of_le_of_lt (Nat.log_le_self _ _) (by omega)
  have fac : ∀ k, k ≤ 18 * n → (k.factorial).factorization q = ∑ i ∈ Ico 1 B, k / q ^ i :=
    fun k hk => Nat.factorization_factorial hq (hlog k hk)
  by_cases hcase : q = 3 ∧ 3 ∣ n
  · obtain ⟨rfl, m, rfl⟩ := hcase
    have hPm : P (3*m) * m.factorial = 3^(3*m) * (4*m).factorial := by
      have : P (3*m) = 3^(3*m) * ∏ j ∈ range (3*m), (m + j + 1) := by
        unfold P
        have : ∀ j ∈ range (3*m), 3*m + 3*(j+1) = 3 * (m+j+1) := fun j _ => by ring
        rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range]
      rw [this, show 4 * m = m + 3 * m by ring, ← pfac (m + 3*m),
        prod_range_add (fun x => x + 1) m (3*m), pfac]
      ring
    have := congrArg (fun k => k.factorization 3) hPm
    rw [Nat.factorization_mul hP (Nat.factorial_ne_zero _),
      Nat.factorization_mul (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero _)] at this
    simp only [Finsupp.add_apply] at this
    rw [Nat.factorization_pow_self Nat.prime_three] at this ⊢
    have key : (9*m).factorial.factorization 3 + (6*m).factorial.factorization 3
        + (4*m).factorial.factorization 3 ≤ (18*m).factorial.factorization 3 + m.factorial.factorization 3 := by
      rw [fac (9*m) (by omega), fac (6*m) (by omega), fac (4*m) (by omega), fac (18*m) (by omega),
        fac m (by omega), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum (fun i _ => landau m _ (pow_pos (by norm_num) _))
    rw [show 3 * (3 * m) = 9 * m by ring, show 2 * (3 * m) = 6 * m by ring,
      show 6 * (3 * m) = 18 * m by ring]
    omega
  · have hPf : (P n).factorization q =
        ∑ i ∈ Ico 1 B, ((range n).filter (fun j => q^i ∣ n + 3 * (j + 1))).card := by
      unfold P
      rw [Nat.factorization_prod_apply (fun i _ => by omega)]
      have each : ∀ j ∈ range n, (n + 3*(j+1)).factorization q
          = ∑ i ∈ Ico 1 B, if q^i ∣ n + 3*(j+1) then 1 else 0 := by
        intro j hj
        rw [mem_range] at hj
        have hne : n + 3*(j+1) ≠ 0 := by omega
        rw [Nat.factorization_eq_card_pow_dvd _ hq, sum_boole, Nat.cast_id]
        congr 1
        ext i
        simp only [mem_filter, mem_Ico]
        constructor
        · rintro ⟨⟨a, _⟩, c⟩
          refine ⟨⟨a, ?_⟩, c⟩
          have h2 := Nat.le_of_dvd (by omega) c
          have h3 := Nat.lt_pow_self (n := i) hq.one_lt
          omega
        · rintro ⟨⟨a, _⟩, c⟩
          have h2 := Nat.le_of_dvd (by omega) c
          have h3 := Nat.lt_pow_self (n := i) hq.one_lt
          exact ⟨⟨a, by omega⟩, c⟩
      rw [sum_congr rfl each, sum_comm]
      refine sum_congr rfl (fun i _ => ?_)
      rw [sum_boole, Nat.cast_id]
    have key : (3*n).factorial.factorization q + (2*n).factorial.factorization q
        + (P n).factorization q ≤ (6*n).factorial.factorization q := by
      rw [fac (3*n) (by omega), fac (2*n) (by omega), fac (6*n) (by omega), hPf,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum (fun i hi => ?_)
      by_cases h3 : q = 3
      · have hn3 : ¬ 3 ∣ n := fun h => hcase ⟨h3, h⟩
        have : ((range n).filter (fun j => q^i ∣ n + 3 * (j + 1))) = ∅ := by
          rw [filter_eq_empty_iff]
          intro j _ h
          rw [mem_Ico] at hi
          have h4 : q ∣ n + 3 * (j+1) := dvd_trans (dvd_pow_self q (show i ≠ 0 by omega)) h
          have : 3 ∣ n + 3 * (j+1) := h3 ▸ h4
          exact hn3 ((Nat.dvd_add_left (dvd_mul_right _ _)).1 this)
        rw [this, card_empty, add_zero]
        have : 6 * n = 3 * n + 3 * n := by ring
        rw [this]
        refine le_trans ?_ Nat.div_add_div_le_add_div
        exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
      · have hc : Nat.Coprime (q^i) 3 :=
          Nat.Coprime.pow_left _ ((Nat.coprime_primes hq Nat.prime_three).2 h3)
        have := count_le n (q^i) (pow_pos hq.pos _) hc
        omega
    omega

def b (n : ℕ) : ℕ := 3^n * (6*n).factorial / ((3*n).factorial * (2*n).factorial * P n)

lemma b_spec (n : ℕ) : b n * ((3*n).factorial * (2*n).factorial * P n) = 3^n * (6*n).factorial :=
  Nat.div_mul_cancel (dvd_main n)

lemma ff_one (m : ℕ) : OeisA172.ff m 1 = (m.factorial : ℚ) := by
  unfold OeisA172.ff
  rw [Nat.div_one, ← pfac, Nat.cast_prod]
  refine prod_congr rfl (fun i _ => ?_)
  rw [Nat.mod_one]; push_cast; ring

lemma ff_four (n : ℕ) : OeisA172.ff (4*n) 3 = OeisA172.ff (1*n) 3 * ((P n : ℚ) / 3^n) := by
  unfold OeisA172.ff
  have h1 : 4 * n / 3 = n / 3 + n := by omega
  have h2 : 4 * n % 3 = n % 3 := by omega
  rw [h1, h2, one_mul, prod_range_add]
  congr 1
  have : ∀ x ∈ range n, (((n % 3 : ℕ) : ℚ) / (3:ℕ) + ((n/3 + x : ℕ) : ℚ) + 1)
      = ((n + 3 * (x+1) : ℕ) : ℚ) / 3 := by
    intro x _
    have : (n : ℚ) = 3 * ((n/3 : ℕ):ℚ) + ((n%3 : ℕ):ℚ) := by exact_mod_cast (Nat.div_add_mod n 3).symm
    push_cast at this ⊢
    linear_combination (-1/3 : ℚ) * this
  rw [prod_congr rfl this, prod_div_distrib, prod_const, card_range, P, Nat.cast_prod]

lemma a_eq (n : ℕ) : OeisA172.a n = b n := by
  unfold OeisA172.a
  have hff : OeisA172.ff (1*n) 3 ≠ 0 := by
    unfold OeisA172.ff
    rw [prod_ne_zero_iff]
    intro i _
    positivity
  have hP : (P n : ℚ) ≠ 0 := by
    have : P n ≠ 0 := by unfold P; rw [prod_ne_zero_iff]; intro i _; omega
    exact_mod_cast this
  have : (OeisA172.ff (6 * n) 1 * OeisA172.ff (1 * n) 3) /
      (OeisA172.ff (3 * n) 1 * OeisA172.ff (2 * n) 1 * OeisA172.ff (4 * n) 3) = (b n : ℚ) := by
    rw [ff_four, ff_one, ff_one, ff_one]
    have h : (b n : ℚ) * (((3*n).factorial : ℚ) * ((2*n).factorial : ℚ) * (P n : ℚ))
        = 3^n * ((6*n).factorial : ℚ) := by exact_mod_cast b_spec n
    have f3 : ((3*n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((2*n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have t : (3:ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero f3 f2) (mul_ne_zero hff (div_ne_zero hP t)))]
    field_simp
    linear_combination (-1 : ℚ) * h
  rw [this, Rat.num_natCast, Int.toNat_natCast]

lemma prod_expand {R : Type*} [CommRing R] (x : R) (hx : x^3 = 0) (t : ℕ → R) (S : Finset ℕ) :
    2 * ∏ j ∈ S, (1 + x * t j)
      = 2 + 2 * (x * ∑ j ∈ S, t j) + (x * ∑ j ∈ S, t j)^2 - x^2 * ∑ j ∈ S, (t j)^2 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 + x * t a) * ih + (t a * (∑ j ∈ S, t j)^2 - t a * ∑ j ∈ S, (t j)^2) * hx

lemma sum_sq (p r K : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) :
    ∑ j ∈ s p (p^r * K), (((j : ZMod (p^r)))⁻¹)^2 = 0 := by
  have hq : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpd : p ∣ p^r := dvd_pow_self p (by omega)
  have cop : ∀ j : ℕ, ¬ p ∣ j → Nat.Coprime j (p^r) := fun j h =>
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 h).symm)
  have base : ∑ j ∈ s p (p^r), (((j : ZMod (p^r)))⁻¹)^2 = 0 := by
    have conv : ∑ j ∈ s p (p^r), (((j : ZMod (p^r)))⁻¹)^2
        = ∑ u : (ZMod (p^r))ˣ, (((u⁻¹ : (ZMod (p^r))ˣ)) : ZMod (p^r))^2 := by
      refine sum_bij (fun j hj => ZMod.unitOfCoprime j (cop j (mem_filter.1 hj).2))
        (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro a ha c hc h
        have h' := congrArg (fun u : (ZMod (p^r))ˣ => (u : ZMod (p^r)).val) h
        simp only [ZMod.coe_unitOfCoprime] at h'
        rwa [ZMod.val_natCast_of_lt (mem_range.1 (mem_filter.1 ha).1),
          ZMod.val_natCast_of_lt (mem_range.1 (mem_filter.1 hc).1)] at h'
      · intro u _
        have hu := ZMod.val_coe_unit_coprime u
        have hm : (u : ZMod (p^r)).val ∈ s p (p^r) := by
          refine mem_filter.2 ⟨mem_range.2 (ZMod.val_lt _), fun h => ?_⟩
          have := Nat.dvd_gcd h hpd
          rw [hu] at this
          exact hp.one_lt.ne' (Nat.dvd_one.1 this)
        refine ⟨_, hm, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime]
      · intro j hj
        rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
    rw [conv]
    have h2 : Nat.Coprime 2 (p^r) := cop 2 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
    have h3 : Nat.Coprime 3 (p^r) := cop 3 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
    set S := ∑ u : (ZMod (p^r))ˣ, (((u⁻¹ : (ZMod (p^r))ˣ)) : ZMod (p^r))^2 with hS
    set v := ZMod.unitOfCoprime 2 h2 with hv
    have e : S = ((v⁻¹ : (ZMod (p^r))ˣ) : ZMod (p^r))^2 * S := by
      conv_lhs => rw [hS, ← Equiv.sum_comp (Equiv.mulLeft v)]
      rw [hS, mul_sum]
      refine sum_congr rfl (fun u _ => ?_)
      simp only [Equiv.coe_mulLeft, mul_inv, Units.val_mul]
      ring
    have e2 : (v : ZMod (p^r))^2 * S = S := by
      conv_lhs => rw [e]
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    have v2 : (v : ZMod (p^r)) = 2 := by rw [hv, ZMod.coe_unitOfCoprime]; norm_num
    rw [v2] at e2
    have e3 : ((3 : ℕ) : ZMod (p^r)) * S = 0 := by push_cast; linear_combination e2
    have := (ZMod.unitOfCoprime 3 h3).isUnit
    rw [ZMod.coe_unitOfCoprime] at this
    exact (this.mul_right_eq_zero).1 e3
  induction K with
  | zero => simp [s]
  | succ K ih =>
    rw [Nat.mul_succ, sum_s_add p _ _ (dvd_mul_of_dvd_left hpd K), ih, zero_add]
    rw [← base]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

lemma key (p r n k c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r) (y : ZMod (p^(3*r))) :
    ∏ j ∈ s p (k * (n * p^r)), (((j : ZMod (p^(3*r)))) + y * ((n * p^r : ℕ) : ZMod (p^(3*r))))
      = ∏ j ∈ s p (k * (n * p^r)), (j : ZMod (p^(3*r))) := by
  have hm : NeZero (p^(3*r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set N := n * p^r with hN
  set L := k * N with hL
  have cop : ∀ j : ℕ, ¬ p ∣ j → ∀ e, Nat.Coprime j (p^e) := fun j h e =>
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 h).symm)
  set t : ℕ → ZMod (p^(3*r)) := fun j => ((j : ZMod (p^(3*r))))⁻¹ with ht
  have inv : ∀ j ∈ s p L, (j : ZMod (p^(3*r))) * t j = 1 := fun j hj =>
    ZMod.coe_mul_inv_eq_one j (cop j (mem_filter.1 hj).2 _)
  set x : ZMod (p^(3*r)) := y * (N : ZMod (p^(3*r))) with hx
  have fac : ∀ j ∈ s p L, (j : ZMod (p^(3*r))) + x = (j : ZMod (p^(3*r))) * (1 + x * t j) := by
    intro j hj
    linear_combination (-x) * inv j hj
  rw [prod_congr rfl fac, prod_mul_distrib]
  suffices h : ∏ j ∈ s p L, (1 + x * t j) = 1 by rw [h, mul_one]
  have hp3 : ((p : ZMod (p^(3*r))))^(3*r) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have x3 : x^3 = 0 := by
    have : x^3 = (y^3 * (n : ZMod (p^(3*r)))^3) * (p : ZMod (p^(3*r)))^(3*r) := by
      rw [hx, hN]; push_cast; ring
    rw [this, hp3, mul_zero]
  have hdvd : p^r ∣ p^(3*r) := pow_dvd_pow p (by omega)
  set f := ZMod.castHom hdvd (ZMod (p^r)) with hf
  have kill : ∀ z : ZMod (p^(3*r)), f z = 0 → (p : ZMod (p^(3*r)))^(2*r) * z = 0 := by
    intro z hz
    have hz' : ((z.val : ℕ) : ZMod (p^r)) = 0 := by
      rw [← map_natCast f, ZMod.natCast_zmod_val]; exact hz
    rw [ZMod.natCast_eq_zero_iff] at hz'
    have aux : ∀ v : ℕ, p^r ∣ v → p^(3*r) ∣ p^(2*r) * v := by
      intro v hv
      have e : p^(3*r) = p^(2*r) * p^r := by rw [← pow_add]; congr 1; omega
      rw [e]; exact mul_dvd_mul_left _ hv
    have h5 := aux _ hz'
    have h6 := (ZMod.natCast_eq_zero_iff _ _).2 h5
    rwa [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] at h6
  have ft : ∀ j ∈ s p L, f (t j) = ((j : ZMod (p^r)))⁻¹ := by
    intro j hj
    have h1 := congrArg f (inv j hj)
    rw [map_mul, map_natCast, map_one] at h1
    have h2 := ZMod.coe_mul_inv_eq_one j (cop j (mem_filter.1 hj).2 r)
    calc f (t j) = ((j : ZMod (p^r)) * ((j : ZMod (p^r)))⁻¹) * f (t j) := by rw [h2, one_mul]
      _ = ((j : ZMod (p^r)) * f (t j)) * ((j : ZMod (p^r)))⁻¹ := by ring
      _ = _ := by rw [h1, one_mul]
  have hLr : L = p^r * (k * n) := by rw [hL, hN]; ring
  have S2 : ∑ j ∈ s p L, (((j : ZMod (p^r)))⁻¹)^2 = 0 := by
    rw [hLr]; exact sum_sq p r _ hp hp5 hr
  have fS2 : f (∑ j ∈ s p L, (t j)^2) = 0 := by
    rw [map_sum, ← S2]
    exact sum_congr rfl (fun j hj => by rw [map_pow, ft j hj])
  have hpL : p ∣ L := by rw [hLr]; exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have refl_mem : ∀ j ∈ s p L, L - j ∈ s p L := by
    intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    rw [mem_range] at h1
    have j0 : j ≠ 0 := by rintro rfl; simp at h2
    refine mem_filter.2 ⟨mem_range.2 (by omega), fun h => h2 ?_⟩
    have := Nat.dvd_sub hpL h
    rwa [Nat.sub_sub_self h1.le] at this
  have refl_sum : ∑ j ∈ s p L, t (L - j) = ∑ j ∈ s p L, t j := by
    refine sum_nbij' (fun j => L - j) (fun j => L - j) refl_mem refl_mem ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      have := mem_range.1 (mem_filter.1 hj).1
      omega
    · intro j hj
      have := mem_range.1 (mem_filter.1 hj).1
      omega
  set T := ∑ j ∈ s p L, t j * t (L - j) with hT
  have two : 2 * ∑ j ∈ s p L, t j = (L : ZMod (p^(3*r))) * T := by
    rw [two_mul]
    conv_lhs => arg 2; rw [← refl_sum]
    rw [← sum_add_distrib, hT, mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    have a1 := inv j hj
    have a2 := inv _ (refl_mem j hj)
    have hle : j ≤ L := (mem_range.1 (mem_filter.1 hj).1).le
    rw [Nat.cast_sub hle] at a2
    linear_combination (-(t (L - j))) * a1 - t j * a2
  have fT : f T = 0 := by
    have : f T = - ∑ j ∈ s p L, (((j : ZMod (p^r)))⁻¹)^2 := by
      rw [hT, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl (fun j hj => ?_)
      rw [map_mul, ft j hj, ft _ (refl_mem j hj)]
      have hle : j ≤ L := (mem_range.1 (mem_filter.1 hj).1).le
      have : ((L - j : ℕ) : ZMod (p^r)) = -(j : ZMod (p^r)) := by
        rw [Nat.cast_sub hle, hLr, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
      rw [this]
      have h2 := ZMod.coe_mul_inv_eq_one j (cop j (mem_filter.1 hj).2 r)
      have : (-(j : ZMod (p^r)))⁻¹ = -((j : ZMod (p^r)))⁻¹ := by
        have h4 := ZMod.coe_mul_inv_eq_one (L - j) (cop _ (mem_filter.1 (refl_mem j hj)).2 r)
        rw [this] at h4
        linear_combination (-((j : ZMod (p^r)))⁻¹) * h4 - (-(j : ZMod (p^r)))⁻¹ * h2
      rw [this]; ring
    rw [this, S2, neg_zero]
  have xS1 : x * ∑ j ∈ s p L, t j = 0 := by
    have h2 : IsUnit (2 : ZMod (p^(3*r))) := by
      have := (ZMod.unitOfCoprime 2 (cop 2 (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega) (3*r))).isUnit
      rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
    apply (h2.mul_right_eq_zero).1
    have : 2 * (x * ∑ j ∈ s p L, t j)
        = (y * (n : ZMod (p^(3*r)))^2 * k) * ((p : ZMod (p^(3*r)))^(2*r) * T) := by
      rw [mul_left_comm, two, hx, hL, hN]; push_cast; ring
    rw [this, kill T fT, mul_zero]
  have x2S2 : x^2 * ∑ j ∈ s p L, (t j)^2 = 0 := by
    have : x^2 * ∑ j ∈ s p L, (t j)^2 = (y^2 * (n : ZMod (p^(3*r)))^2)
        * ((p : ZMod (p^(3*r)))^(2*r) * ∑ j ∈ s p L, (t j)^2) := by
      rw [hx, hN]; push_cast; ring
    rw [this, kill _ fS2, mul_zero]
  have h := prod_expand x x3 t (s p L)
  rw [xS1, x2S2] at h
  have h2 : IsUnit (2 : ZMod (p^(3*r))) := by
    have := (ZMod.unitOfCoprime 2 (cop 2 (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega) (3*r))).isUnit
    rwa [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at this
  apply h2.mul_left_cancel
  rw [h]; ring

theorem main (p n r : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hr : 0 < r) :
    OeisA172.a (n * p ^ r) ≡ OeisA172.a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  rw [a_eq, a_eq, ← ZMod.natCast_eq_natCast_iff]
  have hm : NeZero (p^(3*r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set M := n * p^(r-1) with hM
  set N := n * p^r with hN
  have hNM : N = p * M := by
    rw [hN, hM, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hr]
  have hpN : p ∣ N := hNM ▸ dvd_mul_right p M
  have rel : b N * ((∏ j ∈ s p (3*N), j) * (∏ j ∈ s p (2*N), j) * ∏ j ∈ s p N, (N + 3*j))
      = b M * (3^(s p N).card * ∏ j ∈ s p (6*N), j) := by
    have h1 := b_spec N
    have h2 := b_spec M
    have f : ∀ c, (c * N).factorial = p^(c*M) * (c*M).factorial * ∏ j ∈ s p (c*N), j := by
      intro c
      have : c * N = p * (c * M) := by rw [hNM]; ring
      rw [this]; exact fact_split p (c*M) hp.pos
    have g : P N = p^M * P M * ∏ j ∈ s p N, (N + 3*j) := by
      rw [hNM]; exact P_split p M hp.pos
    have hc : M + (s p N).card = N := by rw [hNM]; exact card_s p M hp.pos
    have h3 : (3:ℕ)^N = 3^M * 3^(s p N).card := by rw [← pow_add, hc]
    rw [f 3, f 2, f 6, g, h3] at h1
    have hpos : 0 < p^(6*M) * ((3*M).factorial * (2*M).factorial * P M) * 3^M := by
      have : 0 < P M := by unfold P; exact Nat.pos_of_ne_zero (prod_ne_zero_iff.2 (fun i _ => by omega))
      have := hp.pos
      positivity
    apply Nat.eq_of_mul_eq_mul_left hpos
    have e6 : p^(6*M) = p^(3*M) * p^(2*M) * p^M := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    calc _ = 3^M * (b N * (p ^ (3 * M) * (3 * M).factorial * (∏ j ∈ s p (3 * N), j) *
              (p ^ (2 * M) * (2 * M).factorial * ∏ j ∈ s p (2 * N), j) *
              (p ^ M * P M * ∏ j ∈ s p N, (N + 3 * j)))) := by rw [e6]; ring
      _ = 3^M * (3 ^ M * 3 ^ (s p N).card *
            (p ^ (6 * M) * (6 * M).factorial * ∏ j ∈ s p (6 * N), j)) := by rw [h1]
      _ = (3^M * (6*M).factorial) * (p^(6*M) * 3^M * (3 ^ (s p N).card * ∏ j ∈ s p (6 * N), j)) := by ring
      _ = _ := by rw [← h2]; ring
  have relZ := congrArg (fun z : ℕ => (z : ZMod (p^(3*r)))) rel
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at relZ
  have cop : ∀ j : ℕ, ¬ p ∣ j → Nat.Coprime j (p^(3*r)) := fun j h =>
    Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 h).symm)
  have unitj : ∀ j : ℕ, ¬ p ∣ j → IsUnit (j : ZMod (p^(3*r))) := fun j h => by
    have := (ZMod.unitOfCoprime j (cop j h)).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  have u3 : IsUnit (3 : ZMod (p^(3*r))) := by
    have := unitj 3 (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    rwa [Nat.cast_ofNat] at this
  have uF : ∀ L, IsUnit (∏ j ∈ s p L, (j : ZMod (p^(3*r)))) := fun L =>
    IsUnit.prod_iff.2 (fun j hj => unitj j (mem_filter.1 hj).2)

  have F6 : ∏ j ∈ s p (6*N), (j : ZMod (p^(3*r)))
      = (∏ j ∈ s p (3*N), (j : ZMod (p^(3*r)))) * ∏ j ∈ s p (3*N), (j : ZMod (p^(3*r))) := by
    rw [show 6 * N = 3 * N + 3 * N by ring, prod_s_add p _ _ (dvd_mul_of_dvd_right hpN 3)]
    congr 1
    have := key p r n 3 0 hp hp5 hr 3
    rw [← hN] at this
    rw [← this]
    refine prod_congr rfl (fun j _ => ?_)
    push_cast; ring
  have F3 : ∏ j ∈ s p (3*N), (j : ZMod (p^(3*r)))
      = (∏ j ∈ s p (2*N), (j : ZMod (p^(3*r)))) * ∏ j ∈ s p N, (j : ZMod (p^(3*r))) := by
    rw [show 3 * N = 2 * N + N by ring, prod_s_add p _ _ (dvd_mul_of_dvd_right hpN 2)]
    congr 1
    have := key p r n 1 0 hp hp5 hr 2
    rw [← hN, one_mul] at this
    rw [← this]
    refine prod_congr rfl (fun j _ => ?_)
    push_cast; ring
  have FQ : ∏ j ∈ s p N, ((N : ZMod (p^(3*r))) + 3 * (j : ZMod (p^(3*r))))
      = 3^(s p N).card * ∏ j ∈ s p N, (j : ZMod (p^(3*r))) := by
    obtain ⟨w, hw⟩ := u3.exists_right_inv
    have := key p r n 1 0 hp hp5 hr w
    rw [← hN, one_mul] at this
    rw [← this, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl (fun j _ => ?_)
    linear_combination (-(N : ZMod (p^(3*r)))) * hw
  rw [F6, FQ, F3] at relZ
  have U : IsUnit ((3 : ZMod (p^(3*r)))^(s p N).card
      * (∏ j ∈ s p N, (j : ZMod (p^(3*r))))
      * (∏ j ∈ s p (2*N), (j : ZMod (p^(3*r))))
      * ((∏ j ∈ s p (2*N), (j : ZMod (p^(3*r)))) * ∏ j ∈ s p N, (j : ZMod (p^(3*r))))) :=
    (((u3.pow _).mul (uF _)).mul (uF _)).mul ((uF _).mul (uF _))
  apply U.mul_right_cancel
  linear_combination relZ

end Sol

theorem solution : type_of% @_root_.OeisA172.a_super := by
  exact Sol.main
