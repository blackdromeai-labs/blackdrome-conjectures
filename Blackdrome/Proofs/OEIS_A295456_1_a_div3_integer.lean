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
import Blackdrome.Statements.OEIS_A295456_1

open Nat Finset

def P : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | (N+3) => (N+3) * P N

lemma P_prod (N : ℕ) : P N = ∏ i ∈ range ((N+2)/3), ((N+2) % 3 + 1 + 3*i) := by
  induction N using P.induct with
  | case1 => simp [P]
  | case2 => simp [P]
  | case3 => simp [P]
  | case4 N ih =>
    have h1 : (N+3+2)/3 = (N+2)/3 + 1 := by omega
    have h2 : (N+3+2) % 3 = (N+2) % 3 := by omega
    rw [P, ih, h1, h2, prod_range_succ, mul_comm]
    congr 1
    omega

lemma P_pos (N : ℕ) : 0 < P N := by
  rw [P_prod]
  exact prod_pos fun i _ => by omega

lemma fact_third (N : ℕ) :
    OeisA295456.fact ((N:ℝ)/3) = Real.Gamma (((N%3 : ℕ):ℝ)/3 + 1) / P (N%3) * P N / 3^(N/3) := by
  induction N using P.induct with
  | case1 => simp [P, OeisA295456.fact]
  | case2 => norm_num [P, OeisA295456.fact]
  | case3 => norm_num [P, OeisA295456.fact]
  | case4 N ih =>
    have h1 : (N+3)/3 = N/3 + 1 := by omega
    have h2 : (N+3) % 3 = N % 3 := by omega
    have h3 : OeisA295456.fact (((N+3 : ℕ):ℝ)/3)
        = (((N+3 : ℕ):ℝ)/3) * OeisA295456.fact ((N:ℝ)/3) := by
      unfold OeisA295456.fact
      rw [Real.Gamma_add_one (by positivity)]
      congr 2
      push_cast; ring
    rw [h3, ih, h1, h2, P, pow_succ]
    push_cast
    field_simp

lemma count (a n q k u : ℕ) (hq : 0 < q) (hq' : q % 3 ≠ 0) (h : 3*k = n + u*q) :
    ((range ((a*n+2)/3)).filter (fun i => q ∣ (a*n+2) % 3 + 1 + 3*i)).card + a*u/3 = a*k/q := by
  have hle0 : a*u/3 ≤ a*k/q := by
    rw [Nat.le_div_iff_mul_le hq]
    have h1 : a*u/3*3 ≤ a*u := Nat.div_mul_le_self _ _
    have h2 : u*q ≤ 3*k := by omega
    have h3 : a*(u*q) ≤ a*(3*k) := Nat.mul_le_mul_left a h2
    have h4 : a*u/3*3*q ≤ a*u*q := Nat.mul_le_mul_right q h1
    have e1 : a*u/3*3*q = 3*(a*u/3*q) := by ring
    have e2 : a*(u*q) = a*u*q := by ring
    have e3 : a*(3*k) = 3*(a*k) := by ring
    omega
  have key : ((range ((a*n+2)/3)).filter (fun i => q ∣ (a*n+2) % 3 + 1 + 3*i)).card
      = (Ioc (a*u/3) (a*k/q)).card := by
    symm
    have hN : 3*(a*k) = a*n + a*u*q := by
      calc 3*(a*k) = a*(3*k) := by ring
        _ = _ := by rw [h]; ring
    have aux : ∀ s ∈ Ioc (a*u/3) (a*k/q), ∃ i, i < (a*n+2)/3 ∧
        (a*n+2) % 3 + 1 + 3*i + q*(a*u) = q*(3*s) := by
      intro s hs
      rw [mem_Ioc] at hs
      have h1 : a*u < 3*s := by omega
      have h2 : s*q ≤ a*k := (Nat.le_div_iff_mul_le hq).1 hs.2
      have h3 : q*(a*u) < q*(3*s) := Nat.mul_lt_mul_of_pos_left h1 hq
      obtain ⟨d, hd⟩ : ∃ d, d + q*(a*u) = q*(3*s) := ⟨q*(3*s) - q*(a*u), by omega⟩
      have hdle : d ≤ a*n := by
        have e : q*(a*u) = a*u*q := by ring
        have e2 : q*(3*s) = 3*(s*q) := by ring
        omega
      have hd0 : 0 < d := by omega
      have hmod : d % 3 = (a*n) % 3 := by
        have e : q*(a*u) = a*u*q := by ring
        have e2 : q*(3*s) = 3*(s*q) := by ring
        omega
      refine ⟨(d - ((a*n+2)%3+1))/3, ?_, ?_⟩
      · omega
      · omega
    choose! f hf using aux
    refine card_bij (fun s _ => f s) ?_ ?_ ?_
    · intro s hs
      rw [mem_filter, mem_range]
      refine ⟨(hf s hs).1, ?_⟩
      have := (hf s hs).2
      have d1 : q ∣ q*(3*s) := dvd_mul_right _ _
      rw [← this] at d1
      exact (Nat.dvd_add_left (dvd_mul_right _ _)).1 d1
    · intro s hs t ht hst
      have e1 := (hf s hs).2
      have e2 := (hf t ht).2
      replace hst : f s = f t := hst
      rw [hst] at e1
      have : q*(3*s) = q*(3*t) := by omega
      have := Nat.eq_of_mul_eq_mul_left hq this
      omega
    · intro i hi
      rw [mem_filter, mem_range] at hi
      obtain ⟨hi1, t, ht⟩ := hi
      have hle : q*t ≤ a*n := by omega
      have hmod : (q*t) % 3 = (a*n) % 3 := by omega
      have h3 : 3 ∣ q*(t + a*u) := by
        have e : q*(t+a*u) = q*t + a*u*q := by ring
        omega
      have h4 : 3 ∣ t + a*u :=
        ((Nat.prime_three.dvd_mul).1 h3).resolve_left (by omega)
      obtain ⟨s, hs⟩ := h4
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; omega
        · exact h0
      have hs1 : s ∈ Ioc (a*u/3) (a*k/q) := by
        rw [mem_Ioc]
        refine ⟨by omega, (Nat.le_div_iff_mul_le hq).2 ?_⟩
        have e : 3*(s*q) = q*t + a*u*q := by
          calc 3*(s*q) = q*(3*s) := by ring
            _ = _ := by rw [← hs]; ring
        omega
      refine ⟨s, hs1, ?_⟩
      have e1 := (hf s hs1).2
      have : q*(3*s) = q*t + q*(a*u) := by rw [← hs]; ring
      show f s = i
      omega
  rw [Nat.card_Ioc] at key
  omega

lemma landau (k q : ℕ) (hq : 0 < q) :
    15*k/q + 12*k/q + 10*k/q + 2*k/q ≤ 30*k/q + 5*k/q + 4*k/q := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < q ∧ k = r + q*m :=
    ⟨k/q, k%q, Nat.mod_lt _ hq, (Nat.mod_add_div _ _).symm⟩
  have red : ∀ c, c*(r+q*m)/q = c*r/q + c*m := by
    intro c
    have : c*(r+q*m) = c*r + q*(c*m) := by ring
    rw [this, Nat.add_mul_div_left _ _ hq]
  have t60 : ∀ c d, c*d = 60 → c*r/q = (60*r/q)/d := by
    intro c d h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    rw [Nat.div_div_eq_div_mul, ← h]
    have : c*d*r = (c*r)*d := by ring
    rw [this, Nat.mul_div_mul_right _ _ hd]
  have ht : 60*r/q < 60 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  simp only [red]
  rw [t60 15 4 rfl, t60 12 5 rfl, t60 10 6 rfl, t60 2 30 rfl, t60 30 2 rfl, t60 5 12 rfl,
    t60 4 15 rfl]
  generalize 60*r/q = t at ht ⊢
  omega

lemma fac_val (p n b : ℕ) (hp : p.Prime) (hb : Nat.log p n < b) :
    (n !).factorization p = ∑ i ∈ Ico 1 b, n / p^i := by
  rw [Nat.factorization_def _ hp]
  haveI := Fact.mk hp
  exact padicValNat_factorial hb

lemma val_count (p m b : ℕ) (hp : p.Prime) (hm : 0 < m) (hb : m < b) :
    m.factorization p = ∑ k ∈ Ico 1 b, if p^k ∣ m then 1 else 0 := by
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hm
    (lt_of_lt_of_le hb (Nat.lt_pow_self hp.one_lt).le), card_filter]

lemma P_val (p N b : ℕ) (hp : p.Prime) (hb : N < b) :
    (P N).factorization p = ∑ k ∈ Ico 1 b,
      ((range ((N+2)/3)).filter (fun i => p^k ∣ (N+2) % 3 + 1 + 3*i)).card := by
  rw [P_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  exact val_count p _ b hp (by omega) (by omega)

lemma dvd_int (m : ℕ) :
    (15*m)! * (12*m)! * (10*m)! * (2*m)! ∣ (30*m)! * (5*m)! * (4*m)! := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  have f : ∀ c, c ≤ 30 → ((c*m)!).factorization p = ∑ i ∈ Ico 1 (30*m+1), c*m / p^i := by
    intro c hc
    refine fac_val p _ _ hp (lt_of_le_of_lt (Nat.log_le_self _ _) ?_)
    have := Nat.mul_le_mul_right m hc
    omega
  rw [f 15 (by norm_num), f 12 (by norm_num), f 10 (by norm_num), f 2 (by norm_num),
    f 30 (by norm_num), f 5 (by norm_num), f 4 (by norm_num)]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => landau m _ (pow_pos hp.pos _)

lemma dvd_frac (n : ℕ) (hn : n % 3 ≠ 0) :
    (5*n)! * (4*n)! * P (10*n) * P (2*n) ∣
      (10*n)! * P (5*n) * P (4*n) * 3^((10*n/3 + 2*n/3) - (5*n/3 + 4*n/3)) := by
  have p1 := P_pos (10*n)
  have p2 := P_pos (2*n)
  have p3 := P_pos (5*n)
  have p4 := P_pos (4*n)
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  simp (disch := positivity) only [Nat.factorization_mul, Finsupp.add_apply]
  by_cases h3 : p = 3
  · subst h3
    have z : ∀ N, N % 3 ≠ 0 → (P N).factorization 3 = 0 := by
      intro N hN
      rw [P_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
      refine sum_eq_zero fun i _ => Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [z (10*n) (by omega), z (2*n) (by omega)]
    have d : (5*n)! * (4*n)! ∣ (10*n)! :=
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial (by omega))
    have := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 d 3
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply] at this
    omega
  · refine le_trans ?_ (Nat.le_add_right _ _)
    have f : ∀ c, c ≤ 10 → ((c*n)!).factorization p = ∑ i ∈ Ico 1 (10*n+1), c*n / p^i := by
      intro c hc
      refine fac_val p _ _ hp (lt_of_le_of_lt (Nat.log_le_self _ _) ?_)
      have := Nat.mul_le_mul_right n hc
      omega
    have g : ∀ c, c ≤ 10 → (P (c*n)).factorization p = ∑ k ∈ Ico 1 (10*n+1),
        ((range ((c*n+2)/3)).filter (fun i => p^k ∣ (c*n+2) % 3 + 1 + 3*i)).card := by
      intro c hc
      refine P_val p _ _ hp ?_
      have := Nat.mul_le_mul_right n hc
      omega
    rw [f 5 (by norm_num), f 4 (by norm_num), f 10 (by norm_num), g 10 (by norm_num),
      g 2 (by norm_num), g 5 (by norm_num), g 4 (by norm_num)]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hq : 0 < p^i := pow_pos hp.pos _
    have hq3 : p^i % 3 ≠ 0 := by
      intro h
      have : 3 ∣ p^i := Nat.dvd_of_mod_eq_zero h
      have := Nat.prime_three.dvd_of_dvd_pow this
      exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 this).symm
    generalize p^i = q at hq hq3 ⊢
    obtain ⟨u, hu, k, hk⟩ : ∃ u, u < 3 ∧ ∃ k, 3*k = n + u*q := by
      have hn' : n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hq' : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hn' with h | h <;> rcases hq' with h' | h'
      · exact ⟨2, by omega, (n+2*q)/3, by omega⟩
      · exact ⟨1, by omega, (n+1*q)/3, by omega⟩
      · exact ⟨1, by omega, (n+1*q)/3, by omega⟩
      · exact ⟨2, by omega, (n+2*q)/3, by omega⟩
    have fl : ∀ c, c*n/q + c*u = 3*c*k/q := by
      intro c
      have : 3*c*k = c*n + (c*u)*q := by
        calc 3*c*k = c*(3*k) := by ring
          _ = _ := by rw [hk]; ring
      rw [this, Nat.add_mul_div_right _ _ hq]
    have e10 : 10*n/q + 10*u = 30*k/q := fl 10
    have e5 : 5*n/q + 5*u = 15*k/q := fl 5
    have e4 : 4*n/q + 4*u = 12*k/q := fl 4
    have c10 := count 10 n q k u hq hq3 hk
    have c5 := count 5 n q k u hq hq3 hk
    have c4 := count 4 n q k u hq hq3 hk
    have c2 := count 2 n q k u hq hq3 hk
    have L := landau k q hq
    interval_cases u <;> omega

theorem solution : type_of% @_root_.OeisA295456.a_div3_integer := by
  intro n
  by_cases hn : n % 3 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3*m := ⟨n/3, by omega⟩
    obtain ⟨z, hz⟩ := dvd_int m
    refine ⟨z, ?_⟩
    have a : ∀ (c : ℕ) (x : ℝ), x = ((c*m : ℕ):ℝ) → OeisA295456.fact x = (((c*m)! : ℕ) : ℝ) := by
      intro c x hx
      rw [hx]; exact Real.Gamma_nat_eq_factorial _
    rw [a 30 (10*((3*m : ℕ):ℝ)) (by push_cast; ring),
      a 5 (5*((3*m : ℕ):ℝ)/3) (by push_cast; ring),
      a 4 (4*((3*m : ℕ):ℝ)/3) (by push_cast; ring),
      a 15 (5*((3*m : ℕ):ℝ)) (by push_cast; ring),
      a 12 (4*((3*m : ℕ):ℝ)) (by push_cast; ring),
      a 10 (10*((3*m : ℕ):ℝ)/3) (by push_cast; ring),
      a 2 (2*((3*m : ℕ):ℝ)/3) (by push_cast; ring)]
    rw [div_eq_iff (by positivity)]
    have := congrArg (fun t : ℕ => (t:ℝ)) hz
    push_cast at this ⊢
    linear_combination this
  · obtain ⟨z, hz⟩ := dvd_frac n hn
    refine ⟨z, ?_⟩
    have a : ∀ (c : ℕ) (x : ℝ), x = ((c*n : ℕ):ℝ) → OeisA295456.fact x = (((c*n)! : ℕ) : ℝ) := by
      intro c x hx
      rw [hx]; exact Real.Gamma_nat_eq_factorial _
    have b : ∀ (c : ℕ) (x : ℝ), x = ((c*n : ℕ):ℝ)/3 → OeisA295456.fact x
        = Real.Gamma ((((c*n)%3 : ℕ):ℝ)/3 + 1) / P ((c*n)%3) * P (c*n) / 3^(c*n/3) := by
      intro c x hx
      rw [hx]; exact fact_third _
    rw [a 10 (10*(n:ℝ)) (by push_cast; ring),
      b 5 (5*(n:ℝ)/3) (by push_cast; ring),
      b 4 (4*(n:ℝ)/3) (by push_cast; ring),
      a 5 (5*(n:ℝ)) (by push_cast; ring),
      a 4 (4*(n:ℝ)) (by push_cast; ring),
      b 10 (10*(n:ℝ)/3) (by push_cast; ring),
      b 2 (2*(n:ℝ)/3) (by push_cast; ring)]
    have m1 : (5*n)%3 = (2*n)%3 := by omega
    have m2 : (4*n)%3 = (10*n)%3 := by omega
    rw [m1, m2]
    have g : ∀ s : ℕ, Real.Gamma ((s:ℝ)/3 + 1) / (P s : ℝ) ≠ 0 := fun s => by
      have := P_pos s
      exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity)
    have g1 := g ((2*n)%3)
    have g2 := g ((10*n)%3)
    generalize Real.Gamma ((((2*n)%3 : ℕ):ℝ)/3 + 1) / (P ((2*n)%3) : ℝ) = G1 at g1 ⊢
    generalize Real.Gamma ((((10*n)%3 : ℕ):ℝ)/3 + 1) / (P ((10*n)%3) : ℝ) = G2 at g2 ⊢
    have p1 := P_pos (10*n)
    have p2 := P_pos (2*n)
    have hpow : (3:ℝ)^((10*n/3 + 2*n/3) - (5*n/3 + 4*n/3)) * (3^(5*n/3) * 3^(4*n/3))
        = 3^(10*n/3) * 3^(2*n/3) := by
      simp only [← pow_add]
      congr 1
      omega
    have := congrArg (fun t : ℕ => (t:ℝ)) hz
    push_cast at this
    generalize (3:ℝ)^((10*n/3 + 2*n/3) - (5*n/3 + 4*n/3)) = E at hpow this
    have n10 : (3:ℝ)^(10*n/3) ≠ 0 := by positivity
    have n2 : (3:ℝ)^(2*n/3) ≠ 0 := by positivity
    have n5 : (3:ℝ)^(5*n/3) ≠ 0 := by positivity
    have n4 : (3:ℝ)^(4*n/3) ≠ 0 := by positivity
    generalize (3:ℝ)^(10*n/3) = A at hpow n10 ⊢
    generalize (3:ℝ)^(2*n/3) = B at hpow n2 ⊢
    generalize (3:ℝ)^(5*n/3) = C at hpow n5 ⊢
    generalize (3:ℝ)^(4*n/3) = D at hpow n4 ⊢
    have q1 : (P (10*n) : ℝ) ≠ 0 := by positivity
    have q2 : (P (2*n) : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff (by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_) ?_
      · exact div_ne_zero (mul_ne_zero g2 q1) n10
      · exact div_ne_zero (mul_ne_zero g1 q2) n2)]
    field_simp
    linear_combination (↑(10 * n)! * (P (5*n) : ℝ) * (P (4*n):ℝ)) * (-hpow) + (C*D) * this
