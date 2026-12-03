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

public import Blackdrome.Statements.OEIS_A371673_1
import Blackdrome.Statements.OEIS_A371673_1

open PowerSeries OeisA371673

namespace Sol

lemma coeff_sq (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 2) = if 2 ∣ n then coeff (n / 2) F else 0 := by
  have h1 : coeff n (F ^ 2) = coeff n (((trunc (n+1) F : Polynomial (ZMod 2)) : PowerSeries (ZMod 2)) ^ 2) := by
    have := trunc_trunc_pow F (n+1) 2
    have h := congrArg (fun p => Polynomial.coeff p n) this
    simp only [coeff_trunc, Nat.lt_succ_self, if_true] at h
    exact h.symm
  rw [h1, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand (by norm_num : 0 < 2)]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

lemma coeff_two_pow (j : ℕ) : ∀ (F : PowerSeries (ZMod 2)) (n : ℕ),
    coeff n (F ^ (2^j)) = if 2^j ∣ n then coeff (n / 2^j) F else 0 := by
  induction j with
  | zero => intro F n; simp
  | succ j ih =>
    intro F n
    rw [pow_succ, pow_mul, coeff_sq]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), ih]
      have e1 : 2^j * 2 ∣ 2 * k ↔ 2^j ∣ k := by
        rw [mul_comm (2^j)]; exact Nat.mul_dvd_mul_iff_left (by norm_num)
      have e2 : 2 * k / (2^j * 2) = k / 2^j := by
        rw [mul_comm (2^j), Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
      simp only [e1, e2]
    · rw [if_neg h2, if_neg]
      intro h
      exact h2 (dvd_trans (dvd_mul_left 2 (2^j)) h)

lemma coeff_zero_of (F : PowerSeries (ZMod 2)) (d K : ℕ) (hd : 0 < d)
    (h : ∀ v, 2^v ∣ d → 2^(v+1) ∣ K) : coeff d (F ^ K) = 0 := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨r, hr⟩ := h v (dvd_mul_right _ _)
  rw [hr, mul_comm (2^(v+1)) r, pow_mul F r, coeff_two_pow, if_neg]
  intro hc
  rw [pow_succ] at hc
  have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^v)).1 hc
  exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)

lemma dvdK (d v : ℕ) (h : 2^v ∣ d) : 2^(v+1) ∣ 4 * d * (d+1) := by
  rw [pow_succ, mul_comm]
  exact Dvd.dvd.mul_right (mul_dvd_mul (by norm_num : 2 ∣ 4) h) _

lemma fib_iff (f : ℕ) : Fibbinary f ↔ ∀ i, ¬ (f.testBit i = true ∧ f.testBit (i+1) = true) := by
  unfold Fibbinary
  constructor
  · intro h i ⟨h1, h2⟩
    have := congrArg (fun x => x.testBit i) h
    simp [Nat.testBit_and, Nat.testBit_shiftRight, add_comm 1 i, h1, h2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := h i
    simp [Nat.testBit_and, Nat.testBit_shiftRight, add_comm 1 i]
    simpa using this

lemma fib_double (g : ℕ) : Fibbinary (2*g) ↔ Fibbinary g := by
  rw [fib_iff, fib_iff]
  constructor
  · intro h i
    have := h (i+1)
    simpa [Nat.testBit_succ] using this
  · intro h i
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_succ] using h i

lemma fib_one (h : ℕ) : Fibbinary (4*h+1) ↔ Fibbinary h := by
  have e1 : (4*h+1)/2 = 2*h := by omega
  have key : Fibbinary (4*h+1) ↔ Fibbinary (2*h) := by
    rw [fib_iff, fib_iff]
    constructor
    · intro H i
      have := H (i+1)
      simpa only [Nat.testBit_succ _ (i+1), Nat.testBit_succ _ i, e1] using this
    · intro H i
      cases i with
      | zero =>
        intro ⟨_, h2⟩
        rw [Nat.testBit_succ, e1] at h2
        simp at h2
      | succ i => simpa only [Nat.testBit_succ _ (i+1), Nat.testBit_succ _ i, e1] using H i
  rw [key, fib_double]

lemma fib_three (h : ℕ) : ¬ Fibbinary (4*h+3) := by
  rw [fib_iff]
  intro H
  apply H 0
  have e1 : (4*h+3)/2 = 2*h+1 := by omega
  constructor
  · simp [Nat.testBit_zero]; omega
  · rw [Nat.testBit_succ, e1]; simp [Nat.testBit_zero]

open Classical in
noncomputable def B : PowerSeries (ZMod 2) := mk fun f => if Fibbinary f then 1 else 0

open Classical in
noncomputable def t (n : ℕ) : ZMod 2 :=
  if n = 0 then 1 else if ∃ f, Fibbinary f ∧ n = 2 * f + 1 then 1 else 0

noncomputable def T : PowerSeries (ZMod 2) := mk t

lemma c4 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 4) = if 4 ∣ n then coeff (n / 4) F else 0 := coeff_two_pow 2 F n

lemma Beq : B = B^2 + X * B^4 := by
  classical
  ext n
  rw [map_add, coeff_sq]
  rcases Nat.even_or_odd' n with ⟨g, rfl | rfl⟩
  · have hx : coeff (2*g) (X * B^4) = 0 := by
      cases g with
      | zero => simp
      | succ g =>
        rw [show 2*(g+1) = (2*g+1)+1 by ring, coeff_succ_X_mul, c4, if_neg (by omega)]
    rw [hx, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), add_zero]
    simp only [B, coeff_mk, fib_double]
  · rw [coeff_succ_X_mul, c4, if_neg (by omega : ¬ 2 ∣ 2*g+1), zero_add]
    rcases Nat.even_or_odd' g with ⟨h, rfl | rfl⟩
    · rw [if_pos (by omega), show 2*(2*h)/4 = h by omega]
      simp only [B, coeff_mk, show 2*(2*h)+1 = 4*h+1 by ring, fib_one]
    · rw [if_neg (by omega)]
      simp only [B, coeff_mk, show 2*(2*h+1)+1 = 4*h+3 by ring, if_neg (fib_three h)]

lemma B0 : constantCoeff B = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [B, Fibbinary]

lemma B1 : B + X * B^3 = 1 := by
  have hne : B ≠ 0 := by
    intro h
    have := B0
    rw [h] at this
    simp at this
  apply mul_left_cancel₀ hne
  rw [mul_one]
  conv_rhs => rw [Beq]
  ring

lemma T_eq : T = 1 + X * B^2 := by
  classical
  ext n
  rw [map_add]
  cases n with
  | zero => simp [T, t]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_sq, coeff_one, if_neg (Nat.succ_ne_zero _), zero_add]
    simp only [T, coeff_mk, t, if_neg (Nat.succ_ne_zero _)]
    split_ifs with h1 h2 h2
    · obtain ⟨f, hf, e⟩ := h1
      have : n / 2 = f := by omega
      simp [B, this, hf]
    · obtain ⟨f, hf, e⟩ := h1
      exact absurd (show 2 ∣ n by omega) h2
    · simp only [B, coeff_mk]
      rw [if_neg]
      intro hf
      exact h1 ⟨n/2, hf, by omega⟩
    · rfl

lemma BT : B * T = 1 := by
  rw [T_eq]
  conv_rhs => rw [← B1]
  ring

lemma dT : d⁄dX (ZMod 2) T = B^2 := by
  rw [T_eq, map_add, Derivation.leibniz, derivative_pow]
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have := congrArg (C (R := ZMod 2)) this
    simpa only [map_ofNat, map_zero] using this
  simp [h2, derivative_X]

lemma t_even (N : ℕ) (h0 : 0 < N) (h : Even N) : t N = 0 := by
  unfold t
  rw [if_neg h0.ne', if_neg]
  rintro ⟨f, _, e⟩
  obtain ⟨k, hk⟩ := h
  omega

lemma powCoeff_eq (d : ℕ) (A : List ℤ) (j : ℕ) :
    powCoeff d A j = coeff d ((mk fun i => A.getD i 0) ^ j) := by
  have key : ∀ j k, k ≤ d → ((List.range j).foldl (fun P _ => mulT d P A) [1]).getD k 0
      = coeff k ((mk fun i => A.getD i 0) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro k _
      cases k <;> simp [coeff_one]
    | succ j ih =>
      intro k hk
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hm : ∀ p q : List ℤ, (mulT d p q).getD k 0
          = ∑ i ∈ Finset.range (k + 1), p.getD i 0 * q.getD (k - i) 0 := by
        intro p q
        unfold mulT
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        simp only [Option.map_some, Option.getD_some]
      rw [hm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ih i (by omega), coeff_mk]
  exact key j d le_rfl

lemma step_eq (L : List ℤ) : step L = L ++ [(((L.length+1 : ℕ) : ℤ) ^ (L.length+1)
      * (Nat.choose (2 * (L.length+1) - 1) (L.length+1 - 1) : ℤ) / ((2 * (L.length+1) - 1 : ℕ) : ℤ)
      - powCoeff (L.length+1 - 1) (L ++ [0]) ((L.length+1) ^ 2)) / (((L.length+1) ^ 2 : ℕ) : ℤ)] := rfl

lemma len (n : ℕ) : (step^[n] [1]).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_eq]
    simp [ih]

lemma stable (n i : ℕ) (h : i ≤ n) : (step^[n] [1]).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge i (n+1) with h' | h'
    · rw [Function.iterate_succ_apply', step_eq]
      rw [List.getD_append _ _ _ _ (by rw [len]; omega), ih (by omega)]
    · obtain rfl : i = n+1 := by omega
      rfl

noncomputable def P (N : ℕ) : PowerSeries ℤ := mk fun i => if i < N then a i else 0

lemma a_succ (n : ℕ) : a (n+1) =
    (((n+2 : ℕ) : ℤ) ^ (n+2) * (Nat.choose (2*(n+2)-1) (n+2-1) : ℤ) / ((2*(n+2)-1 : ℕ) : ℤ)
      - coeff (n+1) (P (n+1) ^ ((n+2)^2))) / (((n+2)^2 : ℕ) : ℤ) := by
  have hP : (mk fun i => (step^[n] [1] ++ [0]).getD i 0) = P (n+1) := by
    ext i
    simp only [P, coeff_mk]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by rw [len]; omega), stable n i (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by rw [len]; omega)]
      cases (i - (step^[n] [1]).length) <;> simp
  conv_lhs => unfold a
  rw [Function.iterate_succ_apply', step_eq]
  rw [List.getD_append_right _ _ _ _ (by rw [len])]
  simp only [len, Nat.sub_self, List.getD_cons_zero]
  rw [powCoeff_eq, show n+1+1-1 = n+1 by omega, hP]

lemma choose_cat (n : ℕ) : Nat.choose (2*n+1) n = (2*n+1) * catalan n := by
  have h1 := Nat.add_one_mul_choose_eq (2*n) n
  have h2 : Nat.choose (2*n+1) (n+1) = Nat.choose (2*n+1) n := Nat.choose_symm_half n
  have h3 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h3
  rw [h2, ← h3] at h1
  have : (n+1) * ((2*n+1) * catalan n) = (n+1) * Nat.choose (2*n+1) n := by
    rw [mul_comm (n+1) (Nat.choose _ _), ← h1]; ring
  exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) this).symm

lemma agree (Q T : PowerSeries (ZMod 2)) (m : ℕ) (h : ∀ i < m, coeff i Q = coeff i T)
    (k i : ℕ) (hi : i < m) : coeff i (Q^k) = coeff i (T^k) := by
  have hTr : trunc m Q = trunc m T := by
    ext j
    rw [coeff_trunc, coeff_trunc]
    split_ifs with h'
    · exact h j h'
    · rfl
  have h1 := trunc_trunc_pow Q m k
  have h2 := trunc_trunc_pow T m k
  rw [hTr, h2] at h1
  have := congrArg (fun p => Polynomial.coeff p i) h1
  simp only [coeff_trunc, if_pos hi] at this
  exact this.symm

lemma main (N : ℕ) : (a N : ZMod 2) = t N := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  cases N with
  | zero => rw [a_0]; simp [t]
  | succ n =>
  set c := coeff (n+1) (P (n+1) ^ ((n+2)^2)) with hc
  set q := coeff n (d⁄dX ℤ (P (n+1)) * P (n+1) ^ ((n+2)^2 - 1)) with hq
  have hder : c * ((n+1 : ℕ) : ℤ) = (((n+2)^2 : ℕ) : ℤ) * q := by
    have h := coeff_derivative (P (n+1) ^ ((n+2)^2)) n
    rw [derivative_pow, mul_assoc, ← map_natCast (C (R := ℤ)), coeff_C_mul,
      mul_comm (P (n+1) ^ _)] at h
    rw [hc, hq, h]; push_cast; ring
  have hdvd : (((n+2)^2 : ℕ) : ℤ) ∣ c := by
    have hcop : Nat.Coprime ((n+2)^2) (n+1) := by
      apply Nat.Coprime.pow_left
      rw [show n+2 = 1 + (n+1) by ring, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    exact (Nat.isCoprime_iff_coprime.2 hcop).dvd_of_dvd_mul_right ⟨q, hder⟩
  obtain ⟨e, he⟩ := hdvd
  have hm0 : (((n+2)^2 : ℕ) : ℤ) ≠ 0 := by positivity
  have heq : e * ((n+1 : ℕ) : ℤ) = q := by
    apply mul_left_cancel₀ hm0
    rw [← hder, he]; ring
  have haN : a (n+1) = ((n+2 : ℕ) : ℤ)^n * (catalan (n+1) : ℤ) - e := by
    rw [a_succ, ← hc]
    have hR : ((n+2 : ℕ) : ℤ) ^ (n+2) * (Nat.choose (2*(n+2)-1) (n+2-1) : ℤ) / ((2*(n+2)-1 : ℕ) : ℤ)
        = (((n+2)^2 : ℕ) : ℤ) * (((n+2 : ℕ) : ℤ)^n * (catalan (n+1) : ℤ)) := by
      rw [show 2*(n+2)-1 = 2*(n+1)+1 by omega, show n+2-1 = n+1 by omega, choose_cat]
      apply Int.ediv_eq_of_eq_mul_left
      · exact_mod_cast (by omega : 2*(n+1)+1 ≠ 0)
      · push_cast; ring
    rw [hR, he, ← mul_sub, Int.mul_ediv_cancel_left _ hm0]
  set φ := Int.castRingHom (ZMod 2) with hφ
  set Q := PowerSeries.map φ (P (n+1)) with hQ
  have hQc : ∀ i, coeff i Q = if i < n+1 then t i else 0 := by
    intro i
    rw [hQ, coeff_map]
    simp only [P, coeff_mk]
    split_ifs with h
    · exact IH i h
    · simp
  rw [haN]
  push_cast
  rcases Nat.even_or_odd (n+1) with hev | hodd
  ·
    have hcat : ((catalan (n+1) : ℕ) : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff_even]
      have h3 := succ_mul_catalan_eq_centralBinom (n+1)
      have h4 : Even (Nat.centralBinom (n+1)) :=
        even_iff_two_dvd.2 (Nat.two_dvd_centralBinom_of_one_le (Nat.succ_pos n))
      rw [← h3, Nat.even_mul] at h4
      rcases h4 with h4 | h4
      · exact absurd h4 (Nat.not_even_iff_odd.2 hev.add_one)
      · exact h4
    obtain ⟨h, hh⟩ := hev
    have hM : (((n+2)^2 : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]
      exact Odd.pow ⟨h, by omega⟩
    have hec : (e : ZMod 2) = (c : ZMod 2) := by
      rw [he]; push_cast
      push_cast at hM
      rw [hM, one_mul]
    have hcQ : (c : ZMod 2) = coeff (n+1) (Q ^ ((n+2)^2)) := by
      rw [hQ, ← map_pow, coeff_map, hc]; rfl
    have hQT : coeff (n+1) (Q ^ ((n+2)^2)) = coeff (n+1) (T ^ ((n+2)^2)) := by
      refine agree Q T (n+2) ?_ _ _ (by omega)
      intro i hi
      rw [hQc]
      split_ifs with h'
      · simp [T]
      · obtain rfl : i = n+1 := by omega
        simp only [T, coeff_mk]
        exact (t_even _ (by omega) ⟨h, hh⟩).symm
    have h0 : coeff (n+1) (T ^ ((n+2)^2)) = 0 := by
      rw [show (n+2)^2 = 4*h*(h+1) + 1 by
          rw [show n+2 = 2*h+1 by omega]; ring, pow_succ', coeff_mul,
        Finset.sum_eq_single (0, n+1)]
      · have : coeff (n+1) (T ^ (4*h*(h+1))) = 0 := by
          apply coeff_zero_of _ _ _ (by omega)
          intro v hv
          have h2 : 2^(v+1) ∣ 2*(n+1) := by
            rw [pow_succ']; exact mul_dvd_mul_left 2 hv
          rw [show 4*h*(h+1) = 2*(n+1)*(h+1) by rw [hh]; ring]
          exact h2.mul_right _
        simp [this]
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        have hi0 : i ≠ 0 := by
          rintro rfl
          apply hne
          simp at hij
          simp [hij]
        dsimp only
        rcases Nat.even_or_odd i with hi | hi
        · have : coeff i T = 0 := by
            simp only [T, coeff_mk]
            exact t_even _ (Nat.pos_of_ne_zero hi0) hi
          rw [this, zero_mul]
        · have : coeff j (T ^ (4*h*(h+1))) = 0 := by
            rw [show 4*h*(h+1) = (2*h*(h+1))*2 by ring, pow_mul, coeff_sq, if_neg]
            obtain ⟨k, hk⟩ := hi
            omega
          rw [this, mul_zero]
      · intro h'
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _)) h'
    rw [hcat, hec, hcQ, hQT, h0, t_even _ (by omega) ⟨h, hh⟩]
    ring
  ·
    obtain ⟨f, hf⟩ := hodd
    have hn : n = 2*f := by omega
    have hN : ((n+1 : ℕ) : ZMod 2) = 1 := by
      rw [ZMod.natCast_eq_one_iff_odd]; exact ⟨f, hf⟩
    have heq2 : (e : ZMod 2) = (q : ZMod 2) := by
      have := congrArg (fun z : ℤ => (z : ZMod 2)) heq
      simp only [Int.cast_mul, Int.cast_natCast] at this
      rwa [hN, mul_one] at this
    have hmd : ∀ F : PowerSeries ℤ, PowerSeries.map φ (d⁄dX ℤ F) = d⁄dX (ZMod 2) (PowerSeries.map φ F) := by
      intro F
      ext i
      simp [coeff_derivative]
    set K := (n+2)^2 - 1 with hK
    have hqQ : (q : ZMod 2) = coeff n (d⁄dX (ZMod 2) Q * Q ^ K) := by
      rw [hQ, ← hmd, ← map_pow, ← map_mul, coeff_map, hq]; rfl
    have hag : ∀ i < n+1, coeff i Q = coeff i T := by
      intro i hi
      rw [hQc, if_pos hi]; simp [T]
    have hn0 : (n : ZMod 2) = 0 := by
      rw [ZMod.natCast_eq_zero_iff_even]; exact ⟨f, by omega⟩
    have hsw : coeff n (d⁄dX (ZMod 2) Q * Q ^ K)
        = coeff n (d⁄dX (ZMod 2) T * T ^ K) - t (n+1) := by
      have hD : ∀ i ≤ n, coeff i (d⁄dX (ZMod 2) Q)
          = coeff i (d⁄dX (ZMod 2) T) - if i = n then t (n+1) else 0 := by
        intro i hi
        rw [coeff_derivative, coeff_derivative]
        split_ifs with h'
        · subst h'
          rw [hQc, if_neg (lt_irrefl _)]
          simp [T, hn0]
        · rw [hag (i+1) (by omega), sub_zero]
      have : coeff n (d⁄dX (ZMod 2) Q * Q ^ K)
          = coeff n ((d⁄dX (ZMod 2) T - C (t (n+1)) * X^n) * T ^ K) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        dsimp only
        rw [agree Q T (n+1) hag K j (by omega), hD i (by omega), map_sub, coeff_C_mul_X_pow]
      rw [this, sub_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow]
      have : constantCoeff T = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; simp [T, t]
      rw [this, one_pow, mul_one]
    have hX : ((n+2 : ℕ) : ZMod 2)^n * (catalan (n+1) : ZMod 2)
        = coeff n (d⁄dX (ZMod 2) T * T ^ K) := by
      rcases Nat.eq_zero_or_pos f with hf0 | hfpos
      · have : n = 0 := by omega
        subst this
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow]
        have h1 : constantCoeff T = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply]; simp [T, t]
        have h2 : constantCoeff (d⁄dX (ZMod 2) T) = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
          have : t 1 = 1 := by
            unfold t
            rw [if_neg one_ne_zero, if_pos ⟨0, by simp [Fibbinary], rfl⟩]
          simp [T, this]
        simp [h1, h2, catalan_one]
      · have hM : ((n+2 : ℕ) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff_even]; exact ⟨f+1, by omega⟩
        rw [hM, zero_pow (by omega), zero_mul]
        have hTK : T ^ K = B * T ^ (4*(f+1)^2) := by
          have : 4*(f+1)^2 = K + 1 := by
            have : (n+2)^2 = 4*(f+1)^2 := by rw [hn]; ring
            have : 0 < (f+1)^2 := by positivity
            omega
          rw [this, pow_succ', ← mul_assoc, BT, one_mul]
        have hB3 : B^3 = B^4 + X * B^6 := by
          linear_combination B^2 * Beq
        have hsplit : d⁄dX (ZMod 2) T * T ^ K
            = (B * T^((f+1)^2))^4 + X * (B^3 * T^(2*(f+1)^2))^2 := by
          rw [dT, hTK]
          linear_combination T^(4*(f+1)^2) * hB3
        have hodd0 : coeff n (X * (B^3 * T^(2*(f+1)^2))^2) = 0 := by
          rw [show n = (2*f-1)+1 by omega, coeff_succ_X_mul, coeff_sq, if_neg (by omega)]
        rw [hsplit, map_add, hodd0, add_zero, c4]
        split_ifs with h4
        · obtain ⟨d, hd⟩ : ∃ d, f = 2*d := ⟨f/2, by omega⟩
          rw [show n/4 = d by omega, show (f+1)^2 = 4*d*(d+1) + 1 by rw [hd]; ring,
            pow_succ', ← mul_assoc, BT, one_mul]
          exact (coeff_zero_of _ _ _ (by omega) (fun v hv => dvdK d v hv)).symm
        · rfl
    rw [heq2, hqQ, hsw, ← hX]
    push_cast
    ring

end Sol

public theorem solution : type_of% @_root_.OeisA371673.a_odd_iff := by
  intro n hn
  have h := Sol.main n
  unfold Sol.t at h
  rw [if_neg hn.ne'] at h
  have key : a n % 2 = 1 ↔ (a n : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  rw [key, h]
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
