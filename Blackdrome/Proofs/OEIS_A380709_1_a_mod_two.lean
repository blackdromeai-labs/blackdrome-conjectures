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
import Blackdrome.Statements.OEIS_A380709_1

namespace OeisA380709

open PowerSeries

abbrev S5 := List ℤ × List ℤ × List ℤ × List ℤ × List ℤ

def st (n : ℕ) : S5 := step^[n] (([1], [1], [1], [1], [1]) : S5)
def ι (n : ℕ) : ℤ := (st n).2.1.getD n 0
def pp (n : ℕ) : ℤ := (st n).2.2.1.getD n 0
def qq (n : ℕ) : ℤ := (st n).2.2.2.1.getD n 0
def rr (n : ℕ) : ℤ := (st n).2.2.2.2.getD n 0

lemma st_succ (n : ℕ) : st (n+1) = step (st n) := Function.iterate_succ_apply' _ _ _

lemma a_eq_st (n : ℕ) : a n = (st n).1.getD n 0 := rfl

lemma getD_app {l t : List ℤ} {k : ℕ} (h : k < l.length) : (l ++ t).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma getD_app_last {l : List ℤ} {x : ℤ} {k : ℕ} (h : k = l.length) : (l ++ [x]).getD k 0 = x := by
  subst h; simp

def Good (f : S5 → List ℤ) : Prop :=
  (∀ n, (f (st n)).length = n + 1) ∧
      ∀ n m k, k ≤ n → (f (st (n+m))).getD k 0 = (f (st n)).getD k 0

lemma gen (f : S5 → List ℤ) (hf : ∀ s, ∃ x, f (step s) = f s ++ [x]) (h0 : (f (st 0)).length = 1) :
    (∀ n, (f (st n)).length = n + 1) ∧
      ∀ n m k, k ≤ n → (f (st (n+m))).getD k 0 = (f (st n)).getD k 0 := by
  have hl : ∀ n, (f (st n)).length = n + 1 := by
    intro n; induction n with
    | zero => exact h0
    | succ n ih => obtain ⟨x, hx⟩ := hf (st n); rw [st_succ, hx]; simp [ih]
  refine ⟨hl, ?_⟩
  intro n m k hk
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨x, hx⟩ := hf (st (n+m))
    rw [← Nat.add_assoc, st_succ, hx, getD_app (by rw [hl]; omega), ih]

lemma step_1 (s : S5) : (step s).1 = s.1 ++ [s.2.2.2.2.getD (s.1.length - 1) 0] := rfl
lemma step_2 (s : S5) : (step s).2.1 = s.2.1 ++
    [-∑ i ∈ Finset.range s.1.length, (step s).1.getD (i+1) 0 * s.2.1.getD (s.1.length - 1 - i) 0] := rfl
lemma step_3 (s : S5) : (step s).2.2.1 = s.2.2.1 ++
    [|-∑ i ∈ Finset.range s.1.length, (step s).1.getD (i+1) 0 * s.2.1.getD (s.1.length - 1 - i) 0|] := rfl
lemma step_4 (s : S5) : (step s).2.2.2.1 = s.2.2.2.1 ++
    [cv (step s).2.2.1 (step s).2.2.1 s.1.length] := rfl
lemma step_5 (s : S5) : (step s).2.2.2.2 = s.2.2.2.2 ++
    [cv (step s).2.2.2.1 (step s).2.2.1 s.1.length] := rfl

lemma G1 : Good (fun s => s.1) := gen (fun s => s.1) (fun s => ⟨_, step_1 s⟩) rfl
lemma G2 : Good (fun s => s.2.1) := gen (fun s => s.2.1) (fun s => ⟨_, step_2 s⟩) rfl
lemma G3 : Good (fun s => s.2.2.1) := gen (fun s => s.2.2.1) (fun s => ⟨_, step_3 s⟩) rfl
lemma G4 : Good (fun s => s.2.2.2.1) := gen (fun s => s.2.2.2.1) (fun s => ⟨_, step_4 s⟩) rfl
lemma G5 : Good (fun s => s.2.2.2.2) := gen (fun s => s.2.2.2.2) (fun s => ⟨_, step_5 s⟩) rfl

lemma len1 (n : ℕ) : (st n).1.length = n + 1 := G1.1 n
lemma len2 (n : ℕ) : (st n).2.1.length = n + 1 := G2.1 n
lemma len3 (n : ℕ) : (st n).2.2.1.length = n + 1 := G3.1 n
lemma len4 (n : ℕ) : (st n).2.2.2.1.length = n + 1 := G4.1 n
lemma len5 (n : ℕ) : (st n).2.2.2.2.length = n + 1 := G5.1 n

lemma stab1 {k m : ℕ} (h : k ≤ m) : (st m).1.getD k 0 = a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact G1.2 k d k le_rfl
lemma stab2 {k m : ℕ} (h : k ≤ m) : (st m).2.1.getD k 0 = ι k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact G2.2 k d k le_rfl
lemma stab3 {k m : ℕ} (h : k ≤ m) : (st m).2.2.1.getD k 0 = pp k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact G3.2 k d k le_rfl
lemma stab4 {k m : ℕ} (h : k ≤ m) : (st m).2.2.2.1.getD k 0 = qq k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact G4.2 k d k le_rfl
lemma stab5 {k m : ℕ} (h : k ≤ m) : (st m).2.2.2.2.getD k 0 = rr k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact G5.2 k d k le_rfl

theorem a_zero' : a 0 = 1 := rfl
theorem ι_zero : ι 0 = 1 := rfl
theorem pp_zero : pp 0 = 1 := rfl
theorem qq_zero : qq 0 = 1 := rfl
theorem rr_zero : rr 0 = 1 := rfl

theorem a_succ' (n : ℕ) : a (n+1) = rr n := by
  rw [a_eq_st, st_succ, step_1, getD_app_last (by rw [len1]), len1, Nat.add_sub_cancel, rr]

lemma inv_expr (n : ℕ) :
    (-∑ i ∈ Finset.range (st n).1.length, (step (st n)).1.getD (i+1) 0 *
      (st n).2.1.getD ((st n).1.length - 1 - i) 0) =
    -∑ i ∈ Finset.range (n+1), a (i+1) * ι (n - i) := by
  rw [len1]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [← st_succ, stab1 (by omega), Nat.add_sub_cancel, stab2 (by omega)]

theorem ι_succ (n : ℕ) : ι (n+1) = -∑ i ∈ Finset.range (n+1), a (i+1) * ι (n - i) := by
  rw [ι, st_succ, step_2, getD_app_last (by simp [len2]), inv_expr]

theorem pp_eq (n : ℕ) : pp n = |ι n| := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [pp, st_succ, step_3, getD_app_last (by simp [len3]), inv_expr, ι_succ]

theorem qq_eq (n : ℕ) : qq n = ∑ i ∈ Finset.range (n+1), pp i * pp (n - i) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [qq, st_succ, step_4, getD_app_last (by simp [len4]), len1, cv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← st_succ, stab3 (by omega), stab3 (by omega)]

theorem rr_eq (n : ℕ) : rr n = ∑ i ∈ Finset.range (n+1), qq i * pp (n - i) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [rr, st_succ, step_5, getD_app_last (by simp [len5]), len1, cv]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← st_succ, stab4 (by omega), stab3 (by omega)]

open PowerSeries

theorem sq_coeff (Y : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff m (Y ^ 2) = if 2 ∣ m then coeff (m / 2) Y else 0 := by
  rw [pow_two, coeff_mul_eq_coeff_trunc_mul_trunc Y Y (Nat.lt_succ_self m), ← Polynomial.coe_mul,
    Polynomial.coeff_coe, ← pow_two, ← ZMod.expand_card, Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

theorem sq_coeff_even (Y : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff (2 * m) (Y ^ 2) = coeff m Y := by
  rw [sq_coeff, if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by norm_num)]

theorem sq_coeff_odd (Y : PowerSeries (ZMod 2)) (m : ℕ) :
    coeff (2 * m + 1) (Y ^ 2) = 0 := by
  rw [sq_coeff, if_neg (by omega)]

theorem ch (n k : ℕ) : (Nat.choose n k : ZMod 2) =
    (Nat.choose (n % 2) (k % 2) : ZMod 2) * (Nat.choose (n / 2) (k / 2) : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := 2))
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 this

noncomputable def cS : PowerSeries (ZMod 2) := mk fun n => ((Nat.choose (4 * n - 1) n : ℕ) : ZMod 2)
noncomputable def dS : PowerSeries (ZMod 2) := mk fun n => ((Nat.choose (4 * n + 1) n : ℕ) : ZMod 2)

theorem e_zero (k : ℕ) : ((Nat.choose (4 * k) k : ℕ) : ZMod 2) = if k = 0 then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [ch, show 4 * (2 * j) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega,
          show 4 * (2 * j) / 2 = 4 * j by omega, show 2 * j / 2 = j by omega, ih j (by omega)]
        simp [hj.ne']
    · rw [ch, show (4 * (2 * j + 1)) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega]
      simp

theorem d_eq (n : ℕ) : ((Nat.choose (4 * n + 1) n : ℕ) : ZMod 2) =
    if n = 0 then 1 else if n % 4 = 1 then ((Nat.choose (4 * (n / 4) + 1) (n / 4) : ℕ) : ZMod 2)
      else 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [ch, show (4 * (2 * k) + 1) % 2 = 1 by omega, show 2 * k % 2 = 0 by omega,
      show (4 * (2 * k) + 1) / 2 = 4 * k by omega, show 2 * k / 2 = k by omega, e_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]; omega
  · rw [ch, show (4 * (2 * k + 1) + 1) % 2 = 1 by omega, show (2 * k + 1) % 2 = 1 by omega,
      show (4 * (2 * k + 1) + 1) / 2 = 4 * k + 2 by omega, show (2 * k + 1) / 2 = k by omega]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [ch (4 * (2 * j) + 2), show (4 * (2 * j) + 2) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega,
        show (4 * (2 * j) + 2) / 2 = 4 * j + 1 by omega, show 2 * j / 2 = j by omega]
      rw [if_neg (by omega), if_pos (by omega), show (2 * (2 * j) + 1) / 4 = j by omega]
      simp
    · rw [ch (4 * (2 * j + 1) + 2), show (4 * (2 * j + 1) + 2) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega]
      rw [if_neg (by omega), if_neg (by omega)]
      simp

open PowerSeries in
noncomputable def AS : PowerSeries (ZMod 2) := mk fun n => ((a n : ℤ) : ZMod 2)
open PowerSeries in
noncomputable def IS : PowerSeries (ZMod 2) := mk fun n => ((ι n : ℤ) : ZMod 2)

theorem abs_cast2 (z : ℤ) : ((|z| : ℤ) : ZMod 2) = (z : ZMod 2) := by
  rcases abs_choice z with h | h <;> rw [h]
  push_cast
  exact ZMod.neg_eq_self_mod_two _

theorem two_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

theorem AI : AS * IS = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [AS, IS, coeff_mk, coeff_one]
  cases n with
  | zero => simp [a_zero', ι_zero]
  | succ n =>
    rw [Finset.sum_range_succ', Nat.sub_zero, ι_succ, if_neg (by omega)]
    simp [a_zero', Nat.add_sub_add_right]
    exact two_self _

theorem QS_eq : (mk fun n => ((qq n : ℤ) : ZMod 2)) = IS * IS := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [IS, coeff_mk, qq_eq, pp_eq]
  push_cast [abs_cast2]
  rfl

theorem RS_eq : (mk fun n => ((rr n : ℤ) : ZMod 2)) = IS * IS * IS := by
  rw [← QS_eq]
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [IS, coeff_mk, rr_eq, pp_eq]
  push_cast [abs_cast2]
  rfl

theorem A_eq : AS = 1 + X * IS ^ 3 := by
  ext n
  cases n with
  | zero => simp [AS, a_zero']
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add, pow_three, ← mul_assoc,
      ← RS_eq]
    simp [AS, a_succ']

theorem I_eq : IS + X * IS ^ 4 = 1 := by
  have h := AI
  rw [A_eq] at h
  linear_combination h

theorem D_eq : dS + X * dS ^ 4 = 1 := by
  ext n
  cases n with
  | zero => simp [dS]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), show dS ^ 4 = (dS ^ 2) ^ 2 by ring,
      sq_coeff, sq_coeff]
    simp only [dS, coeff_mk]
    rw [d_eq]
    rw [if_neg (by omega)]
    by_cases h : n % 4 = 0
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show n / 2 / 2 = (n + 1) / 4 by omega]
      exact two_self _
    · rw [if_neg (by omega)]
      by_cases h2 : 2 ∣ n
      · rw [if_pos h2, if_neg (by omega)]; simp
      · rw [if_neg h2]; simp

theorem C_eq : cS = cS ^ 2 + X * dS ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [map_add, sq_coeff_even]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [show 2 * (m' + 1) = (2 * m' + 1) + 1 by ring, coeff_succ_X_mul, sq_coeff_odd,
        show (2 * m' + 1) + 1 = 2 * (m' + 1) by ring]
      simp only [cS, coeff_mk, add_zero]
      rw [ch, show (4 * (2 * (m' + 1)) - 1) % 2 = 1 by omega, show 2 * (m' + 1) % 2 = 0 by omega,
        show (4 * (2 * (m' + 1)) - 1) / 2 = 4 * (m' + 1) - 1 by omega,
        show 2 * (m' + 1) / 2 = m' + 1 by omega]
      simp
  · rw [map_add, sq_coeff_odd, coeff_succ_X_mul, sq_coeff_even]
    simp only [cS, dS, coeff_mk, zero_add]
    rw [ch, show (4 * (2 * m + 1) - 1) % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
      show (4 * (2 * m + 1) - 1) / 2 = 4 * m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
    simp

theorem cc0 : constantCoeff cS = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cS]

theorem dd0 : constantCoeff dS = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [dS]

theorem CD : cS * dS = 1 := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]
  have hC := C_eq
  have hD := D_eq
  have key : (cS * dS - 1) * (cS * dS + 1 - dS) = 0 := by
    linear_combination (-(dS ^ 2)) * hC - hD + (dS - 1) * h2
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    simp [cc0, dd0] at this

theorem uniq (Y Z : PowerSeries (ZMod 2)) (hY : Y + X * Y ^ 4 = 1) (hZ : Z + X * Z ^ 4 = 1) :
    Y = Z := by
  have key : (Y - Z) * (1 + X * (Y ^ 3 + Y ^ 2 * Z + Y * Z ^ 2 + Z ^ 3)) = 0 := by
    linear_combination hY - hZ
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, map_mul, constantCoeff_X, zero_mul, add_zero, map_one, map_zero] at this
    exact one_ne_zero this

theorem AC : AS = cS := by
  have hI : IS = dS := uniq _ _ I_eq D_eq
  calc AS = AS * (cS * dS) := by rw [CD, mul_one]
    _ = cS * (AS * IS) := by rw [hI]; ring
    _ = cS := by rw [AI, mul_one]

end OeisA380709

theorem solution : type_of% @_root_.OeisA380709.a_mod_two := by
  intro n hn
  have h := congrArg (PowerSeries.coeff n) OeisA380709.AC
  simp only [OeisA380709.AS, OeisA380709.cS, PowerSeries.coeff_mk] at h
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).1
  rw [h]
  push_cast
  rfl
