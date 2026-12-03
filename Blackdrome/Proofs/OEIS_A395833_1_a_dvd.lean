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
import Blackdrome.Statements.OEIS_A395833_1

open OeisA395833 PowerSeries

namespace BdrAux

noncomputable def S (p : List ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => p.getD i 0

@[simp] lemma coeff_S (p : List ℤ) (i : ℕ) : coeff i (S p) = p.getD i 0 := by
  simp [S]

def Eqv (D : ℕ) (f g : PowerSeries ℤ) : Prop := (X : PowerSeries ℤ) ^ (D + 1) ∣ f - g

lemma eqv_iff (D : ℕ) (f g : PowerSeries ℤ) :
    Eqv D f g ↔ ∀ j ≤ D, coeff j f = coeff j g := by
  unfold Eqv
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    have := h j (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · intro h j hj
    rw [map_sub, sub_eq_zero]
    exact h j (by omega)

lemma Eqv.refl (D : ℕ) (f : PowerSeries ℤ) : Eqv D f f := by
  simp [Eqv]

lemma Eqv.trans {D : ℕ} {f g h : PowerSeries ℤ} (a : Eqv D f g) (b : Eqv D g h) : Eqv D f h := by
  have := dvd_add a b
  simpa [Eqv] using this

lemma Eqv.mul {D : ℕ} {f g f' g' : PowerSeries ℤ} (a : Eqv D f g) (b : Eqv D f' g') :
    Eqv D (f * f') (g * g') := by
  have e : f * f' - g * g' = (f - g) * f' + g * (f' - g') := by ring
  unfold Eqv
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right a _) (Dvd.dvd.mul_left b _)

lemma Eqv.add {D : ℕ} {f g f' g' : PowerSeries ℤ} (a : Eqv D f g) (b : Eqv D f' g') :
    Eqv D (f + f') (g + g') := by
  have e : f + f' - (g + g') = (f - g) + (f' - g') := by ring
  unfold Eqv
  rw [e]
  exact dvd_add a b

lemma Eqv.pow {D : ℕ} {f g : PowerSeries ℤ} (a : Eqv D f g) (n : ℕ) :
    Eqv D (f ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using Eqv.refl D 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul a

lemma mulT_length (D : ℕ) (p q : List ℤ) : (mulT D p q).length = D + 1 := by
  simp [mulT]

lemma mulT_eqv (D : ℕ) (p q : List ℤ) : Eqv D (S (mulT D p q)) (S p * S q) := by
  rw [eqv_iff]
  intro j hj
  have hj' : j < D + 1 := by omega
  rw [coeff_S, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [mulT, List.getD_eq_getElem?_getD, hj']

lemma modify_eqv (D : ℕ) (l : List ℤ) (hl : l.length = D + 1) (c : ℤ) :
    Eqv D (S (l.modify 0 (· + c))) (C c + S l) := by
  rw [eqv_iff]
  intro j hj
  cases l with
  | nil => simp at hl
  | cons x t =>
    cases j with
    | zero =>
      rw [map_add, coeff_C, if_pos rfl, coeff_S, coeff_S]
      simp [add_comm]
    | succ j =>
      rw [map_add, coeff_C, if_neg (by omega), coeff_S, coeff_S]
      simp

lemma compT_eqv (D : ℕ) (P Q : List ℤ) :
    (compT D P Q).length = D + 1 ∧
    Eqv D (S (compT D P Q)) (∑ i ∈ Finset.range P.length, C (P.getD i 0) * S Q ^ i) := by
  induction P with
  | nil =>
    refine ⟨by simp [compT], ?_⟩
    rw [eqv_iff]
    intro j hj
    have hj' : j < D + 1 := by omega
    simp [compT, List.getD_eq_getElem?_getD, hj']
  | cons c P ih =>
    have e : compT D (c :: P) Q = (mulT D Q (compT D P Q)).modify 0 (· + c) := rfl
    refine ⟨by rw [e]; simp [mulT_length], ?_⟩
    rw [e]
    refine (modify_eqv D _ (mulT_length _ _ _) c).trans ?_
    have h2 : (∑ i ∈ Finset.range (c :: P).length, C ((c :: P).getD i 0) * S Q ^ i)
        = C c + S Q * ∑ i ∈ Finset.range P.length, C (P.getD i 0) * S Q ^ i := by
      rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.getD_cons_succ, pow_succ]
        ring
    rw [h2]
    exact (Eqv.refl D _).add ((mulT_eqv _ _ _).trans ((Eqv.refl D _).mul ih.2))

lemma fold_eqv (k : ℕ) (V : List ℤ) (N : ℕ) :
    Eqv k (S ((List.range N).foldl (fun P _ => mulT k P V)
      ((List.range (k + 1)).map fun i => if i = 0 then 1 else 0))) (S V ^ N) := by
  induction N with
  | zero =>
    rw [eqv_iff]
    intro j hj
    have hj' : j < k + 1 := by omega
    simp [List.getD_eq_getElem?_getD, hj', coeff_one]
  | succ N ih =>
    rw [List.range_succ (n := N), List.foldl_append, pow_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    exact (mulT_eqv _ _ _).trans (ih.mul (Eqv.refl _ _))

lemma deriv_dvd (G : PowerSeries ℤ) (r j : ℕ) (hj : 1 ≤ j) :
    (r : ℤ) ∣ coeff j (G ^ r) * (j : ℤ) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  have h := coeff_derivative (G ^ r) t
  rw [derivative_pow] at h
  have e : ((r : PowerSeries ℤ)) = C (r : ℤ) := by simp
  rw [e, mul_assoc, coeff_C_mul] at h
  push_cast
  exact ⟨_, h.symm⟩

lemma key (n i : ℕ) (hi : i < n) (x c : ℤ)
    (hx : 1 ≤ i → ((2 * i - 1 : ℕ) : ℤ) ∣ x) (hi1 : 1 ≤ i)
    (hc : (((2 * n - 1) * i : ℕ) : ℤ) ∣ c * ((n - i : ℕ) : ℤ)) :
    ((2 * n - 1 : ℕ) : ℤ) ∣ x * c := by
  set m := 2 * n - 1 with hm
  set j := n - i with hj
  have hmpos : 0 < m := by omega
  have hc' : (m : ℤ) ∣ c * (j : ℤ) := by
    refine dvd_trans ?_ hc
    push_cast
    exact dvd_mul_right _ _
  set g := Nat.gcd m j with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hmpos
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgj : g ∣ j := Nat.gcd_dvd_right _ _
  have hg2 : g ∣ 2 * i - 1 := by
    have e : 2 * i - 1 = m - 2 * j := by omega
    rw [e]
    exact Nat.dvd_sub hgm (Dvd.dvd.mul_left hgj 2)
  have hcop : Nat.Coprime (m / g) (j / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have h1 : ((m / g : ℕ) : ℤ) ∣ c * ((j / g : ℕ) : ℤ) := by
    have e1 : (m : ℤ) = (g : ℤ) * ((m / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgm).symm
    have e2 : (j : ℤ) = (g : ℤ) * ((j / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgj).symm
    rw [e1, e2, mul_left_comm] at hc'
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hgpos.ne') hc'
  have h2 : ((m / g : ℕ) : ℤ) ∣ c :=
    (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_right h1
  have h3 : (g : ℤ) ∣ x :=
    dvd_trans (by exact_mod_cast hg2) (hx hi1)
  have := mul_dvd_mul h3 h2
  have e1 : (g : ℤ) * ((m / g : ℕ) : ℤ) = (m : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hgm
  rwa [e1] at this

def Good (L : List ℤ) : Prop := ∀ i < L.length, 1 ≤ i → ((2 * i - 1 : ℕ) : ℤ) ∣ L.getD i 0

lemma step_eq (L : List ℤ) : ∃ x, step L = L ++ [x] ∧
    (2 ≤ L.length → Good L → ((2 * L.length - 1 : ℕ) : ℤ) ∣ x) := by
  unfold step
  refine ⟨_, rfl, fun hk hL => ?_⟩
  rw [dvd_neg]
  set k := L.length with hk'
  set A := L ++ [0] with hA
  set V := invT k A with hV
  set Pe := (List.range (2 * k - 1)).foldl (fun P _ => mulT k P V)
    ((List.range (k + 1)).map fun i => if i = 0 then 1 else 0) with hPe
  set B := 0 :: Pe.take k with hB
  have hBe : Eqv k (S B) (X * S V ^ (2 * k - 1)) := by
    rw [eqv_iff]
    intro j hj
    cases j with
    | zero => simp [hB]
    | succ j =>
      have hjk : j < k := by omega
      have h := (eqv_iff _ _ _).1 (fold_eqv k V (2 * k - 1)) j (by omega)
      rw [← hPe, coeff_S] at h
      rw [coeff_succ_X_mul, ← h, coeff_S, hB]
      simp [List.getD_eq_getElem?_getD, hjk]
  have hAlen : A.length = k + 1 := by simp [hA, hk']
  have hsum : Eqv k (S (compT k A B))
      (∑ i ∈ Finset.range (k + 1), C (A.getD i 0) * (X * S V ^ (2 * k - 1)) ^ i) := by
    refine (compT_eqv k A B).2.trans ?_
    rw [hAlen]
    unfold Eqv
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    exact (Eqv.refl k _).mul (hBe.pow i)
  have h := (eqv_iff _ _ _).1 hsum k le_rfl
  rw [coeff_S] at h
  rw [h, map_sum]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [coeff_C_mul, mul_pow, ← pow_mul, coeff_X_pow_mul', if_pos (by omega)]
  rcases Nat.lt_or_ge i k with hik | hik
  · have hAi : A.getD i 0 = L.getD i 0 := by
      have : i < L.length := by omega
      simp [hA, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    rw [hAi]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have : k ≠ 0 := by omega
      simp [coeff_one, this]
    · exact key k i hik _ _ (hL i (by omega)) h0 (deriv_dvd (S V) _ _ (by omega))
  · have : i = k := by omega
    subst this
    have : A.getD k 0 = 0 := by
      simp [hA, hk', List.getD_eq_getElem?_getD]
    rw [this, zero_mul]
    exact dvd_zero _

lemma inv (t : ℕ) : (step^[t] [1, 1]).length = t + 2 ∧ Good (step^[t] [1, 1]) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun i hi h1 => ?_⟩
    have : i = 1 := by
      simp at hi
      omega
    subst this
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨x, hx, hd⟩ := step_eq (step^[t] [1, 1])
    rw [hx]
    refine ⟨by simp [ih.1], fun i hi h1 => ?_⟩
    rcases Nat.lt_or_ge i (step^[t] [1, 1]).length with h | h
    · have := ih.2 i h h1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left h] using this
    · have e : i = (step^[t] [1, 1]).length := by
        simp at hi ih
        omega
      have := hd (by omega) ih.2
      rw [e]
      simpa [List.getD_eq_getElem?_getD] using this

end BdrAux

theorem solution : type_of% @_root_.OeisA395833.a_dvd := by
  intro n hn
  have h := BdrAux.inv (n - 1)
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · exact h.2 n (by omega) hn
  · have : n = 1 := by omega
    subst this
    simp
