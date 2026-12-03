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
import Blackdrome.Statements.OEIS_A015134_1

open OeisA015134 Function Matrix

namespace BdrSol

def A : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]
def B : Matrix (Fin 2) (Fin 2) ℤ := !![4, 7; 7, 11]

lemma A8 : A ^ 8 = 1 + (3 : ℤ) • B := by decide

lemma Apow (m : ℕ) : ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
    A ^ (8 * 3 ^ m) = 1 + (3 : ℤ) ^ (m + 1) • (B + (3 : ℤ) • C) := by
  induction m with
  | zero => exact ⟨0, by simpa using A8⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    set D := B + (3 : ℤ) • C with hD
    refine ⟨C + (3 : ℤ) ^ m • D ^ 2 + (3 : ℤ) ^ (2 * m) • D ^ 3, ?_⟩
    have e : 8 * 3 ^ (m + 1) = (8 * 3 ^ m) * 3 := by ring
    rw [e, pow_mul, hC]
    have cube : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
        (1 + X) ^ 3 = 1 + (3 : ℤ) • X + (3 : ℤ) • X ^ 2 + X ^ 3 := by
      intro X
      rw [show (3 : ℤ) • X = X + X + X by module,
        show (3 : ℤ) • X ^ 2 = X ^ 2 + X ^ 2 + X ^ 2 by module]
      noncomm_ring
    rw [cube, smul_pow, smul_pow]
    have : B + (3 : ℤ) • (C + (3 : ℤ) ^ m • D ^ 2 + (3 : ℤ) ^ (2 * m) • D ^ 3)
        = D + (3 : ℤ) ^ (m + 1) • D ^ 2 + (3 : ℤ) ^ (2 * m + 1) • D ^ 3 := by
      rw [hD]; module
    rw [this]
    module

lemma step_box {N : ℕ} (hN : 0 < N) {s : ℕ × ℕ} (h : s.1 < N ∧ s.2 < N) (k : ℕ) :
    ((step N)^[k] s).1 < N ∧ ((step N)^[k] s).2 < N := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iterate_succ_apply']
    exact ⟨ih.2, Nat.mod_lt _ hN⟩

def vec (s : ℕ × ℕ) : Fin 2 → ℤ := ![(s.1 : ℤ), (s.2 : ℤ)]

lemma step_cong (N : ℕ) (s : ℕ × ℕ) (k : ℕ) (i : Fin 2) :
    vec ((step N)^[k] s) i ≡ (A ^ k *ᵥ vec s) i [ZMOD N] := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', ← mulVec_mulVec]
    set t := (step N)^[k] s
    set w := A ^ k *ᵥ vec s
    fin_cases i
    · have : (A *ᵥ w) 0 = w 1 := by simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      change vec (step N t) 0 ≡ (A *ᵥ w) 0 [ZMOD N]
      rw [this]
      exact ih 1
    · have : (A *ᵥ w) 1 = w 0 + w 1 := by simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      change vec (step N t) 1 ≡ (A *ᵥ w) 1 [ZMOD N]
      rw [this]
      have h1 : vec (step N t) 1 = (vec t 0 + vec t 1) % (N : ℤ) := by
        simp [vec, step]
      rw [h1]
      exact (Int.mod_modEq _ _).trans ((ih 0).add (ih 1))

lemma periodic_iff {N : ℕ} (hN : 0 < N) {s : ℕ × ℕ} (h : s.1 < N ∧ s.2 < N) (k : ℕ) :
    IsPeriodicPt (step N) k s ↔ ∀ i, (N : ℤ) ∣ (A ^ k *ᵥ vec s) i - vec s i := by
  constructor
  · intro hp i
    have := step_cong N s k i
    rw [hp.eq] at this
    exact this.dvd
  · intro hd
    have key : ∀ i, vec ((step N)^[k] s) i ≡ vec s i [ZMOD N] := fun i =>
      (step_cong N s k i).trans (Int.modEq_iff_dvd.2 (hd i)).symm
    have b := step_box hN h k
    have h0 : ((step N)^[k] s).1 ≡ s.1 [MOD N] := Int.natCast_modEq_iff.1 (key 0)
    have h1 : ((step N)^[k] s).2 ≡ s.2 [MOD N] := Int.natCast_modEq_iff.1 (key 1)
    exact Prod.ext (h0.eq_of_lt_of_lt b.1 h.1) (h1.eq_of_lt_of_lt b.2 h.2)

lemma diff_eq (m : ℕ) (v : Fin 2 → ℤ) : ∃ C : Matrix (Fin 2) (Fin 2) ℤ, ∀ i,
    (A ^ (8 * 3 ^ m) *ᵥ v) i - v i = 3 ^ (m + 1) * ((B *ᵥ v) i + 3 * (C *ᵥ v) i) := by
  obtain ⟨C, hC⟩ := Apow m
  refine ⟨C, fun i => ?_⟩
  rw [hC, add_mulVec, one_mulVec, smul_mulVec, add_mulVec, smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma full_period (n : ℕ) {s : ℕ × ℕ} (h : s.1 < 3 ^ (n+1) ∧ s.2 < 3 ^ (n+1)) :
    IsPeriodicPt (step (3 ^ (n+1))) (8 * 3 ^ n) s := by
  rw [periodic_iff (by positivity) h]
  intro i
  obtain ⟨C, hC⟩ := diff_eq n (vec s)
  rw [hC i]
  push_cast
  exact dvd_mul_right _ _

def red (s : ℕ × ℕ) : ℕ × ℕ := (s.1 % 3, s.2 % 3)

lemma red_semi (n : ℕ) : Semiconj red (step (3 ^ (n+1))) (step 3) := by
  intro s
  have h3 : 3 ∣ 3 ^ (n+1) := dvd_pow_self 3 (by omega)
  simp only [red, step, Nat.mod_mod_of_dvd _ h3, Prod.mk.injEq, true_and]
  rw [Nat.add_mod]

lemma small' : ∀ x y : Fin 3, ¬ (x.val = 0 ∧ y.val = 0) →
    (step 3)^[8] (x.val, y.val) = (x.val, y.val) ∧
      ∀ r : Fin 8, (step 3)^[r.val] (x.val, y.val) = (x.val, y.val) → r.val = 0 := by
  decide

lemma small : ∀ x < 3, ∀ y < 3, ¬ (x = 0 ∧ y = 0) →
    (step 3)^[8] (x, y) = (x, y) ∧ ∀ r < 8, (step 3)^[r] (x, y) = (x, y) → r = 0 := by
  intro x hx y hy h
  have := small' ⟨x, hx⟩ ⟨y, hy⟩ h
  exact ⟨this.1, fun r hr => this.2 ⟨r, hr⟩⟩

lemma prim_period (n : ℕ) {s : ℕ × ℕ} (h : s.1 < 3 ^ (n+1) ∧ s.2 < 3 ^ (n+1))
    (hp : ¬ (3 ∣ s.1 ∧ 3 ∣ s.2)) :
    minimalPeriod (step (3 ^ (n+1))) s = 8 * 3 ^ n := by
  set p := minimalPeriod (step (3 ^ (n+1))) s with hpdef
  have hdvd : p ∣ 8 * 3 ^ n := (full_period n h).minimalPeriod_dvd
  have h8 : 8 ∣ p := by
    have hper : IsPeriodicPt (step 3) p (red s) :=
      (isPeriodicPt_minimalPeriod (step (3 ^ (n+1))) s).map (red_semi n)
    have hs := small (s.1 % 3) (Nat.mod_lt _ (by norm_num)) (s.2 % 3) (Nat.mod_lt _ (by norm_num))
      (by omega)
    have h8p : IsPeriodicPt (step 3) 8 (red s) := hs.1
    have := hper.mod h8p
    have := hs.2 (p % 8) (Nat.mod_lt _ (by norm_num)) this
    omega
  obtain ⟨q, hq⟩ := h8
  have hq3 : q ∣ 3 ^ n := by
    rw [hq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  obtain ⟨j, hj, hqj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hq3
  rcases Nat.lt_or_ge j n with hlt | hge
  swap
  · have : j = n := le_antisymm hj hge
    rw [hq, hqj, this]
  exfalso
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpm : p ∣ 8 * 3 ^ m := by
    rw [hq, hqj]
    exact mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))
  have hper : IsPeriodicPt (step (3 ^ (m+1+1))) (8 * 3 ^ m) s :=
    (isPeriodicPt_minimalPeriod (step (3 ^ (m+1+1))) s).trans_dvd hpm
  rw [periodic_iff (by positivity) h] at hper
  obtain ⟨C, hC⟩ := diff_eq m (vec s)
  have key : ∀ i, (3:ℤ) ∣ (B *ᵥ vec s) i := by
    intro i
    have := hper i
    rw [hC i] at this
    push_cast at this
    rw [pow_succ (3:ℤ) (m+1)] at this
    have := Int.dvd_of_mul_dvd_mul_left (by positivity) this
    omega
  have k0 := key 0
  have k1 := key 1
  simp [B, vec, mulVec, dotProduct, Fin.sum_univ_two] at k0 k1
  apply hp
  omega

def key (N : ℕ) (s : ℕ × ℕ) : ℕ := s.1 * N + s.2

def isMin (N : ℕ) (s : ℕ × ℕ) : Prop := ∀ k, key N s ≤ key N ((step N)^[k] s)

open Classical in
noncomputable def reps (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (isMin N)

lemma mem_box {N : ℕ} {s : ℕ × ℕ} :
    s ∈ Finset.range N ×ˢ Finset.range N ↔ s.1 < N ∧ s.2 < N := by
  simp

lemma period_le {N : ℕ} (hN : 0 < N) {s : ℕ × ℕ} (h : s.1 < N ∧ s.2 < N) :
    minimalPeriod (step N) s ≤ N * N := by
  have := Finset.card_le_card_of_injOn (fun k => (step N)^[k] s)
    (s := Finset.range (minimalPeriod (step N) s)) (t := Finset.range N ×ˢ Finset.range N)
    (fun k _ => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
      exact step_box hN h k)
    (by
      rw [Finset.coe_range]
      exact iterate_injOn_Iio_minimalPeriod)
  simpa using this

lemma a_eq (n : ℕ) : a (3 ^ (n+1)) = (reps (3 ^ (n+1))).card := by
  classical
  set N := 3 ^ (n+1) with hN
  have hN0 : 0 < N := by positivity
  have len : ∀ (m : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P],
      ((List.range m).flatMap fun x => (List.range m).filter fun y => decide (P x y)).length
      = ((Finset.range m ×ˢ Finset.range m).filter fun s => P s.1 s.2).card := by
    intro m P _
    rw [Finset.card_filter, Finset.sum_product, List.length_flatMap]
    rw [Finset.sum_eq_multiset_sum]
    simp only [Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [← Finset.card_filter]
    rfl
  unfold a
  rw [len N (fun x y => ∀ k < N * N, x * N + y ≤
    ((step N)^[k] (x, y)).1 * N + ((step N)^[k] (x, y)).2)]
  unfold reps
  congr 1
  apply Finset.filter_congr
  intro s hs
  rw [mem_box] at hs
  constructor
  · intro H k
    have hper : IsPeriodicPt (step N) (8 * 3 ^ n) s := full_period n hs
    have hpos : 0 < minimalPeriod (step N) s :=
      hper.minimalPeriod_pos (by positivity)
    have := H (k % minimalPeriod (step N) s)
      (lt_of_lt_of_le (Nat.mod_lt _ hpos) (period_le hN0 hs))
    rw [Prod.mk.eta, iterate_mod_minimalPeriod_eq] at this
    exact this
  · intro H k _
    exact H k

open Classical in
lemma prim_count (n : ℕ) :
    ((reps (3 ^ (n+1))).filter fun s => ¬ (3 ∣ s.1 ∧ 3 ∣ s.2)).card = 3 ^ n := by
  set N := 3 ^ (n+1) with hN
  have hN0 : 0 < N := by positivity
  set R := (reps N).filter fun s => ¬ (3 ∣ s.1 ∧ 3 ∣ s.2) with hR
  set T := (Finset.range N ×ˢ Finset.range N).filter fun s => ¬ (3 ∣ s.1 ∧ 3 ∣ s.2) with hT
  set p := 8 * 3 ^ n with hp
  have hp0 : 0 < p := by positivity

  have inv1 : ∀ s : ℕ × ℕ, ¬ (3 ∣ s.1 ∧ 3 ∣ s.2) → ¬ (3 ∣ (step N s).1 ∧ 3 ∣ (step N s).2) := by
    intro s hs ⟨h1, h2⟩
    apply hs
    have h3 : 3 ∣ N := dvd_pow_self 3 (by omega)
    simp only [step] at h1 h2
    rw [Nat.dvd_mod_iff h3] at h2
    exact ⟨(Nat.dvd_add_left h1).1 h2, h1⟩
  have inv : ∀ k (s : ℕ × ℕ), ¬ (3 ∣ s.1 ∧ 3 ∣ s.2) →
      ¬ (3 ∣ ((step N)^[k] s).1 ∧ 3 ∣ ((step N)^[k] s).2) := by
    intro k s hs
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      rw [iterate_succ_apply']
      exact inv1 _ ih
  have memR : ∀ s ∈ R, (s.1 < N ∧ s.2 < N) ∧ isMin N s ∧ ¬ (3 ∣ s.1 ∧ 3 ∣ s.2) := by
    intro s hs
    simp only [hR, reps, Finset.mem_filter, mem_box] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  have keyinj : ∀ s t : ℕ × ℕ, s.2 < N → t.2 < N → key N s = key N t → s = t := by
    intro s t hs ht h
    unfold key at h
    have h2 : s.2 = t.2 := by
      have := congrArg (· % N) h
      simpa [Nat.mul_add_mod', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] using this
    have h1 : s.1 * N = t.1 * N := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hN0 h1) h2
  have card : (R ×ˢ Finset.range p).card = T.card := by
    apply Finset.card_bij (fun q _ => (step N)^[q.2] q.1)
    · intro q hq
      rw [Finset.mem_product] at hq
      obtain ⟨hb, _, hpr⟩ := memR _ hq.1
      rw [hT, Finset.mem_filter, mem_box]
      exact ⟨step_box hN0 hb _, inv _ _ hpr⟩
    · intro q hq r hr h
      rw [Finset.mem_product, Finset.mem_range] at hq hr
      obtain ⟨hb, hm, hpr⟩ := memR _ hq.1
      obtain ⟨hb', hm', hpr'⟩ := memR _ hr.1
      have back : ∀ (s t : ℕ × ℕ) (i j : ℕ), (s.1 < N ∧ s.2 < N) → j ≤ p →
          (step N)^[i] s = (step N)^[j] t → (t.1 < N ∧ t.2 < N) →
          (step N)^[p - j + i] s = t := by
        intro s t i j _ hj he ht
        rw [iterate_add_apply, he, ← iterate_add_apply, Nat.sub_add_cancel hj]
        exact full_period n ht
      have e1 := back q.1 r.1 q.2 r.2 hb hr.2.le h hb'
      have e2 := back r.1 q.1 r.2 q.2 hb' hq.2.le h.symm hb
      have l1 := hm (p - r.2 + q.2)
      have l2 := hm' (p - q.2 + r.2)
      rw [e1] at l1
      rw [e2] at l2
      have hqr : q.1 = r.1 := keyinj _ _ hb.2 hb'.2 (le_antisymm l1 l2)
      have hij : q.2 = r.2 := by
        have mp := prim_period n hb hpr
        rw [← hqr] at h
        exact iterate_injOn_Iio_minimalPeriod (f := step N) (x := q.1)
          (by rw [Set.mem_Iio, mp]; exact hq.2) (by rw [Set.mem_Iio, mp]; exact hr.2) h
      exact Prod.ext hqr hij
    · intro t ht
      rw [hT, Finset.mem_filter, mem_box] at ht
      obtain ⟨hb, hpr⟩ := ht
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range p)
        (fun i => key N ((step N)^[i] t)) ⟨0, Finset.mem_range.2 hp0⟩
      rw [Finset.mem_range] at hi
      set s := (step N)^[i] t with hs
      have hsb : s.1 < N ∧ s.2 < N := step_box hN0 hb i
      have hsmin : isMin N s := by
        intro k
        have per : IsPeriodicPt (step N) p t := full_period n hb
        have : (step N)^[k] s = (step N)^[(k + i) % p] t := by
          rw [hs, ← iterate_add_apply, per.iterate_mod_apply]
        rw [this]
        exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ hp0))
      have hsR : s ∈ R := by
        simp only [hR, reps, Finset.mem_filter, mem_box]
        exact ⟨⟨hsb, hsmin⟩, inv _ _ hpr⟩
      have per : IsPeriodicPt (step N) p t := full_period n hb
      refine ⟨(s, (p - i) % p), Finset.mem_product.2
        ⟨hsR, Finset.mem_range.2 (Nat.mod_lt _ hp0)⟩, ?_⟩
      have pers : IsPeriodicPt (step N) p s := full_period n hsb
      change (step N)^[(p - i) % p] s = t
      rw [pers.iterate_mod_apply, hs, ← iterate_add_apply, Nat.sub_add_cancel hi.le]
      exact per
  have Tcard : T.card + 3 ^ n * 3 ^ n = N * N := by
    have compl : ((Finset.range N ×ˢ Finset.range N).filter
        fun s => (3 ∣ s.1 ∧ 3 ∣ s.2)).card = 3 ^ n * 3 ^ n := by
      have : ((Finset.range N ×ˢ Finset.range N).filter fun s => (3 ∣ s.1 ∧ 3 ∣ s.2))
          = (Finset.range (3^n) ×ˢ Finset.range (3^n)).image fun s => (3 * s.1, 3 * s.2) := by
        have e : N = 3 * 3 ^ n := by rw [hN, pow_succ']
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, mem_box, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, hy⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
          exact ⟨(u, v), ⟨by dsimp; omega, by dsimp; omega⟩, hu.symm, hv.symm⟩
        · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, h1, h2⟩
          dsimp at hu hv h1 h2
          exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      rw [this, Finset.card_image_of_injective, Finset.card_product, Finset.card_range]
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.range N ×ˢ Finset.range N) (fun s => (3 ∣ s.1 ∧ 3 ∣ s.2))
    rw [compl, Finset.card_product, Finset.card_range, ← hT] at this
    omega
  rw [Finset.card_product, Finset.card_range] at card
  have e : N * N = p * 3 ^ n + 3 ^ n * 3 ^ n := by
    rw [hN, hp, pow_succ]; ring
  have : R.card * p = 3 ^ n * p := by
    rw [card, Nat.mul_comm (3^n) p]; omega
  exact Nat.eq_of_mul_eq_mul_right hp0 this

lemma lex {M x y u v : ℕ} (hy : y < M) (hv : v < M) :
    x * M + y ≤ u * M + v ↔ x < u ∨ (x = u ∧ y ≤ v) := by
  rcases lt_trichotomy x u with h | h | h
  · have : (x + 1) * M ≤ u * M := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · exact fun _ => Or.inl h
    · intro _; omega
  · subst h; simp
  · have : (u + 1) * M ≤ x * M := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · intro _; omega
    · omega

open Classical in
lemma nonprim_count (n : ℕ) :
    ((reps (3 ^ (n+1))).filter fun s => (3 ∣ s.1 ∧ 3 ∣ s.2)).card = (reps (3 ^ n)).card := by
  set M := 3 ^ n with hM
  have hM0 : 0 < M := by positivity
  have e : 3 ^ (n+1) = 3 * M := by rw [hM, pow_succ']
  rw [e]
  set f : ℕ × ℕ → ℕ × ℕ := fun s => (3 * s.1, 3 * s.2) with hf
  have semi : Semiconj f (step M) (step (3 * M)) := by
    intro s
    simp only [hf, step, Prod.mk.injEq, true_and]
    rw [← mul_add, Nat.mul_mod_mul_left]
  have minIff : ∀ s : ℕ × ℕ, s.1 < M → s.2 < M → (isMin (3 * M) (f s) ↔ isMin M s) := by
    intro s h1 h2
    apply forall_congr'
    intro k
    rw [← (semi.iterate_right k).eq]
    have b := step_box hM0 ⟨h1, h2⟩ k
    set t := (step M)^[k] s
    unfold key
    simp only [hf]
    rw [lex (by omega) (by omega), lex h2 b.2]
    omega
  have : ((reps (3 * M)).filter fun s => (3 ∣ s.1 ∧ 3 ∣ s.2)) = (reps M).image f := by
    ext ⟨x, y⟩
    simp only [reps, Finset.mem_filter, mem_box, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hm⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
      have hu' : u < M := by omega
      have hv' : v < M := by omega
      have hxy : f (u, v) = (x, y) := by simp [hf, hu, hv]
      refine ⟨(u, v), ⟨⟨hu', hv'⟩, ?_⟩, hxy⟩
      rw [← minIff (u, v) hu' hv', hxy]
      exact hm
    · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hm⟩, h⟩
      have hm' := (minIff (u, v) hu hv).2 hm
      rw [h] at hm'
      simp only [hf, Prod.mk.injEq] at h
      dsimp at hu hv
      exact ⟨⟨⟨by omega, by omega⟩, hm'⟩, by omega, by omega⟩
  rw [this, Finset.card_image_of_injective]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [hf, Prod.mk.injEq] at h ⊢
  omega

lemma reps_one : (reps 1).card = 1 := by
  have : reps 1 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [reps, Finset.mem_filter, mem_box, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩; omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, fun k => by simp [key]⟩
  rw [this]; rfl

lemma reps_count (n : ℕ) : 2 * (reps (3 ^ n)).card = 3 ^ n + 1 := by
  induction n with
  | zero => simp [reps_one]
  | succ n ih =>
    classical
    have := Finset.card_filter_add_card_filter_not
      (s := reps (3 ^ (n+1))) (fun s => (3 ∣ s.1 ∧ 3 ∣ s.2))
    rw [nonprim_count, prim_count] at this
    rw [← this, pow_succ]
    omega

end BdrSol

theorem solution : type_of% @_root_.OeisA015134.a015134_three_pow := by
  intro n
  cases n with
  | zero => exact a_1
  | succ n =>
    rw [BdrSol.a_eq]
    have := BdrSol.reps_count (n+1)
    omega
