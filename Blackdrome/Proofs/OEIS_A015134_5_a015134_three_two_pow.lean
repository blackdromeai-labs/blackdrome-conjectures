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
import Blackdrome.Statements.OEIS_A015134_5

open Function Finset

namespace Sol

noncomputable section

section Orbit
variable {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (hf : Injective f)
include hf

lemma per_pos (p : α) : 0 < minimalPeriod f p :=
  minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts p)

def orb (f : α → α) (p : α) : Finset α := (range (minimalPeriod f p)).image fun k => f^[k] p

lemma mem_orb (p q : α) : q ∈ orb f p ↔ ∃ k, f^[k] p = q := by
  simp only [orb, mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, _, h⟩; exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨k % minimalPeriod f p, Nat.mod_lt _ (per_pos f hf p), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, h]

lemma card_orb (p : α) : (orb f p).card = minimalPeriod f p := by
  rw [orb, card_image_of_injOn, card_range]
  intro i hi j hj h
  rw [coe_range] at hi hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

lemma orb_symm (p q : α) (h : q ∈ orb f p) : p ∈ orb f q := by
  rw [mem_orb f hf] at h ⊢
  obtain ⟨k, rfl⟩ := h
  refine ⟨minimalPeriod f p * (k+1) - k, ?_⟩
  rw [← iterate_add_apply]
  have h1 : k ≤ minimalPeriod f p * (k+1) := by
    have := Nat.mul_le_mul_right (k+1) (per_pos f hf p)
    omega
  rw [Nat.sub_add_cancel h1]
  exact (isPeriodicPt_minimalPeriod f p).mul_const _

lemma per_orb (p q : α) (h : q ∈ orb f p) : minimalPeriod f q = minimalPeriod f p := by
  rw [mem_orb f hf] at h
  obtain ⟨k, rfl⟩ := h
  exact minimalPeriod_apply_iterate (hf.mem_periodicPts p) k

lemma count (key : α → ℕ) (hkey : Injective key)
    [DecidablePred fun p => ∀ k, key p ≤ key (f^[k] p)] :
    (((univ.filter fun p => ∀ k, key p ≤ key (f^[k] p)).card : ℕ) : ℚ)
      = ∑ p, (1 : ℚ) / minimalPeriod f p := by
  set M := univ.filter fun p => ∀ k, key p ≤ key (f^[k] p) with hM
  have huniq : ∀ p, M.filter (fun q => p ∈ orb f q) = (M.filter (fun q => p ∈ orb f q)) ∧
      (M.filter (fun q => p ∈ orb f q)).card = 1 := by
    intro p
    refine ⟨rfl, ?_⟩
    rw [card_eq_one]
    have hne : (orb f p).Nonempty := by
      rw [← card_pos, card_orb f hf]; exact per_pos f hf p
    obtain ⟨m, hm, hmin⟩ := exists_min_image (orb f p) key hne
    have hmM : m ∈ M := by
      rw [hM, mem_filter]
      refine ⟨mem_univ _, fun k => hmin _ ?_⟩
      rw [mem_orb f hf] at hm ⊢
      obtain ⟨j, rfl⟩ := hm
      exact ⟨k + j, iterate_add_apply _ _ _ _⟩
    refine ⟨m, ?_⟩
    ext q
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq, hpq⟩
      have hqp := orb_symm f hf _ _ hpq
      apply hkey
      apply le_antisymm
      · have hmq : m ∈ orb f q := by
          rw [mem_orb f hf] at hm hpq ⊢
          obtain ⟨j, rfl⟩ := hm
          obtain ⟨i, rfl⟩ := hpq
          exact ⟨j + i, iterate_add_apply _ _ _ _⟩
        rw [mem_orb f hf] at hmq
        obtain ⟨j, hj⟩ := hmq
        rw [← hj]
        exact (mem_filter.1 hq).2 j
      · exact hmin _ hqp
    · rintro rfl
      exact ⟨hmM, orb_symm f hf _ _ hm⟩
  symm
  calc ∑ p, (1 : ℚ) / minimalPeriod f p
      = ∑ p, ∑ q ∈ M, if p ∈ orb f q then (1 : ℚ) / minimalPeriod f p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, sum_const, (huniq p).2, one_smul]
    _ = ∑ q ∈ M, ∑ p, if p ∈ orb f q then (1 : ℚ) / minimalPeriod f p else 0 := sum_comm
    _ = ∑ q ∈ M, (1 : ℚ) := by
        refine sum_congr rfl fun q _ => ?_
        rw [← sum_filter, filter_mem_eq_inter, univ_inter,
          sum_congr rfl (g := fun _ => (1 : ℚ) / minimalPeriod f q)
            (fun p hp => by rw [per_orb f hf q p hp]),
          sum_const, card_orb f hf, nsmul_eq_mul, mul_one_div, div_self]
        exact_mod_cast (per_pos f hf q).ne'
    _ = M.card := by simp

end Orbit

def G (R : Type*) [AddCommGroup R] : R × R →+ R × R where
  toFun p := (p.2, p.1 + p.2)
  map_zero' := by simp
  map_add' a b := by
    ext
    · simp
    · simp; abel

lemma G_apply {R : Type*} [AddCommGroup R] (p : R × R) : G R p = (p.2, p.1 + p.2) := rfl

lemma G_inj (R : Type*) [AddCommGroup R] : Injective (G R) := by
  intro a b h
  simp only [G_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext (add_right_cancel h2) h1

lemma semi {R S : Type*} [AddCommGroup R] [AddCommGroup S] (φ : R →+ S) (k : ℕ) (p : R × R) :
    Prod.map φ φ ((G R)^[k] p) = (G S)^[k] (Prod.map φ φ p) := by
  have : Semiconj (Prod.map φ φ) (G R) (G S) := by
    intro q; simp [G_apply, Prod.map, map_add]
  exact (this.iterate_right k) p

lemma per_inj {R S : Type*} [AddCommGroup R] [AddCommGroup S] (φ : R →+ S) (hφ : Injective φ)
    (p : R × R) : minimalPeriod (G S) (Prod.map φ φ p) = minimalPeriod (G R) p := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  unfold IsPeriodicPt IsFixedPt
  rw [← semi]
  exact (hφ.prodMap hφ).eq_iff

lemma iter_add {R : Type*} [AddCommGroup R] (k : ℕ) (p q : R × R) :
    (G R)^[k] (p + q) = (G R)^[k] p + (G R)^[k] q :=
  iterate_map_add (G R) k p q

lemma key_id (j : ℕ) : ∃ c d : ℤ, (j = 0 → Even c ∧ Odd d) ∧ (j ≠ 0 → Odd c ∧ Even d) ∧
    ∀ (R : Type) [AddCommGroup R] (p : R × R),
      (G R)^[3 * 2^j] p = p + (2^(j+1) : ℤ) • (c • p + d • G R p) := by
  induction j with
  | zero =>
    refine ⟨0, 1, fun _ => ⟨Even.zero, odd_one⟩, fun h => absurd rfl h, ?_⟩
    intro R _ p
    show G R (G R (G R p)) = _
    ext <;> simp [G_apply] <;> abel
  | succ j ih =>
    obtain ⟨c, d, hpar, hpar', h⟩ := ih
    set c' := c + 2^j * (c^2 + d^2) with hc'
    set d' := d + 2^j * (2*c*d + d^2) with hd'
    have hnew : Odd c' ∧ Even d' := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · obtain ⟨hc, hd⟩ := hpar hj
        subst hj
        constructor
        · rw [hc', pow_zero, one_mul]
          exact hc.add_odd ((hc.pow_of_ne_zero two_ne_zero).add_odd hd.pow)
        · rw [hd', pow_zero, one_mul]
          have : Odd (2*c*d + d^2) := (((even_two_mul c).mul_right d)).add_odd hd.pow
          exact hd.add_odd this
      · obtain ⟨hc, hd⟩ := hpar' hj.ne'
        have he : Even ((2:ℤ)^j) := even_two.pow_of_ne_zero hj.ne'
        exact ⟨hc.add_even (he.mul_right _), hd.add (he.mul_right _)⟩
    refine ⟨c', d', fun h => absurd h (Nat.succ_ne_zero j), fun _ => hnew, ?_⟩
    intro R _ p
    have e : 3 * 2^(j+1) = 3 * 2^j + 3 * 2^j := by rw [pow_succ]; ring
    rw [e, iterate_add_apply, h R p, h R]
    have hG : G R (p + (2^(j+1) : ℤ) • (c • p + d • G R p))
        = G R p + (2^(j+1) : ℤ) • (c • G R p + d • G R (G R p)) := by
      simp only [map_add, map_zsmul]
    rw [hG]
    have hG2 : G R (G R p) = G R p + p := by
      ext <;> simp [G_apply] <;> abel
    rw [hG2, hc', hd', pow_succ (2:ℤ) (j+1), pow_succ (2:ℤ) j]
    module

lemma per2 (q : ZMod 2 × ZMod 2) (hq : q ≠ 0) : minimalPeriod (G (ZMod 2)) q = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply minimalPeriod_eq_prime
  · unfold IsPeriodicPt IsFixedPt
    revert q; decide
  · unfold IsFixedPt
    revert q; decide

lemma per3 (q : ZMod 3 × ZMod 3) :
    minimalPeriod (G (ZMod 3)) q = if q = 0 then 1 else 8 := by
  split_ifs with h
  · subst h
    rw [minimalPeriod_eq_one_iff_isFixedPt]
    exact map_zero _
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h8 : minimalPeriod (G (ZMod 3)) q = 2^(2+1) := by
      apply minimalPeriod_eq_prime_pow
      · unfold IsPeriodicPt IsFixedPt
        revert q; decide
      · unfold IsPeriodicPt IsFixedPt
        revert q; decide
    simpa using h8

lemma prim (n : ℕ) (p : ZMod (2^(n+1)) × ZMod (2^(n+1)))
    (r : ZMod (2^(n+1)) →+* ZMod 2) (hp : Prod.map r r p ≠ 0) :
    minimalPeriod (G (ZMod (2^(n+1)))) p = 3 * 2^n := by
  have hper : IsPeriodicPt (G (ZMod (2^(n+1)))) (3 * 2^n) p := by
    obtain ⟨c, d, _, _, h⟩ := key_id n
    unfold IsPeriodicPt IsFixedPt
    rw [h (ZMod (2^(n+1))) p]
    have h0 : ((2:ℤ)^(n+1)) • (c • p + d • G (ZMod (2^(n+1))) p) = 0 := by
      have : ((2^(n+1) : ℕ) : ZMod (2^(n+1))) = 0 := ZMod.natCast_self _
      push_cast at this
      ext <;> simp [this]
    rw [h0, add_zero]
  have hdvd := hper.minimalPeriod_dvd
  have not1 : ¬ IsPeriodicPt (G (ZMod (2^(n+1)))) (2^n) p := by
    intro h
    have h' : IsPeriodicPt (G (ZMod 2)) (2^n) (Prod.map r r p) := by
      unfold IsPeriodicPt IsFixedPt
      have := semi r.toAddMonoidHom (2^n) p
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at this
      rw [← this, h.eq]
    have := h'.minimalPeriod_dvd
    rw [per2 _ hp] at this
    have := Nat.prime_three.dvd_of_dvd_pow this
    omega
  have not2 : ∀ m, n = m + 1 → ¬ IsPeriodicPt (G (ZMod (2^(n+1)))) (3 * 2^m) p := by
    intro m hm h
    obtain ⟨c, d, hpar0, hpar1, hk⟩ := key_id m
    have hpar : (Even c ∧ Odd d) ∨ (Odd c ∧ Even d) := by
      rcases eq_or_ne m 0 with h0 | h0
      · exact Or.inl (hpar0 h0)
      · exact Or.inr (hpar1 h0)
    have h1 := h.eq
    rw [hk (ZMod (2^(n+1))) p] at h1
    have h2 : ((2:ℤ)^(m+1)) • (c • p + d • G (ZMod (2^(n+1))) p) = 0 := by
      simpa using h1
    set w := c • p + d • G (ZMod (2^(n+1))) p with hw
    have red : ∀ z : ZMod (2^(n+1)), ((2:ℤ)^(m+1)) • z = 0 → r z = 0 := by
      intro z hz
      have hz' : ((2^(m+1) * z.val : ℕ) : ZMod (2^(n+1))) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        simpa using hz
      rw [ZMod.natCast_eq_zero_iff] at hz'
      have hz'' : 2^(m+1) * 2 ∣ 2^(m+1) * z.val := by
        subst hm
        rw [← pow_succ]
        exact hz'
      have h3 : 2 ∣ z.val := Nat.dvd_of_mul_dvd_mul_left (by positivity) hz''
      have : r z = (z.val : ZMod 2) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        rw [map_natCast]
      rw [this, ZMod.natCast_eq_zero_iff]
      exact h3
    have h3 : Prod.map r r w = 0 := by
      apply Prod.ext
      · exact red _ (congrArg Prod.fst h2)
      · exact red _ (congrArg Prod.snd h2)
    have h4 : Prod.map r r w = c • Prod.map r r p + d • G (ZMod 2) (Prod.map r r p) := by
      rw [hw]
      ext <;> simp [G_apply, Prod.map]
    rw [h4] at h3
    have ev : ∀ k : ℤ, Even k → (k : ZMod 2) = 0 := by
      intro k hk
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hk.two_dvd
    have od : ∀ k : ℤ, Odd k → (k : ZMod 2) = 1 := by
      intro k hk
      obtain ⟨t, rfl⟩ := hk
      have : (2 : ZMod 2) = 0 := by decide
      push_cast; rw [this]; ring
    have zs : ∀ (k : ℤ) (v : ZMod 2 × ZMod 2), k • v = (k : ZMod 2) • v := by
      intro k v; ext <;> simp
    rw [zs c, zs d] at h3
    rcases hpar with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [ev c hc, od d hd, zero_smul, one_smul, zero_add] at h3
      exact hp (G_inj _ (h3.trans (map_zero _).symm))
    · rw [od c hc, ev d hd, zero_smul, one_smul, add_zero] at h3
      exact hp h3
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.1 hdvd
  rcases (Nat.dvd_prime Nat.prime_three).1 ha with ha1 | ha3
  · exfalso
    apply not1
    apply (isPeriodicPt_iff_minimalPeriod_dvd).2
    rw [← hab, ha1, one_mul]; exact hb
  · obtain ⟨k, hk, hbk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hb
    rcases eq_or_lt_of_le hk with hkn | hkn
    · rw [← hab, ha3, hbk, hkn]
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      apply not2 m hm
      apply (isPeriodicPt_iff_minimalPeriod_dvd).2
      rw [← hab, ha3, hbk]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))

def F (L : ℕ) : ℚ := 1 / L + 8 / (Nat.lcm 8 L : ℕ)

def S (m : ℕ) [NeZero m] : ℚ := ∑ p : ZMod m × ZMod m, F (minimalPeriod (G (ZMod m)) p)

lemma step_S (n : ℕ) : S (2^(n+1)) = S (2^n) + 3 * 4^n * F (3 * 2^n) := by
  have hdv : (2:ℕ) ∣ 2^(n+1) := dvd_pow_self _ (by omega)
  let r : ZMod (2^(n+1)) →+* ZMod 2 := ZMod.castHom hdv (ZMod 2)
  let g : ℤ →+ ZMod (2^(n+1)) :=
    (AddMonoidHom.mulLeft (2 : ZMod (2^(n+1)))).comp (Int.castAddHom _)
  have hg : g ((2^n : ℕ) : ℤ) = 0 := by
    have : (2 : ZMod (2^(n+1))) * 2^n = 0 := by
      rw [← pow_succ']
      have := ZMod.natCast_self (2^(n+1))
      push_cast at this
      exact this
    simpa [g] using this
  let ι : ZMod (2^n) →+ ZMod (2^(n+1)) := ZMod.lift (2^n) ⟨g, hg⟩
  have ι_nat : ∀ k : ℕ, ι (k : ZMod (2^n)) = ((2 * k : ℕ) : ZMod (2^(n+1))) := by
    intro k
    have := ZMod.lift_coe (2^n) ⟨g, hg⟩ (k : ℤ)
    simpa [ι, g] using this
  have ι_val : ∀ x, ι x = ((2 * x.val : ℕ) : ZMod (2^(n+1))) := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ι_nat _
  have ι_inj : Injective ι := by
    intro x y h
    rw [ι_val, ι_val] at h
    replace h := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at h
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have e : 2^(n+1) = 2 * 2^n := by rw [pow_succ']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact ZMod.val_injective _ (by omega)
  have r_val : ∀ z, r z = (z.val : ZMod 2) := by
    intro z
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast]
  have ker : ∀ z, r z = 0 ↔ ∃ x, ι x = z := by
    intro z
    constructor
    · intro h
      rw [r_val, ZMod.natCast_eq_zero_iff] at h
      refine ⟨((z.val / 2 : ℕ) : ZMod (2^n)), ?_⟩
      rw [ι_nat, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]
    · rintro ⟨x, rfl⟩
      rw [ι_val, map_natCast, ZMod.natCast_eq_zero_iff]
      exact dvd_mul_right _ _
  have hfil : univ.filter (fun p => Prod.map r r p = 0)
      = univ.image (Prod.map ι ι) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (ker p.1).1 (congrArg Prod.fst h)
      obtain ⟨y, hy⟩ := (ker p.2).1 (congrArg Prod.snd h)
      exact ⟨(x, y), Prod.ext hx hy⟩
    · rintro ⟨q, rfl⟩
      exact Prod.ext ((ker _).2 ⟨q.1, rfl⟩) ((ker _).2 ⟨q.2, rfl⟩)
  have hinj : Injective (Prod.map ι ι) := ι_inj.prodMap ι_inj
  unfold S
  rw [← sum_filter_add_sum_filter_not univ (fun p => Prod.map r r p = 0)]
  congr 1
  · rw [hfil, sum_image hinj.injOn]
    exact sum_congr rfl fun q _ => by rw [per_inj ι ι_inj]
  · rw [sum_congr rfl (g := fun _ => F (3 * 2^n))
      (fun p hp => by rw [prim n p r (mem_filter.1 hp).2]), sum_const, nsmul_eq_mul]
    congr 1
    have h1 := card_filter_add_card_filter_not (s := univ) (fun p => Prod.map r r p = 0)
    rw [hfil, card_image_of_injective _ hinj] at h1
    simp only [card_univ, Fintype.card_prod, ZMod.card] at h1
    have e : 2^(n+1) * 2^(n+1) = 4 * 4^n := by
      rw [show (4:ℕ) = 2*2 by norm_num, mul_pow, pow_succ]; ring
    have e' : 2^n * 2^n = 4^n := by
      rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]
    rw [e, e'] at h1
    have h2 : (filter (fun p => ¬Prod.map r r p = 0) univ).card = 3 * 4^n := by
      omega
    exact_mod_cast h2

lemma S_zero : S (2^0) = 2 := by
  have : ∀ p : ZMod (2^0) × ZMod (2^0), minimalPeriod (G (ZMod (2^0))) p = 1 := by
    intro p
    rw [minimalPeriod_eq_one_iff_isFixedPt]
    have : Subsingleton (ZMod (2^0)) := inferInstanceAs (Subsingleton (Fin 1))
    exact Subsingleton.elim _ _
  unfold S
  simp only [this]
  rw [sum_const, card_univ, Fintype.card_prod, ZMod.card]
  norm_num [F]

lemma S_formula (k : ℕ) : S (2^(k+3)) = 9 * 2^(k+3) - 42 := by
  induction k with
  | zero =>
    show S (2^(2+1)) = _
    rw [step_S 2, show S (2^2) = S (2^(1+1)) from rfl, step_S 1,
      show S (2^1) = S (2^(0+1)) from rfl, step_S 0, S_zero]
    have a : Nat.lcm 8 3 = 24 := by decide
    have b : Nat.lcm 8 6 = 24 := by decide
    have c : Nat.lcm 8 12 = 24 := by decide
    norm_num [F, a, b, c]
  | succ k ih =>
    show S (2^((k+3)+1)) = _
    rw [step_S, ih]
    have h : Nat.lcm 8 (3 * 2^(k+3)) = 3 * 2^(k+3) := by
      apply Nat.lcm_eq_right
      exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega : 3 ≤ k+3)) 3
    unfold F
    rw [h]
    have e : (4:ℚ)^(k+3) = 2^(k+3) * 2^(k+3) := by
      rw [← mul_pow]; norm_num
    rw [e]
    push_cast
    rw [show k+1+3 = (k+3)+1 by ring, pow_succ (2:ℚ) (k+3)]
    have : (2:ℚ)^(k+3) ≠ 0 := by positivity
    field_simp
    ring

lemma a_eq (m : ℕ) [NeZero m] :
    (OeisA015134.a m : ℚ) = ∑ p : ZMod m × ZMod m, (1 : ℚ) / minimalPeriod (G (ZMod m)) p := by
  let key : ZMod m × ZMod m → ℕ := fun p => p.1.val * m + p.2.val
  have hkey : Injective key := by
    intro p q h
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have d : ∀ p : ZMod m × ZMod m, key p / m = p.1.val ∧ key p % m = p.2.val := by
      intro p
      constructor
      · simp only [key]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), Nat.zero_add]
      · simp only [key]
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    apply Prod.ext
    · apply ZMod.val_injective
      rw [← (d p).1, ← (d q).1, h]
    · apply ZMod.val_injective
      rw [← (d p).2, ← (d q).2, h]
  classical
  rw [← count (G (ZMod m)) (G_inj _) key hkey]
  congr 1
  have h1 : OeisA015134.a m = ((range m ×ˢ range m).filter fun q => ∀ k < m * m,
      q.1 * m + q.2 ≤ ((OeisA015134.step m)^[k] q).1 * m + ((OeisA015134.step m)^[k] q).2).card := by
    rw [card_filter, sum_product]
    unfold OeisA015134.a
    rw [List.length_flatMap]
    simp only [← card_filter]
    rfl
  rw [h1]
  have it : ∀ x y, x < m → y < m → ∀ k,
      ((OeisA015134.step m)^[k] (x, y)).1 < m ∧ ((OeisA015134.step m)^[k] (x, y)).2 < m ∧
      (G (ZMod m))^[k] ((x : ZMod m), (y : ZMod m))
        = ((((OeisA015134.step m)^[k] (x, y)).1 : ZMod m),
           (((OeisA015134.step m)^[k] (x, y)).2 : ZMod m)) := by
    intro x y hx hy k
    induction k with
    | zero => exact ⟨hx, hy, rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [iterate_succ_apply', iterate_succ_apply', h3]
      refine ⟨h2, Nat.mod_lt _ (by omega), ?_⟩
      simp [OeisA015134.step, G_apply]
  have kk : ∀ x y, x < m → y < m → ∀ k,
      key ((G (ZMod m))^[k] ((x : ZMod m), (y : ZMod m)))
        = ((OeisA015134.step m)^[k] (x, y)).1 * m + ((OeisA015134.step m)^[k] (x, y)).2 := by
    intro x y hx hy k
    obtain ⟨h1, h2, h3⟩ := it x y hx hy k
    rw [h3]
    simp only [key, ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2]
  have allk : ∀ p : ZMod m × ZMod m, (∀ k < m * m, key p ≤ key ((G (ZMod m))^[k] p)) →
      ∀ k, key p ≤ key ((G (ZMod m))^[k] p) := by
    intro p h k
    rw [← iterate_mod_minimalPeriod_eq]
    apply h
    refine lt_of_lt_of_le (Nat.mod_lt _ (per_pos _ (G_inj _) p)) ?_
    rw [← card_orb _ (G_inj (ZMod m))]
    refine le_trans (card_le_univ _) ?_
    rw [Fintype.card_prod, ZMod.card]
  refine card_bij (fun (q : ℕ × ℕ) _ => ((q.1 : ZMod m), (q.2 : ZMod m))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hq
    rw [mem_filter, mem_product, Finset.mem_range, Finset.mem_range] at hq
    obtain ⟨⟨hx, hy⟩, h⟩ := hq
    rw [mem_filter]
    refine ⟨mem_univ _, allk _ fun k hk => ?_⟩
    have h0 := kk x y hx hy 0
    simp only [iterate_zero_apply] at h0
    rw [h0, kk x y hx hy k]
    exact h k hk
  · rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' h
    rw [mem_filter, mem_product, Finset.mem_range, Finset.mem_range] at hq hq'
    simp only [Prod.mk.injEq] at h
    have e1 := congrArg ZMod.val h.1
    have e2 := congrArg ZMod.val h.2
    rw [ZMod.val_cast_of_lt hq.1.1, ZMod.val_cast_of_lt hq'.1.1] at e1
    rw [ZMod.val_cast_of_lt hq.1.2, ZMod.val_cast_of_lt hq'.1.2] at e2
    exact Prod.ext e1 e2
  · intro p hp
    have hx := ZMod.val_lt p.1
    have hy := ZMod.val_lt p.2
    have ep : (((p.1.val : ℕ) : ZMod m), ((p.2.val : ℕ) : ZMod m)) = p := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    refine ⟨(p.1.val, p.2.val), ?_, ep⟩
    rw [mem_filter, mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨hx, hy⟩, fun k _ => ?_⟩
    have h := (mem_filter.1 hp).2 k
    have h0 := kk _ _ hx hy 0
    simp only [iterate_zero_apply] at h0
    rw [← h0, ← kk _ _ hx hy k, ep]
    exact h

lemma crt (n : ℕ) [NeZero (3 * 2^n)] :
    ∑ p : ZMod (3 * 2^n) × ZMod (3 * 2^n), (1 : ℚ) / minimalPeriod (G (ZMod (3 * 2^n))) p
      = S (2^n) := by
  have hc : Nat.Coprime 3 (2^n) := Nat.Coprime.pow_right n (by decide)
  let e := ZMod.chineseRemainder hc
  let E : ZMod (3 * 2^n) × ZMod (3 * 2^n) ≃ (ZMod 3 × ZMod 3) × (ZMod (2^n) × ZMod (2^n)) :=
    (Equiv.prodCongr e.toEquiv e.toEquiv).trans (Equiv.prodProdProdComm _ _ _ _)
  have hper : ∀ p, minimalPeriod (G (ZMod (3 * 2^n))) p
      = Nat.lcm (minimalPeriod (G (ZMod 3)) (E p).1) (minimalPeriod (G (ZMod (2^n))) (E p).2) := by
    intro p
    have h1 := per_inj e.toRingHom.toAddMonoidHom e.injective p
    rw [← h1]
    let q := Prod.map e.toRingHom.toAddMonoidHom e.toRingHom.toAddMonoidHom p
    have h2 : minimalPeriod (G (ZMod 3 × ZMod (2^n))) q
        = minimalPeriod (Prod.map (G (ZMod 3)) (G (ZMod (2^n)))) (E p) := by
      rw [minimalPeriod_eq_minimalPeriod_iff]
      intro k
      have s : Semiconj (Equiv.prodProdProdComm (ZMod 3) (ZMod (2^n)) (ZMod 3) (ZMod (2^n)))
          (G (ZMod 3 × ZMod (2^n))) (Prod.map (G (ZMod 3)) (G (ZMod (2^n)))) := by
        intro x; rfl
      unfold IsPeriodicPt IsFixedPt
      have := (s.iterate_right k) q
      have hq : (Equiv.prodProdProdComm (ZMod 3) (ZMod (2^n)) (ZMod 3) (ZMod (2^n))) q = E p := rfl
      rw [← hq, ← this]
      exact (Equiv.injective _).eq_iff.symm
    exact h2.trans (minimalPeriod_prodMap _ _ _)
  simp only [hper]
  rw [Equiv.sum_comp E (fun x => (1:ℚ) / (Nat.lcm (minimalPeriod (G (ZMod 3)) x.1)
    (minimalPeriod (G (ZMod (2^n))) x.2) : ℕ)), Fintype.sum_prod_type, sum_comm]
  unfold S
  refine sum_congr rfl fun y _ => ?_
  set L := minimalPeriod (G (ZMod (2^n))) y
  simp only [per3]
  have : ∀ x : ZMod 3 × ZMod 3, (1:ℚ) / (Nat.lcm (if x = 0 then 1 else 8) L : ℕ)
      = if x = 0 then 1 / (L:ℚ) else 1 / (Nat.lcm 8 L : ℕ) := by
    intro x
    split_ifs
    · rw [Nat.lcm_one_left]
    · rfl
  refine (sum_congr rfl fun x _ => this x).trans ?_
  rw [sum_ite, sum_const, sum_const]
  have c1 : (univ.filter fun x : ZMod 3 × ZMod 3 => x = 0).card = 1 := by decide
  have c2 : (univ.filter fun x : ZMod 3 × ZMod 3 => ¬ x = 0).card = 8 := by decide
  rw [c1, c2]
  unfold F
  rw [one_smul, nsmul_eq_mul]
  push_cast
  ring

end

end Sol

theorem solution : type_of% @_root_.OeisA015134.a015134_three_two_pow := by
  intro n hn
  have : NeZero (3 * 2^n) := ⟨by positivity⟩
  have h : (OeisA015134.a (3 * 2^n) : ℚ) = 9 * 2^n - 42 := by
    rw [Sol.a_eq, Sol.crt]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact Sol.S_formula k
  have h8 : 8 ≤ 2^n := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hn
  have h14 : 14 ≤ 3 * 2^n := by omega
  have : (OeisA015134.a (3 * 2^n) : ℚ) = ((3 * (3 * 2^n - 14) : ℕ) : ℚ) := by
    rw [h]
    push_cast [h14]
    ring
  exact_mod_cast this
