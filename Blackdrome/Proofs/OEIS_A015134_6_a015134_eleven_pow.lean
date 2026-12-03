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
import Blackdrome.Statements.OEIS_A015134_6

namespace Bdr11

open Function Finset

lemma count_min {T : Type*} [Fintype T] [DecidableEq T] (f : T → T) (hf : Injective f)
    (key : T → ℕ) (hk : Injective key)
    [DecidablePred fun s => ∀ k, key s ≤ key (f^[k] s)] :
    ((univ.filter fun s => ∀ k, key s ≤ key (f^[k] s)).card : ℚ)
      = ∑ s : T, (1 : ℚ) / (minimalPeriod f s) := by
  have hper : ∀ s, s ∈ periodicPts f := fun s => hf.mem_periodicPts s
  have hpos : ∀ s, 0 < minimalPeriod f s := fun s => minimalPeriod_pos_of_mem_periodicPts (hper s)
  have back : ∀ s k, ∃ j, f^[j] (f^[k] s) = s := by
    intro s k
    refine ⟨minimalPeriod f s * (k + 1) - k, ?_⟩
    have h1 : k ≤ minimalPeriod f s * (k + 1) :=
      le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ (hpos s))
    rw [← iterate_add_apply, Nat.sub_add_cancel h1]
    exact (isPeriodicPt_minimalPeriod f s).mul_const (k + 1)
  have hmin : ∀ s, ∃ k, ∀ j, key (f^[k] s) ≤ key (f^[j] s) := by
    intro s
    obtain ⟨k, -, hk'⟩ := Finset.exists_min_image (range (minimalPeriod f s))
      (fun k => key (f^[k] s)) ⟨0, mem_range.2 (hpos s)⟩
    refine ⟨k, fun j => ?_⟩
    have := hk' (j % minimalPeriod f s) (mem_range.2 (Nat.mod_lt _ (hpos s)))
    rwa [iterate_mod_minimalPeriod_eq] at this
  choose m hm using hmin
  set R := univ.filter fun s => ∀ k, key s ≤ key (f^[k] s) with hR
  have hmaps : ∀ s ∈ (univ : Finset T), f^[m s] s ∈ R := by
    intro s _
    rw [hR, mem_filter]
    refine ⟨mem_univ _, fun k => ?_⟩
    rw [← iterate_add_apply]
    exact hm s _
  rw [← sum_fiberwise_of_maps_to hmaps]
  have : ∀ r ∈ R, (∑ s ∈ univ.filter (fun s => f^[m s] s = r), (1 : ℚ) / (minimalPeriod f s)) = 1 := by
    intro r hr
    rw [hR, mem_filter] at hr
    have hfib : univ.filter (fun s => f^[m s] s = r)
        = (range (minimalPeriod f r)).image (fun k => f^[k] r) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := back s (m s)
        rw [h] at hj
        refine ⟨j % minimalPeriod f r, Nat.mod_lt _ (hpos r), ?_⟩
        rw [iterate_mod_minimalPeriod_eq, hj]
      · rintro ⟨k, -, rfl⟩
        obtain ⟨j, hj⟩ := back r k
        apply hk
        apply le_antisymm
        · have := hm (f^[k] r) j
          rwa [hj] at this
        · rw [← iterate_add_apply]
          exact hr.2 _
    have hp : ∀ s ∈ (range (minimalPeriod f r)).image (fun k => f^[k] r),
        (1 : ℚ) / (minimalPeriod f s) = 1 / (minimalPeriod f r) := by
      intro s hs
      obtain ⟨k, -, rfl⟩ := mem_image.1 hs
      rw [minimalPeriod_apply_iterate (hper r)]
    have hcard : ((range (minimalPeriod f r)).image (fun k => f^[k] r)).card
        = minimalPeriod f r := by
      rw [card_image_of_injOn, card_range]
      rw [coe_range]
      exact iterate_injOn_Iio_minimalPeriod
    rw [hfib, sum_congr rfl hp, sum_const, hcard, nsmul_eq_mul]
    have : (minimalPeriod f r : ℚ) ≠ 0 := by
      exact_mod_cast (hpos r).ne'
    field_simp
  rw [sum_congr rfl this]
  simp

def F (N : ℕ) (s : ZMod N × ZMod N) : ZMod N × ZMod N := (s.2, s.1 + s.2)

lemma F_inj (N : ℕ) : Injective (F N) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [F, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  simp only [add_left_inj] at h2
  rw [h2]

lemma a_eq (N : ℕ) [NeZero N] :
    (OeisA015134.a N : ℚ) = ∑ s : ZMod N × ZMod N, (1 : ℚ) / (minimalPeriod (F N) s) := by
  classical
  let key : ZMod N × ZMod N → ℕ := fun s => s.1.val * N + s.2.val
  have hk : Injective key := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [key] at h
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have h2 : y.val = y'.val := by
      have := congrArg (· % N) h
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h1 : x.val = x'.val := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_right hN (Nat.add_right_cancel h)
    rw [ZMod.val_injective N h1, ZMod.val_injective N h2]
  rw [← count_min (F N) (F_inj N) key hk]
  congr 1
  have hsc : ∀ k (s : ZMod N × ZMod N),
      (OeisA015134.step N)^[k] (s.1.val, s.2.val)
        = (((F N)^[k] s).1.val, ((F N)^[k] s).2.val) := by
    intro k
    induction k with
    | zero => intro s; rfl
    | succ k ih =>
      intro s
      rw [iterate_succ_apply, iterate_succ_apply]
      have : OeisA015134.step N (s.1.val, s.2.val) = ((F N s).1.val, (F N s).2.val) := by
        simp [OeisA015134.step, F, ZMod.val_add]
      rw [this, ih]
  have hlen : OeisA015134.a N = ((range N ×ˢ range N).filter fun p : ℕ × ℕ =>
      ∀ k < N * N, p.1 * N + p.2 ≤ ((OeisA015134.step N)^[k] (p.1, p.2)).1 * N
        + ((OeisA015134.step N)^[k] (p.1, p.2)).2).card := by
    unfold OeisA015134.a
    rw [card_filter, sum_product, List.length_flatMap]
    have hs : ∀ g : ℕ → ℕ, ((List.range N).map g).sum = ∑ x ∈ range N, g x := by
      intro g
      rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    rw [hs]
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter]
    rfl
  rw [hlen]
  symm
  refine card_bij (fun s _ => (s.1.val, s.2.val)) ?_ ?_ ?_
  · intro s hs
    rw [mem_filter] at hs ⊢
    refine ⟨mem_product.2 ⟨mem_range.2 (ZMod.val_lt _), mem_range.2 (ZMod.val_lt _)⟩, ?_⟩
    intro k _
    simp only [hsc]
    exact hs.2 k
  · intro s _ t _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (ZMod.val_injective N h.1) (ZMod.val_injective N h.2)
  · rintro ⟨x, y⟩ h
    rw [mem_filter, mem_product, mem_range, mem_range] at h
    obtain ⟨⟨hx, hy⟩, h⟩ := h
    have ex : ((x : ZMod N)).val = x := ZMod.val_cast_of_lt hx
    have ey : ((y : ZMod N)).val = y := ZMod.val_cast_of_lt hy
    refine ⟨((x : ZMod N), (y : ZMod N)), ?_, by simp [ex, ey]⟩
    rw [mem_filter]
    refine ⟨mem_univ _, fun k => ?_⟩
    set s : ZMod N × ZMod N := ((x : ZMod N), (y : ZMod N)) with hs
    have hpos : 0 < minimalPeriod (F N) s :=
      minimalPeriod_pos_of_mem_periodicPts ((F_inj N).mem_periodicPts s)
    have hle : minimalPeriod (F N) s ≤ N * N := by
      have : ((range (minimalPeriod (F N) s)).image (fun k => (F N)^[k] s)).card
          = minimalPeriod (F N) s := by
        rw [card_image_of_injOn, card_range]
        rw [coe_range]
        exact iterate_injOn_Iio_minimalPeriod
      rw [← this]
      refine le_trans (card_le_univ _) ?_
      simp [ZMod.card]
    have hlt : k % minimalPeriod (F N) s < N * N := lt_of_lt_of_le (Nat.mod_lt _ hpos) hle
    have := h _ hlt
    have e : (x, y) = (s.1.val, s.2.val) := by simp [hs, ex, ey]
    rw [e, hsc] at this
    rw [iterate_mod_minimalPeriod_eq] at this
    simpa [key, hs, ex, ey] using this

lemma hensel (m : ℕ) : ∃ s : ℤ, (11 : ℤ) ^ (m + 2) ∣ (37 + 121 * s) ^ 2 - (37 + 121 * s) - 1 := by
  induction m with
  | zero => exact ⟨0, by norm_num⟩
  | succ m ih =>
    obtain ⟨s, q, hq⟩ := ih
    refine ⟨s + 11 ^ m * (3 * q), ?_⟩
    refine ⟨q * (20 + 66 * s) + 11 ^ (m + 1) * (3 * q) ^ 2, ?_⟩
    have e : (37 + 121 * (s + 11 ^ m * (3 * q)) : ℤ) = (37 + 121 * s) + 11 ^ (m + 2) * (3 * q) := by
      ring
    rw [e]
    have e2 : ∀ x d : ℤ, (x + d) ^ 2 - (x + d) - 1 = (x ^ 2 - x - 1) + d * (2 * x - 1) + d ^ 2 := by
      intros; ring
    rw [e2, hq]
    ring

lemma order_lift (c : ℤ) (r e : ℕ) (hr : 0 < r) (d : ℤ) (hd : ¬ (11 : ℤ) ∣ d)
    (h1 : (c : ZMod 121) ^ r = 1 + 11 * (d : ZMod 121))
    (h2 : orderOf (c : ZMod 11) = r) (k : ℕ) (he : e = r * 11 ^ k) :
    orderOf (c : ZMod (11 ^ (k + 1))) = e := by
  have h3 : ((121 : ℕ) : ℤ) ∣ c ^ r - (1 + 11 * d) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1]; ring
  obtain ⟨t, ht⟩ := h3
  set d' : ℤ := d + 11 * t with hd'
  have hd'' : ¬ ((11 : ℕ) : ℤ) ∣ d' := by
    intro h
    apply hd
    have : (11 : ℤ) ∣ d' - 11 * t := dvd_sub (by exact_mod_cast h) (dvd_mul_right _ _)
    simpa [hd'] using this
  have hc : c ^ r = 1 + 11 * d' := by
    rw [hd']; push_cast at ht; linarith
  have h4 := ZMod.orderOf_one_add_mul_prime (p := 11) (by norm_num) (by norm_num) d' hd'' k
  have h5 : (c : ZMod (11 ^ (k + 1))) ^ r = 1 + ((11 : ℕ) : ZMod (11 ^ (k + 1))) * (d' : ZMod (11 ^ (k + 1))) := by
    have := congrArg (fun z : ℤ => (z : ZMod (11 ^ (k + 1)))) hc
    push_cast at this ⊢
    exact this
  rw [← h5] at h4
  have h6 : r ∣ orderOf (c : ZMod (11 ^ (k + 1))) := by
    have hdv : 11 ∣ 11 ^ (k + 1) := dvd_pow_self 11 (Nat.succ_ne_zero k)
    have := orderOf_map_dvd (ZMod.castHom hdv (ZMod 11)).toMonoidHom (c : ZMod (11 ^ (k + 1)))
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_intCast] at this
    rwa [h2] at this
  rw [orderOf_pow_of_dvd hr.ne' h6] at h4
  rw [he, ← h4, Nat.mul_div_cancel' h6]

lemma period_mul {N : ℕ} [NeZero N] (c : ℤ) (u : ZMod N) :
    minimalPeriod (fun x : ZMod N => (c : ZMod N) * x) u = orderOf (c : ZMod (addOrderOf u)) := by
  have key : ∀ t, IsPeriodicPt (fun x : ZMod N => (c : ZMod N) * x) t u
      ↔ orderOf (c : ZMod (addOrderOf u)) ∣ t := by
    intro t
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold IsPeriodicPt IsFixedPt
    rw [mul_left_iterate]
    have a1 : (c : ZMod N) ^ t * u = u ↔ (c ^ t - 1 : ℤ) • u = 0 := by
      rw [zsmul_eq_mul]
      push_cast
      rw [sub_mul, one_mul, sub_eq_zero]
    have a2 : (c : ZMod (addOrderOf u)) ^ t = 1 ↔ ((addOrderOf u : ℕ) : ℤ) ∣ c ^ t - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero]
    rw [a1, a2, addOrderOf_dvd_iff_zsmul_eq_zero]
  apply Nat.dvd_antisymm
  · exact IsPeriodicPt.minimalPeriod_dvd ((key _).2 dvd_rfl)
  · exact (key _).1 (isPeriodicPt_minimalPeriod _ _)

lemma sum_addOrder (N : ℕ) [NeZero N] (g : ℕ → ℚ) :
    ∑ u : ZMod N, g (addOrderOf u) = ∑ d ∈ N.divisors, (Nat.totient d : ℚ) * g d := by
  have hm : ∀ u ∈ (univ : Finset (ZMod N)), addOrderOf u ∈ N.divisors := by
    intro u _
    rw [Nat.mem_divisors]
    refine ⟨?_, NeZero.ne N⟩
    have := addOrderOf_dvd_card (x := u)
    rwa [ZMod.card] at this
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl (g := fun _ => g d) (fun u hu => by rw [(mem_filter.1 hu).2]), sum_const,
    nsmul_eq_mul]
  congr 2
  have hd' : d ∣ Fintype.card (ZMod N) := by
    rw [ZMod.card]; exact (Nat.mem_divisors.1 hd).1
  exact IsAddCyclic.card_addOrderOf_eq_totient hd'

def t (k l : ℕ) : ℚ :=
  match k, l with
  | 0, 0 => 1
  | _ + 1, 0 => 2
  | 0, _ + 1 => 1
  | k + 1, l + 1 => 10 * 11 ^ (min k l)

lemma geo (n : ℕ) : ∑ k ∈ range n, (10 : ℚ) * 11 ^ k = 11 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma total (n : ℕ) :
    ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), t k l = (6 * 11 ^ n - 1) / 5 + n := by
  induction n with
  | zero => norm_num [t]
  | succ n ih =>
    have e1 : ∑ k ∈ range (n + 1), t k (n + 1) = 11 ^ n := by
      rw [sum_range_succ']
      have : ∀ k ∈ range n, t (k + 1) (n + 1) = 10 * 11 ^ k := by
        intro k hk
        have : min k n = k := min_eq_left (mem_range.1 hk).le
        simp [t, this]
      rw [sum_congr rfl this, geo]
      simp [t]
    have e2 : ∑ l ∈ range (n + 1), t (n + 1) l = 11 ^ n + 1 := by
      rw [sum_range_succ']
      have : ∀ l ∈ range n, t (n + 1) (l + 1) = 10 * 11 ^ l := by
        intro l hl
        have : min n l = l := min_eq_right (mem_range.1 hl).le
        simp [t, this]
      rw [sum_congr rfl this, geo]
      simp [t]; ring
    have e3 : t (n + 1) (n + 1) = 10 * 11 ^ n := by simp [t]
    rw [sum_range_succ]
    simp only [sum_range_succ (fun l => t _ l) (n + 1)]
    rw [sum_add_distrib, ih, e1, e2, e3]
    push_cast
    ring

lemma main (n : ℕ) : (OeisA015134.a (11 ^ n) : ℚ) = (6 * 11 ^ n - 1) / 5 + n := by
  obtain ⟨s, hs⟩ := hensel n
  set c : ℤ := 37 + 121 * s with hc
  set N := 11 ^ n with hN
  haveI : NeZero N := ⟨by positivity⟩
  have hroot : (c : ZMod N) ^ 2 - (c : ZMod N) - 1 = 0 := by
    have h : ((N : ℕ) : ℤ) ∣ c ^ 2 - c - 1 := by
      refine dvd_trans ?_ hs
      rw [hN]; push_cast
      exact pow_dvd_pow _ (by omega)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    exact_mod_cast h
  set α : ZMod N := (c : ZMod N) with hα
  set β : ZMod N := ((1 - c : ℤ) : ZMod N) with hβ
  have hβ' : β = 1 - α := by rw [hβ, hα]; push_cast; ring
  have h5 : IsUnit (5 : ZMod N) := by
    have : IsUnit ((5 : ℕ) : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime, hN]
      exact Nat.Coprime.pow_right _ (by norm_num)
    exact_mod_cast this
  have hsq : (α - β) * (α - β) = 5 := by
    rw [hβ']; linear_combination 4 * hroot
  have hu : IsUnit (α - β) := isUnit_of_mul_isUnit_left (hsq ▸ h5)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  let E : ZMod N × ZMod N ≃ ZMod N × ZMod N :=
    { toFun := fun p => (p.2 - β * p.1, p.2 - α * p.1)
      invFun := fun q => ((q.1 - q.2) * w, q.1 + β * ((q.1 - q.2) * w))
      left_inv := by
        rintro ⟨x, y⟩
        have e : ((y - β * x) - (y - α * x)) * w = x := by linear_combination x * hw
        simp only [e, Prod.mk.injEq, true_and]
        ring
      right_inv := by
        rintro ⟨u, v⟩
        simp only [Prod.mk.injEq]
        constructor
        · ring
        · linear_combination (v - u) * hw }
  let G : ZMod N × ZMod N → ZMod N × ZMod N :=
    Prod.map (fun x => α * x) (fun x => β * x)
  have hsemi : Semiconj E (F N) G := by
    rintro ⟨x, y⟩
    show ((x + y) - β * y, (x + y) - α * y) = (α * (y - β * x), β * (y - α * x))
    rw [hβ']
    simp only [Prod.mk.injEq]
    constructor
    · linear_combination (-x) * hroot
    · linear_combination (-x) * hroot
  have hper : ∀ p, minimalPeriod (F N) p = minimalPeriod G (E p) := by
    intro p
    rw [minimalPeriod_eq_minimalPeriod_iff]
    intro k
    have h := (hsemi.iterate_right k) p
    unfold IsPeriodicPt IsFixedPt
    rw [← h]
    exact E.injective.eq_iff.symm
  rw [a_eq]
  simp only [hper]
  rw [Equiv.sum_comp E (fun q => (1 : ℚ) / (minimalPeriod G q))]
  have hG : ∀ q : ZMod N × ZMod N, minimalPeriod G q
      = Nat.lcm (orderOf (c : ZMod (addOrderOf q.1))) (orderOf ((1 - c : ℤ) : ZMod (addOrderOf q.2))) := by
    intro q
    simp only [G]
    rw [minimalPeriod_prodMap]
    rw [hα, hβ, period_mul, period_mul]
  simp only [hG]
  rw [Fintype.sum_prod_type]
  let oa : ℕ → ℕ := fun d => orderOf (c : ZMod d)
  let ob : ℕ → ℕ := fun d => orderOf ((1 - c : ℤ) : ZMod d)
  have step1 : ∀ u : ZMod N, ∑ v : ZMod N, (1 : ℚ) / (Nat.lcm (oa (addOrderOf u)) (ob (addOrderOf v)) : ℕ)
      = ∑ e ∈ N.divisors, (Nat.totient e : ℚ) * (1 / (Nat.lcm (oa (addOrderOf u)) (ob e) : ℕ)) :=
    fun u => sum_addOrder N (fun e => (1 : ℚ) / (Nat.lcm (oa (addOrderOf u)) (ob e) : ℕ))
  show ∑ u : ZMod N, ∑ v : ZMod N, (1 : ℚ) / (Nat.lcm (oa (addOrderOf u)) (ob (addOrderOf v)) : ℕ) = _
  simp only [step1]
  rw [sum_addOrder N (fun d => ∑ e ∈ N.divisors, (Nat.totient e : ℚ) * (1 / (Nat.lcm (oa d) (ob e) : ℕ)))]
  rw [hN, Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11), ← total n]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hc121 : (c : ZMod 121) = 37 := by
    rw [hc]; push_cast
    have : (121 : ZMod 121) = 0 := by decide
    rw [this]; ring
  have hc11 : (c : ZMod 11) = 4 := by
    rw [hc]; push_cast
    have : (121 : ZMod 11) = 0 := by decide
    rw [this, zero_mul, add_zero]; decide
  have oa0 : oa 1 = 1 := orderOf_eq_one_iff.2 (Subsingleton.elim (α := ZMod 1) _ _)
  have ob0 : ob 1 = 1 := orderOf_eq_one_iff.2 (Subsingleton.elim (α := ZMod 1) _ _)
  have oaS : ∀ k, oa (11 ^ (k + 1)) = 5 * 11 ^ k := by
    intro k
    refine order_lift c 5 _ (by norm_num) 6 (by norm_num) ?_ ?_ k rfl
    · rw [hc121]; decide
    · rw [hc11, orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, by decide⟩
  have obS : ∀ k, ob (11 ^ (k + 1)) = 10 * 11 ^ k := by
    intro k
    refine order_lift (1 - c) 10 _ (by norm_num) 10 (by norm_num) ?_ ?_ k rfl
    · push_cast; rw [hc121]; decide
    · have : ((1 - c : ℤ) : ZMod 11) = 8 := by
        push_cast; rw [hc11]; decide
      rw [this, orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, by decide⟩
  have tot : ∀ k, (Nat.totient (11 ^ (k + 1)) : ℚ) = 10 * 11 ^ k := by
    intro k
    rw [Nat.totient_prime_pow_succ (by norm_num)]
    push_cast; ring
  rcases k with _ | k <;> rcases l with _ | l
  · simp [oa0, ob0, t]
  · rw [pow_zero, oa0, obS, tot, Nat.lcm_one_left]
    simp only [Nat.totient_one, t]
    push_cast
    field_simp
  · rw [pow_zero, ob0, oaS, tot, Nat.lcm_one_right]
    simp only [Nat.totient_one, t]
    push_cast
    field_simp
    ring
  · have hl : Nat.lcm (5 * 11 ^ k) (10 * 11 ^ l) = 10 * 11 ^ (max k l) := by
      rcases le_total k l with h | h
      · rw [max_eq_right h]
        apply Nat.lcm_eq_right
        exact mul_dvd_mul (by norm_num) (pow_dvd_pow _ h)
      · rw [max_eq_left h]
        apply Nat.dvd_antisymm
        · exact Nat.lcm_dvd (mul_dvd_mul (by norm_num) dvd_rfl)
            (mul_dvd_mul dvd_rfl (pow_dvd_pow _ h))
        · have h2 : Nat.Coprime 2 (11 ^ k) := Nat.Coprime.pow_right _ (by norm_num)
          have a1 : 2 ∣ Nat.lcm (5 * 11 ^ k) (10 * 11 ^ l) :=
            dvd_trans (dvd_mul_of_dvd_left (by norm_num) _) (Nat.dvd_lcm_right _ _)
          have a2 : 5 * 11 ^ k ∣ Nat.lcm (5 * 11 ^ k) (10 * 11 ^ l) := Nat.dvd_lcm_left _ _
          have a3 : Nat.Coprime 2 (5 * 11 ^ k) := Nat.Coprime.mul_right (by norm_num) h2
          have := a3.mul_dvd_of_dvd_of_dvd a1 a2
          rwa [← mul_assoc] at this
    rw [oaS, obS, tot, tot, hl]
    have hmm : (11 : ℚ) ^ k * 11 ^ l = 11 ^ (min k l) * 11 ^ (max k l) := by
      rw [← pow_add, ← pow_add, min_add_max]
    simp only [t]
    push_cast
    field_simp
    linear_combination hmm

end Bdr11

theorem solution : type_of% @_root_.OeisA015134.a015134_eleven_pow := by
  intro n
  have h := Bdr11.main n
  have h5 : 5 ∣ 6 * 11 ^ n - 1 := by
    have : 11 ^ n % 5 = 1 := by rw [Nat.pow_mod]; simp
    omega
  have h1 : 1 ≤ 6 * 11 ^ n := by
    have : 0 < 11 ^ n := by positivity
    omega
  have : (OeisA015134.a (11 ^ n) : ℚ) = (((6 * 11 ^ n - 1) / 5 + n : ℕ) : ℚ) := by
    rw [h, Nat.cast_add, Nat.cast_div h5 (by norm_num), Nat.cast_sub h1]
    push_cast
    ring
  exact_mod_cast this
