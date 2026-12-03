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
import Blackdrome.Statements.OEIS_A015134_3

namespace BdrA015134

open OeisA015134 QuadraticAlgebra

lemma lift (m : ℕ) : ∃ c d : QuadraticAlgebra ℤ 1 1,
    (ω : QuadraticAlgebra ℤ 1 1) ^ (16 * 7 ^ m) = 1 + (7 : QuadraticAlgebra ℤ 1 1) ^ (m+1) * c ∧
    c = ⟨87, 141⟩ + 7 * d := by
  induction m with
  | zero =>
    refine ⟨⟨87, 141⟩, 0, ?_, by simp⟩
    decide +kernel
  | succ m ih =>
    obtain ⟨c, d, h, hc⟩ := ih
    let e : QuadraticAlgebra ℤ 1 1 :=
      3 * 7 ^ m * c ^ 2 + 5 * 7 ^ (2*m+1) * c ^ 3 + 5 * 7 ^ (3*m+2) * c ^ 4
        + 3 * 7 ^ (4*m+3) * c ^ 5 + 7 ^ (5*m+4) * c ^ 6 + 7 ^ (6*m+4) * c ^ 7
    refine ⟨c + 7 * e, d + e, ?_, ?_⟩
    · rw [pow_succ 7 m, ← mul_assoc, pow_mul, h]
      simp only [e]
      ring
    · rw [hc]; ring

def red (N : ℕ) : QuadraticAlgebra ℤ 1 1 →+* QuadraticAlgebra (ZMod N) 1 1 where
  toFun z := ⟨(z.re : ZMod N), (z.im : ZMod N)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

lemma red_omega (N : ℕ) : red N ω = ω := by
  ext <;> simp [red]

lemma omega_pow_T (n : ℕ) :
    (ω : QuadraticAlgebra (ZMod (7^(n+1))) 1 1) ^ (16 * 7 ^ n) = 1 := by
  obtain ⟨c, d, h, -⟩ := lift n
  have := congrArg (red (7^(n+1))) h
  rw [map_pow, red_omega, map_add, map_one, map_mul, map_pow, map_ofNat] at this
  have h7 : (7 : QuadraticAlgebra (ZMod (7^(n+1))) 1 1) ^ (n+1) = 0 := by
    have : ((7^(n+1) : ℕ) : QuadraticAlgebra (ZMod (7^(n+1))) 1 1) = 0 := by
      rw [← map_natCast (algebraMap (ZMod (7^(n+1))) (QuadraticAlgebra (ZMod (7^(n+1))) 1 1)),
        ZMod.natCast_self, map_zero]
    simpa using this
  rw [this, h7, zero_mul, add_zero]

lemma omega_pow_ne (n : ℕ) :
    (ω : QuadraticAlgebra (ZMod (7^(n+2))) 1 1) ^ (16 * 7 ^ n) ≠ 1 := by
  obtain ⟨c, d, h, hc⟩ := lift n
  intro h1
  have := congrArg (red (7^(n+2))) h
  rw [map_pow, red_omega, h1, map_add, map_one] at this
  have h2 : red (7^(n+2)) ((7 : QuadraticAlgebra ℤ 1 1) ^ (n+1) * c) = 0 := by
    simpa using this.symm
  have h3 := congrArg QuadraticAlgebra.re h2
  have e7 : (7 : QuadraticAlgebra ℤ 1 1) ^ (n+1) = ((7^(n+1) : ℤ) : QuadraticAlgebra ℤ 1 1) := by
    push_cast; rfl
  have h4 : (((7^(n+1) : ℤ) * c.re : ℤ) : ZMod (7^(n+2))) = 0 := by
    have : ((7 : QuadraticAlgebra ℤ 1 1) ^ (n+1) * c).re = (7^(n+1) : ℤ) * c.re := by
      rw [e7, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
      push_cast; ring
    rw [← this]
    exact h3
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
  push_cast at h4
  rw [pow_succ (7:ℤ) (n+1)] at h4
  have h5 : (7:ℤ) ∣ c.re := Int.dvd_of_mul_dvd_mul_left (by positivity) h4
  have h6 : c.re = 87 + 7 * d.re := by
    rw [hc]
    have : (7 : QuadraticAlgebra ℤ 1 1) = ((7 : ℤ) : QuadraticAlgebra ℤ 1 1) := by norm_cast
    rw [this, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
      QuadraticAlgebra.im_intCast]
    ring
  omega

lemma order7 : orderOf (ω : QuadraticAlgebra (ZMod 7) 1 1) = 16 := by
  have : orderOf (ω : QuadraticAlgebra (ZMod 7) 1 1) = 2 ^ (3+1) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · decide +kernel
    · decide +kernel
  simpa using this

lemma order_eq (n : ℕ) :
    orderOf (ω : QuadraticAlgebra (ZMod (7^(n+1))) 1 1) = 16 * 7 ^ n := by
  have hd := orderOf_dvd_of_pow_eq_one (omega_pow_T n)
  have h16 : 16 ∣ orderOf (ω : QuadraticAlgebra (ZMod (7^(n+1))) 1 1) := by
    have hdiv : 7 ∣ 7^(n+1) := dvd_pow_self 7 (by omega)
    let f : QuadraticAlgebra (ZMod (7^(n+1))) 1 1 →+* QuadraticAlgebra (ZMod 7) 1 1 :=
      { toFun := fun z => ⟨ZMod.castHom hdiv (ZMod 7) z.re, ZMod.castHom hdiv (ZMod 7) z.im⟩
        map_one' := by ext <;> simp
        map_mul' := fun x y => by ext <;> simp
        map_zero' := by ext <;> simp
        map_add' := fun x y => by ext <;> simp }
    have hf : f ω = ω := by ext <;> simp [f]
    have := orderOf_map_dvd (f : QuadraticAlgebra (ZMod (7^(n+1))) 1 1 →* QuadraticAlgebra (ZMod 7) 1 1) ω
    rw [MonoidHom.coe_coe, hf, order7] at this
    exact this
  obtain ⟨e, he⟩ := h16
  rw [he] at hd ⊢
  have he7 : e ∣ 7 ^ n := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).1 he7
  rcases Nat.lt_or_ge j n with hlt | hge
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    apply omega_pow_ne m
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [he]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 7 (by omega))
  · rw [le_antisymm hj hge]

def key (N : ℕ) (s : ℕ × ℕ) : ℕ := s.1 * N + s.2

def Bd (N : ℕ) (s : ℕ × ℕ) : Prop := s.1 < N ∧ s.2 < N

lemma bd_step {N} {s} (h : Bd N s) : Bd N (step N s) :=
  ⟨h.2, Nat.mod_lt _ (by have := h.1; omega)⟩

lemma bd_iter {N} {s} (h : Bd N s) (k : ℕ) : Bd N ((step N)^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact bd_step ih

def emb (N : ℕ) (s : ℕ × ℕ) : QuadraticAlgebra (ZMod N) 1 1 := ⟨(s.1 : ZMod N), (s.2 : ZMod N)⟩

lemma emb_iter (N : ℕ) (s : ℕ × ℕ) (k : ℕ) : emb N ((step N)^[k] s) = ω ^ k * emb N s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize (step N)^[k] s = t
    ext <;> simp [emb, step, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

lemma emb_inj {N} {s t} (hs : Bd N s) (ht : Bd N t) (h : emb N s = emb N t) : s = t := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [emb] at h1 h2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs.2, Nat.mod_eq_of_lt ht.2] at h2
  exact Prod.ext h1 h2

lemma periodic (n : ℕ) {s} (hs : Bd (7^(n+1)) s) :
    (step (7^(n+1)))^[16 * 7^n] s = s := by
  apply emb_inj (bd_iter hs _) hs
  rw [emb_iter, omega_pow_T, one_mul]

def Min (N : ℕ) (s : ℕ × ℕ) : Prop := ∀ k < N * N, key N s ≤ key N ((step N)^[k] s)

instance (N : ℕ) : DecidablePred (Min N) := fun s => by unfold Min; infer_instance

lemma T_le (n : ℕ) : 16 * 7^n ≤ 7^(n+1) * 7^(n+1) := by
  have h1 : 1 ≤ 7^n := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ]
  nlinarith

lemma min_iff (n : ℕ) {s} (hs : Bd (7^n) s) :
    Min (7^n) s ↔ ∀ k, key (7^n) s ≤ key (7^n) ((step (7^n))^[k] s) := by
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  cases n with
  | zero =>
    have : key (7^0) s = 0 := by
      have h1 := hs.1
      have h2 := hs.2
      simp only [pow_zero] at h1 h2
      simp only [key]; omega
    omega
  | succ n =>
    have hp : Function.IsPeriodicPt (step (7^(n+1))) (16 * 7^n) s := periodic n hs
    rw [← hp.iterate_mod_apply k]
    exact h _ (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (T_le n))

lemma key_le {N} {s t : ℕ × ℕ} (hs : s.2 < N) (ht : t.2 < N) :
    key N s ≤ key N t ↔ s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 ≤ t.2) := by
  unfold key
  rcases lt_trichotomy s.1 t.1 with h | h | h
  · have : (s.1 + 1) * N ≤ t.1 * N := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    omega
  · rw [h]; omega
  · have : (t.1 + 1) * N ≤ s.1 * N := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    omega

lemma key_inj {N} {s t : ℕ × ℕ} (hs : s.2 < N) (ht : t.2 < N) (h : key N s = key N t) : s = t := by
  have h1 := (key_le hs ht).1 h.le
  have h2 := (key_le ht hs).1 h.ge
  exact Prod.ext (by omega) (by omega)

def sc (s : ℕ × ℕ) : ℕ × ℕ := (7 * s.1, 7 * s.2)

lemma iter_sc (M : ℕ) (s : ℕ × ℕ) (k : ℕ) :
    (step (7 * M))^[k] (sc s) = sc ((step M)^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [step, sc, ← mul_add, Nat.mul_mod_mul_left]

lemma min_sc (n : ℕ) {s} (hs : Bd (7^n) s) : Min (7^(n+1)) (sc s) ↔ Min (7^n) s := by
  have e : 7^(n+1) = 7 * 7^n := by ring
  have hs' : Bd (7^(n+1)) (sc s) := by
    unfold Bd sc at *; rw [e]; dsimp only; omega
  rw [min_iff _ hs', min_iff _ hs]
  apply forall_congr'
  intro k
  have b := bd_iter hs k
  have b' := bd_iter hs' k
  rw [key_le hs'.2 b'.2, key_le hs.2 b.2]
  rw [e, iter_sc]
  simp only [sc]
  omega

def Prim (s : ℕ × ℕ) : Prop := ¬ (7 ∣ s.1 ∧ 7 ∣ s.2)

instance : DecidablePred Prim := fun s => by unfold Prim; infer_instance

lemma prim_step (n : ℕ) {s} (h : Prim s) : Prim (step (7^(n+1)) s) := by
  intro ⟨h1, h2⟩
  apply h
  simp only [step] at h1 h2
  have hd : 7 ∣ 7^(n+1) := dvd_pow_self 7 (by omega)
  rw [Nat.dvd_mod_iff hd] at h2
  exact ⟨(Nat.dvd_add_left h1).1 h2, h1⟩

lemma prim_iter (n : ℕ) {s} (h : Prim s) (k : ℕ) : Prim ((step (7^(n+1)))^[k] s) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact prim_step n ih

lemma norm7 : ∀ x y : ZMod 7, x*x + x*y - y*y = 0 → x = 0 ∧ y = 0 := by decide

lemma unit_emb (n : ℕ) {s} (h : Prim s) : IsUnit (emb (7^(n+1)) s) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  have hn : QuadraticAlgebra.norm (emb (7^(n+1)) s) =
      (((s.1:ℤ)*s.1 + s.1*s.2 - s.2*s.2 : ℤ) : ZMod (7^(n+1))) := by
    simp [QuadraticAlgebra.norm_def, emb]
  rw [hn, ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  apply IsCoprime.pow_left
  have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.1 (by norm_num)
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have : (((s.1:ℤ)*s.1 + s.1*s.2 - s.2*s.2 : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 hd
  push_cast at this
  have := norm7 _ _ this
  rw [ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at this
  exact h this

def box (N : ℕ) : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N

lemma mem_box {N s} : s ∈ box N ↔ Bd N s := by simp [box, Bd]

lemma prim_count (n : ℕ) :
    ((box (7^(n+1))).filter Prim).card + 49^n = 49^(n+1) := by
  have h := Finset.card_filter_add_card_filter_not (s := box (7^(n+1))) Prim
  have h2 : (box (7^(n+1))).filter (fun s => ¬ Prim s) = (box (7^n)).image sc := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, mem_box, Prim, not_not]
    constructor
    · rintro ⟨hb, ⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨(x, y), ?_, ?_⟩
      · unfold Bd at *; rw [pow_succ] at hb; dsimp only; omega
      · simp [sc, ← hx, ← hy]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, by simp [sc], by simp [sc]⟩
      unfold Bd sc at *; rw [pow_succ]; dsimp only; omega
  have h3 : ((box (7^n)).image sc).card = 49^n := by
    rw [Finset.card_image_of_injective]
    · simp [box, ← mul_pow]
    · intro a b hab
      simp only [sc, Prod.mk.injEq] at hab
      exact Prod.ext (by omega) (by omega)
  have h4 : (box (7^(n+1))).card = 49^(n+1) := by simp [box, ← mul_pow]
  rw [h2, h3, h4] at h
  exact h

lemma min_prim_count (n : ℕ) :
    (((box (7^(n+1))).filter (Min (7^(n+1)))).filter Prim).card = 3 * 7^n := by
  set N := 7^(n+1) with hN
  set T := 16 * 7^n with hT
  set M := ((box N).filter (Min N)).filter Prim with hM
  have hTpos : 0 < T := by positivity
  have per : ∀ s, Bd N s → Function.IsPeriodicPt (step N) T s := fun s hs => periodic n hs
  have hmem : ∀ m, m ∈ M ↔ Bd N m ∧ Min N m ∧ Prim m := by
    intro m; simp [hM, mem_box, and_assoc]
  have hbij : (M ×ˢ Finset.range T).card = ((box N).filter Prim).card := by
    apply Finset.card_bij (fun p _ => (step N)^[p.2] p.1)
    · intro p hp
      rw [Finset.mem_product, hmem] at hp
      rw [Finset.mem_filter, mem_box]
      exact ⟨bd_iter hp.1.1 _, prim_iter n hp.1.2.2 _⟩
    · rintro ⟨m, k⟩ hp ⟨m', k'⟩ hp' heq
      rw [Finset.mem_product, hmem, Finset.mem_range] at hp hp'
      obtain ⟨⟨bm, mm, pm⟩, hk⟩ := hp
      obtain ⟨⟨bm', mm', pm'⟩, hk'⟩ := hp'
      dsimp only at heq hk hk' bm bm' mm mm' pm pm'
      have reach : ∀ (u v : ℕ × ℕ) (i j : ℕ), Bd N u → j < T →
          (step N)^[i] u = (step N)^[j] v → Bd N v → ∃ l, (step N)^[l] u = v := by
        intro u v i j _ hj h hv
        refine ⟨(T - j) + i, ?_⟩
        rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hj.le]
        exact per v hv
      obtain ⟨l, hl⟩ := reach m m' k k' bm hk' heq bm'
      obtain ⟨l', hl'⟩ := reach m' m k' k bm' hk heq.symm bm
      have h1 := (min_iff (n+1) bm).1 mm l
      have h2 := (min_iff (n+1) bm').1 mm' l'
      rw [← hN, hl] at h1
      rw [← hN, hl'] at h2
      have : m = m' := key_inj bm.2 bm'.2 (le_antisymm h1 h2)
      subst this
      have h3 := congrArg (emb N) heq
      rw [emb_iter, emb_iter] at h3
      have h4 := (unit_emb n pm).mul_right_cancel h3
      have h5 : k = k' := by
        apply pow_injOn_Iio_orderOf (x := (ω : QuadraticAlgebra (ZMod N) 1 1))
        · rw [Set.mem_Iio, order_eq]; exact hk
        · rw [Set.mem_Iio, order_eq]; exact hk'
        · exact h4
      rw [h5]
    · intro s hs
      rw [Finset.mem_filter, mem_box] at hs
      obtain ⟨bs, ps⟩ := hs
      obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range T)
        (fun j => key N ((step N)^[j] s)) ⟨0, Finset.mem_range.2 hTpos⟩
      rw [Finset.mem_range] at hj
      set m := (step N)^[j] s with hm
      have bm : Bd N m := bd_iter bs _
      have mm : Min N m := by
        intro k _
        have := hmin ((k + j) % T) (Finset.mem_range.2 (Nat.mod_lt _ hTpos))
        rw [(per s bs).iterate_mod_apply, Function.iterate_add_apply] at this
        exact this
      refine ⟨(m, (T - j) % T), ?_, ?_⟩
      · rw [Finset.mem_product, hmem, Finset.mem_range]
        exact ⟨⟨bm, mm, prim_iter n ps _⟩, Nat.mod_lt _ hTpos⟩
      · dsimp only
        rw [(per m bm).iterate_mod_apply, hm, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hj.le]
        exact per s bs
  rw [Finset.card_product, Finset.card_range] at hbij
  have hc := prim_count n
  rw [← hN, ← hbij] at hc
  have h49 : 49^n = 7^n * 7^n := by rw [← mul_pow]; norm_num
  rw [pow_succ, h49, hT] at hc
  have hpos : 0 < 7^n := by positivity
  have : M.card * 16 * 7^n = (48 * 7^n) * 7^n := by
    have e1 : M.card * 16 * 7^n = M.card * (16 * 7^n) := by ring
    have e2 : (48 * 7^n) * 7^n = 48 * (7^n * 7^n) := by ring
    omega
  have := Nat.eq_of_mul_eq_mul_right hpos this
  omega

lemma len_flatMap (N : ℕ) (p : ℕ → ℕ → Prop) [∀ x, DecidablePred (p x)] (m : ℕ) :
    ((List.range m).flatMap fun x => (List.range N).filter fun y => p x y).length
      = ((Finset.range m ×ˢ Finset.range N).filter fun s => p s.1 s.2).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.range_add_one,
      Finset.insert_eq, Finset.union_product, Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [add_comm]
      congr 1
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [Finset.singleton_product, Finset.filter_map, Finset.card_map]
      rfl
    · apply Finset.disjoint_filter_filter
      rw [Finset.disjoint_product]
      left; simp

lemma a_eq (N : ℕ) : a N = ((box N).filter (Min N)).card :=
  len_flatMap N (fun x y => ∀ k < N * N, x * N + y ≤
    ((step N)^[k] (x, y)).1 * N + ((step N)^[k] (x, y)).2) N

lemma rec_a (n : ℕ) : a (7^(n+1)) = a (7^n) + 3 * 7^n := by
  rw [a_eq, a_eq, ← min_prim_count n]
  have h := Finset.card_filter_add_card_filter_not
    (s := (box (7^(n+1))).filter (Min (7^(n+1)))) Prim
  have h2 : ((box (7^(n+1))).filter (Min (7^(n+1)))).filter (fun s => ¬ Prim s)
      = ((box (7^n)).filter (Min (7^n))).image sc := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, mem_box, Prim, not_not]
    constructor
    · rintro ⟨⟨hb, hm⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
      have e : s = sc (x, y) := by simp [sc, ← hx, ← hy]
      have hb' : Bd (7^n) (x, y) := by
        unfold Bd at *; rw [pow_succ] at hb; dsimp only; omega
      refine ⟨(x, y), ⟨hb', ?_⟩, e.symm⟩
      rw [e] at hm
      exact (min_sc n hb').1 hm
    · rintro ⟨t, ⟨ht, hm⟩, rfl⟩
      refine ⟨⟨?_, (min_sc n ht).2 hm⟩, by simp [sc], by simp [sc]⟩
      unfold Bd sc at *; rw [pow_succ]; dsimp only; omega
  rw [h2, Finset.card_image_of_injective] at h
  · omega
  · intro a b hab
    simp only [sc, Prod.mk.injEq] at hab
    exact Prod.ext (by omega) (by omega)

lemma main (n : ℕ) : 2 * a (7^n) = 7^n + 1 := by
  induction n with
  | zero => rw [pow_zero, a_1]
  | succ n ih => rw [rec_a, pow_succ]; omega

end BdrA015134

theorem solution : type_of% @_root_.OeisA015134.a015134_seven_pow := by
  intro n
  have := BdrA015134.main n
  omega
