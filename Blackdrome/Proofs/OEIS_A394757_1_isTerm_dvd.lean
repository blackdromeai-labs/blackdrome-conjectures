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
import Blackdrome.Statements.OEIS_A394757_1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OeisA394757

lemma s_eq (n : ℕ) : sigma1 n = σ 1 n := by rw [sigma_one_apply]; rfl

lemma s_mul {m n : ℕ} (h : m.Coprime n) : sigma1 (m * n) = sigma1 m * sigma1 n := by
  simp only [s_eq]; exact isMultiplicative_sigma.map_mul_of_coprime h

lemma three_dvd_geom (c : ℕ) : 3 ∣ ∑ j ∈ Finset.range (2 * c), 2 ^ j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have : 2 ^ (2 * c) + 2 ^ (2 * c + 1) = 3 * 2 ^ (2 * c) := by ring
    rw [add_assoc, this]
    exact dvd_add ih (dvd_mul_right _ _)

lemma three_dvd_s_two_pow (c : ℕ) : 3 ∣ sigma1 (2 ^ (2 * c + 1)) := by
  rw [s_eq, sigma_one_apply_prime_pow Nat.prime_two, show 2 * c + 1 + 1 = 2 * (c + 1) by ring]
  exact three_dvd_geom _

lemma even_s_of_odd {u : ℕ} (hu : Odd u) (hsq : ∀ y, u ≠ y * y) : Even (sigma1 u) := by
  have h0 : u ≠ 0 := by rintro rfl; exact hsq 0 rfl
  have key : (∑ d ∈ u.divisors, (d : ZMod 2)) = 0 := by
    refine Finset.sum_involution (fun d _ => u / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdu : d ∣ u := Nat.dvd_of_mem_divisors hd
      have hd' : Odd d := Odd.of_dvd_nat hu hdu
      have he' : Odd (u / d) := Odd.of_dvd_nat hu (Nat.div_dvd_of_dvd hdu)
      have : Even (d + u / d) := Odd.add_odd hd' he'
      rw [← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff_even).2 this
    · intro d hd _ heq
      have hdu : d ∣ u := Nat.dvd_of_mem_divisors hd
      apply hsq d
      rw [← Nat.div_mul_cancel hdu, heq]
    · intro d hd
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), h0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) h0
  have : ((sigma1 u : ℕ) : ZMod 2) = 0 := by
    unfold sigma1; push_cast; exact key
  exact (ZMod.natCast_eq_zero_iff_even).1 this

lemma not_sq_pred_prime (x : ℕ) (h : (x * x - 1).Prime) : x = 2 := by
  have hx2 : 2 ≤ x := by
    rcases x with _ | _ | x
    · simp at h
    · simp at h
    · omega
  have hd : x - 1 ∣ x * x - 1 := ⟨x + 1, by
    zify [hx2, show 1 ≤ x by omega, show 1 ≤ x * x by nlinarith]; ring⟩
  rcases h.eq_one_or_self_of_dvd _ hd with h1 | h1
  · omega
  · have : x * x - 1 = (x - 1) * (x + 1) := by
      zify [hx2, show 1 ≤ x by omega, show 1 ≤ x * x by nlinarith]; ring
    rw [this] at h1
    have : 1 ≤ x - 1 := by omega
    nlinarith

theorem main (k : ℕ) (hk : IsTerm k) :
    18 ∣ k ∧ (Nat.gcd k (sigma1 k) = 2 ∨ Nat.gcd k (sigma1 k) = 3) := by
  obtain ⟨h1, h2, hg⟩ := hk
  have hk3 : 3 ≤ k := by have := h1.two_le; omega
  have hk4 : k ≠ 4 := by
    rintro rfl
    rw [show Nat.gcd 4 (sigma1 4) = 1 by unfold sigma1; decide +kernel] at hg
    exact Nat.not_prime_one hg
  have h2k : 2 ∣ k := by
    by_contra h
    have : 2 ∣ k - 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h1).1 this
    have : k + 1 = 4 := by omega
    rw [this] at h2; exact absurd h2 (by norm_num)
  have h3k : 3 ∣ k := by
    by_contra h
    rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h1).1 (by omega)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h2).1 (by omega)
      omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have hcop : Nat.Coprime (2 ^ a) u :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hu)
  have hs : sigma1 (2 ^ a * u) = sigma1 (2 ^ a) * sigma1 u := s_mul hcop
  set g := Nat.gcd (2 ^ a * u) (sigma1 (2 ^ a * u)) with hgdef
  have hu0 : u ≠ 0 := by rintro rfl; simp at hk0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h2k
    exact (Nat.not_even_iff_odd.2 hu) (even_iff_two_dvd.2 h2k)
  have h3u : 3 ∣ u := by
    have : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right _ (by decide)
    exact this.dvd_of_dvd_mul_left h3k
  have toG : ∀ m, m ∣ 2 ^ a * u → m ∣ sigma1 (2 ^ a * u) → m = 1 ∨ m = g :=
    fun m h h' => hg.eq_one_or_self_of_dvd m (Nat.dvd_gcd h h')

  have four : ¬ 9 ∣ u → 4 ∣ sigma1 (2 ^ a * u) := by
    intro h9
    obtain ⟨v, rfl⟩ := h3u
    have hv : Nat.Coprime 3 v := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      rintro ⟨w, rfl⟩; exact h9 ⟨w, by ring⟩
    rw [hs, s_mul hv, show sigma1 3 = 4 by unfold sigma1; decide +kernel]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  have two_dvd : 2 ∣ 2 ^ a * u := dvd_mul_of_dvd_left (dvd_pow_self 2 ha) _
  have eighteen : 9 ∣ u → 18 ∣ 2 ^ a * u := fun h9 =>
    (show 18 = 2 * 9 by rfl) ▸ Nat.mul_dvd_mul (dvd_pow_self 2 ha) h9
  rcases Nat.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩
  ·
    have h4k : 4 ∣ 2 ^ a * u :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ a by omega)) _
    refine ⟨?_, Or.inl ?_⟩
    · by_contra h18
      have h9 : ¬ 9 ∣ u := fun h => h18 (eighteen h)
      have h2g := (toG 2 two_dvd ((by norm_num : (2:ℕ) ∣ 4).trans (four h9))).resolve_left
        (by decide)
      have h4g := (toG 4 h4k (four h9)).resolve_left (by decide)
      omega
    · by_cases he : Even (sigma1 (2 ^ a * u))
      · exact ((toG 2 two_dvd (even_iff_two_dvd.1 he)).resolve_left (by decide)).symm
      · exfalso
        rw [Nat.not_even_iff_odd, hs] at he
        have hou : Odd (sigma1 u) := (Nat.odd_mul.1 he).2
        refine (Nat.not_even_iff_odd.2 hou) (even_s_of_odd hu ?_)
        rintro y rfl
        have hsq : 2 ^ a * (y * y) = (2 ^ c * y) * (2 ^ c * y) := by rw [hc, pow_add]; ring
        have hx := not_sq_pred_prime (2 ^ c * y) (by rwa [hsq] at h1)
        exact hk4 (by rw [hsq, hx])
  ·
    have h3s : 3 ∣ sigma1 (2 ^ a * u) := by
      rw [hs, hc]; exact dvd_mul_of_dvd_left (three_dvd_s_two_pow c) _
    have hg3 : g = 3 := ((toG 3 (dvd_mul_of_dvd_right h3u _) h3s).resolve_left (by decide)).symm
    refine ⟨?_, Or.inr hg3⟩
    by_contra h18
    have h9 : ¬ 9 ∣ u := fun h => h18 (eighteen h)
    have := (toG 2 two_dvd ((by norm_num : (2:ℕ) ∣ 4).trans
      (four h9))).resolve_left (by decide)
    omega

end OeisA394757

theorem solution : type_of% @_root_.OeisA394757.isTerm_dvd := OeisA394757.main
