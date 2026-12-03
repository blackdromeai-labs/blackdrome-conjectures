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
import Blackdrome.Statements.OEIS_A074724_1

namespace OeisA074724Sol

lemma cassini (i : ℕ) :
    (Nat.fib (2*i+1) : ℤ)^2 + Nat.fib (2*i+1) * Nat.fib (2*i+2) - (Nat.fib (2*i+2))^2 = 1 := by
  induction i with
  | zero => simp [Nat.fib_add_two]
  | succ i ih =>
    have h1 : Nat.fib (2*(i+1)+1) = Nat.fib (2*i+1) + Nat.fib (2*i+2) := by
      rw [show 2*(i+1)+1 = (2*i+1)+2 by ring, Nat.fib_add_two]; try ring_nf
    have h2 : Nat.fib (2*(i+1)+2) = Nat.fib (2*i+2) + Nat.fib (2*(i+1)+1) := by
      rw [show 2*(i+1)+2 = (2*(i+1)+1)+1 by ring, Nat.fib_add_two]; try ring_nf
    rw [h2, h1]; push_cast; nlinarith [ih]

lemma f3 (i : ℕ) :
    Nat.fib (3*(2*i+2)) = Nat.fib (2*i+2) * (5 * Nat.fib (2*i+2)^2 + 3) := by
  have hc := cassini i
  have e1 : 3*(2*i+2) = (2*(2*i+1)+1) + (2*i+1+1) + 1 := by ring
  have e2 : Nat.fib (2*(2*i+1)+1) = Nat.fib (2*i+1+1)^2 + Nat.fib (2*i+1)^2 := Nat.fib_two_mul_add_one _
  have e3 : Nat.fib (2*(2*i+1)+2) = Nat.fib (2*i+2) * (2*Nat.fib (2*i+1) + Nat.fib (2*i+2)) := by
    have h := Nat.fib_two_mul (2*i+1+1)
    have h4 : Nat.fib (2*i+1+1+1) = Nat.fib (2*i+1) + Nat.fib (2*i+2) := Nat.fib_add_two
    rw [show 2*(2*i+1)+2 = 2*(2*i+1+1) by ring, h, h4]
    have : 2*(Nat.fib (2*i+1) + Nat.fib (2*i+2)) - Nat.fib (2*i+1+1) = 2*Nat.fib (2*i+1) + Nat.fib (2*i+2) := by
      show _ - Nat.fib (2*i+2) = _
      omega
    rw [show 2*i+1+1 = 2*i+2 by ring] at *
    rw [this]
  have e4 : Nat.fib (2*i+1+2) = Nat.fib (2*i+1) + Nat.fib (2*i+2) := Nat.fib_add_two
  rw [e1, Nat.fib_add, e2, show 2*(2*i+1)+1+1 = 2*(2*i+1)+2 by ring, e3, show 2*i+1+1 = 2*i+2 by ring, e4]
  zify at hc ⊢
  nlinarith [hc]

lemma f12 (n : ℕ) : Nat.fib (3*(4*n)) = Nat.fib (4*n) * (5 * Nat.fib (4*n)^2 + 3) := by
  rcases n with _ | n
  · simp
  · have := f3 (2*n+1)
    rwa [show 2*(2*n+1)+2 = 4*(n+1) by ring] at this

lemma fib24 (n : ℕ) : Nat.fib (n+24) % 9 = Nat.fib n % 9 := by
  have h := Nat.fib_add 23 n
  rw [show 23+n+1 = n+24 by ring] at h
  rw [h]
  have a : Nat.fib 23 = 28657 := by decide +kernel
  have b : Nat.fib (23+1) = 46368 := by decide +kernel
  rw [a, b]; omega

lemma fib4_mod (q r : ℕ) : Nat.fib (4*(6*q+r)) % 9 = Nat.fib (4*r) % 9 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4*(6*(q+1)+r) = 4*(6*q+r) + 24 by ring, fib24, ih]

lemma fib4_mod3 (m : ℕ) (hm : ¬ 3 ∣ m) : Nat.fib (4*m) % 9 = 3 ∨ Nat.fib (4*m) % 9 = 6 := by
  have h := fib4_mod (m/6) (m%6)
  rw [show 6*(m/6) + m%6 = m by omega] at h
  rw [h]
  have : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h3 : m % 6 ≠ 0 ∧ m % 6 ≠ 3 := by omega
  interval_cases hr : m % 6 <;> first | (exfalso; omega) | (left; decide +kernel) | (right; decide +kernel)

lemma val (m : ℕ) (hm : ¬ 3 ∣ m) (e : ℕ) :
    ∃ u, ¬ 3 ∣ u ∧ Nat.fib (4*(3^e*m)) = 3^(e+1) * u := by
  induction e with
  | zero =>
    have := fib4_mod3 m hm
    refine ⟨Nat.fib (4*m) / 3, by omega, ?_⟩
    simp only [pow_zero, one_mul, zero_add, pow_one]
    omega
  | succ e ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u * (5 * 3^(2*e+1) * u^2 + 1), ?_, ?_⟩
    · intro hd
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with h1 | h1
      · exact hu h1
      · have : 3 ∣ 5 * 3^(2*e+1) * u^2 := Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
        have := (Nat.dvd_add_right this).1 h1
        omega
    · rw [show 4*(3^(e+1)*m) = 3*(4*(3^e*m)) by ring, f12 (3^e*m), h]
      ring

lemma S2 (e : ℕ) : 2 * (∑ i ∈ Finset.range (e+1), (3:ℚ)^i) + 1 = 3^(e+1) := by
  induction e with
  | zero => norm_num
  | succ e ih => rw [Finset.sum_range_succ _ (e+1), pow_succ (3:ℚ) (e+1)]; linarith

lemma a_eq (n : ℕ) (hn : 1 ≤ n) (e m : ℕ) (hm : ¬ 3 ∣ m) (h : n = 3^e * m) :
    OeisA074724.a n = 3^(e+1) := by
  obtain ⟨u, hu, hf⟩ := val m hm e
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero 3))
  have hen : e < n := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 3)) (h ▸ Nat.le_mul_of_pos_right _ hm0)
  unfold OeisA074724.a
  rw [← h] at hf
  rw [hf, show 4*n = (e+1) + (4*n-(e+1)) by omega, pow_add (3:ℕ) (e+1), Nat.gcd_mul_left]
  have : Nat.Coprime u (3^(4*n-(e+1))) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hu).symm
  rw [Nat.Coprime.gcd_eq_one this]; simp

end OeisA074724Sol

theorem solution : type_of% @_root_.OeisA074724.a074724_sigma := by
  intro n hn
  obtain ⟨e, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 3 (by norm_num)
  rw [OeisA074724Sol.a_eq n hn e m hm h]
  have hc : Nat.Coprime (3^e) m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm)
  have hc' : Nat.Coprime (3^(e+1)) m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm)
  have hn3 : 3 * n = 3^(e+1) * m := by rw [h]; ring
  rw [hn3, h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc',
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero 3))
  have hs : (0:ℚ) < ArithmeticFunction.sigma 1 m := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 m hm0.ne'
  have := OeisA074724Sol.S2 e
  rw [Finset.sum_range_succ _ (e+1)]
  push_cast
  generalize (∑ i ∈ Finset.range (e+1), (3:ℚ)^i) = S at *
  generalize (ArithmeticFunction.sigma 1 m : ℚ) = s at *
  generalize (3:ℚ)^(e+1) = T at *
  subst this
  have hden : (S + (2*S+1)) * s - 3 * (S * s) = s := by ring
  rw [hden, eq_div_iff hs.ne']
  ring
