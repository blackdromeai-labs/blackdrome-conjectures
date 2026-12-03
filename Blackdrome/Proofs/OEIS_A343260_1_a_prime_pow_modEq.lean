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
import Blackdrome.Statements.OEIS_A343260_1

namespace BdrA343260

def v (k : ℕ) : ℤ :=
  match k % 6 with
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1

def u (k : ℕ) : ℤ :=
  match k % 6 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | _ => -1

lemma mod6_cases (k : ℕ) :
    (k % 6 = 0 ∧ (k+1) % 6 = 1 ∧ (k+2) % 6 = 2) ∨ (k % 6 = 1 ∧ (k+1) % 6 = 2 ∧ (k+2) % 6 = 3) ∨
    (k % 6 = 2 ∧ (k+1) % 6 = 3 ∧ (k+2) % 6 = 4) ∨ (k % 6 = 3 ∧ (k+1) % 6 = 4 ∧ (k+2) % 6 = 5) ∨
    (k % 6 = 4 ∧ (k+1) % 6 = 5 ∧ (k+2) % 6 = 0) ∨ (k % 6 = 5 ∧ (k+1) % 6 = 0 ∧ (k+2) % 6 = 1) := by
  omega

lemma hv (k : ℕ) : v (k+2) = v (k+1) - v k := by
  rcases mod6_cases k with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [v, a, b, c]

lemma hu (k : ℕ) : u (k+2) = u (k+1) - u k := by
  rcases mod6_cases k with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [u, a, b, c]

lemma hvu (k : ℕ) : v (k+1) = u (k+1) - 2 * u k := by
  rcases mod6_cases k with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [u, v, a, b, c]

lemma main (x : ℤ) (k : ℕ) : ∃ e f : ℤ,
    (OeisA343260.lucPair (1 + x) k).1 = v k + k * x * u k + x ^ 2 * e ∧
    (OeisA343260.lucPair (1 + x) k).2 = v (k+1) + (k+1) * x * u (k+1) + x ^ 2 * f := by
  induction k with
  | zero => exact ⟨0, 0, by simp [OeisA343260.lucPair, v], by simp [OeisA343260.lucPair, v, u]⟩
  | succ k ih =>
    obtain ⟨e, f, h1, h2⟩ := ih
    refine ⟨f, (k+1) * u (k+1) + f + x * f - e, by simp only [OeisA343260.lucPair]; rw [h2]; push_cast; ring, ?_⟩
    simp only [OeisA343260.lucPair]
    rw [h1, h2, hv, hu, hvu]
    push_cast
    ring

end BdrA343260

theorem solution : type_of% @_root_.OeisA343260.a_prime_pow_modEq := by
  intro p r hp h5 hr
  set N := p ^ r with hN
  have h2 : ¬ 2 ∣ N := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h); omega
  have h3 : ¬ 3 ∣ N := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow h); omega
  have hv1 : BdrA343260.v N = 1 := by
    have : N % 6 = 1 ∨ N % 6 = 5 := by omega
    rcases this with h | h <;> simp [BdrA343260.v, h]
  obtain ⟨e, f, h1, -⟩ := BdrA343260.main (N : ℤ) N
  unfold OeisA343260.a
  rw [add_comm, h1, hv1]
  have hpow : ((p : ℤ) ^ (2 * r)) = (N : ℤ) ^ 2 := by rw [hN]; push_cast; ring
  rw [hpow, Int.modEq_iff_dvd]
  exact ⟨-(BdrA343260.u N) - e, by ring⟩
