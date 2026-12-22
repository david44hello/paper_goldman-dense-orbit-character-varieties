-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Arithmetic steps: §1 (finite-index subgroups) and Lemma 7.1 (a uniform exponent)

* `sec1_finite_index_pow_proof`: a finite-index subgroup contains a positive power of every
  element.
* `lem71_uniform_exponent_proof`: every `m > 0` with `φ m ≤ B` divides `((B + 1)!) ^ (B + 1)`;
  hence these `m` form a finite set with a common positive multiple, and every such multiple
  kills each complex root of unity of degree at most `B` over `ℚ` (its minimal polynomial is the
  cyclotomic polynomial of its order, of degree `φ (orderOf ζ)`).
-/

public section

namespace GoldmanDenseOrbits

/-- §1: a finite-index subgroup contains a positive power of every element. -/
theorem sec1_finite_index_pow_proof {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (g : G) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ H := by
  obtain ⟨n, hn, -, hmem⟩ :=
    H.exists_pow_mem_of_index_ne_zero (inferInstance : H.FiniteIndex).index_ne_zero g
  exact ⟨n, hn, hmem⟩

/-- If `p ^ k ∣ m` with `p` prime, `k > 0`, `m > 0` and `φ m ≤ B`, then `p ≤ B + 1` and
`k ≤ B`. -/
theorem prime_pow_bounds_of_totient_le {B m p k : ℕ} (hm : 0 < m) (hB : m.totient ≤ B)
    (hp : p.Prime) (hk : 0 < k) (hdvd : p ^ k ∣ m) : p ≤ B + 1 ∧ k ≤ B := by
  have htot : p ^ (k - 1) * (p - 1) ≤ B := by
    rw [← Nat.totient_prime_pow hp hk]
    exact (Nat.le_of_dvd (Nat.totient_pos.2 hm) (Nat.totient_dvd_of_dvd hdvd)).trans hB
  have hp2 := hp.two_le
  have hpow_pos : 0 < p ^ (k - 1) := pow_pos hp.pos _
  have hp1 : 0 < p - 1 := by omega
  have hleft : p - 1 ≤ p ^ (k - 1) * (p - 1) := Nat.le_mul_of_pos_left _ hpow_pos
  have hright : p ^ (k - 1) ≤ p ^ (k - 1) * (p - 1) := Nat.le_mul_of_pos_right _ hp1
  have h2 : k - 1 < 2 ^ (k - 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k - 1) ≤ p ^ (k - 1) := Nat.pow_le_pow_left hp2 _
  omega

/-- Every `m > 0` with `φ m ≤ B` divides `((B + 1)!) ^ (B + 1)`. -/
theorem dvd_factorial_pow_of_totient_le {B m : ℕ} (hm : 0 < m) (hB : m.totient ≤ B) :
    m ∣ (Nat.factorial (B + 1)) ^ (B + 1) := by
  have hN : (Nat.factorial (B + 1)) ^ (B + 1) ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  rw [← Nat.factorization_le_iff_dvd hm.ne' hN]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases Nat.eq_zero_or_pos (m.factorization p) with h0 | hkpos
  · rw [h0]
    exact Nat.zero_le _
  obtain ⟨hpB, hkB⟩ :=
    prime_pow_bounds_of_totient_le hm hB hp hkpos (Nat.ordProj_dvd m p)
  have hfac : 1 ≤ (Nat.factorial (B + 1)).factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (hp.dvd_factorial.2 hpB)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  nlinarith

/-- Lemma 7.1, arithmetic step: for each bound `B`, finitely many `m` have `φ(m) ≤ B`, a
positive `M` divisible by all of them exists, and every such `M` kills every complex root of
unity whose degree over `ℚ` is at most `B`. -/
theorem lem71_uniform_exponent_proof (B : ℕ) :
    {m : ℕ | 0 < m ∧ m.totient ≤ B}.Finite ∧
      (∃ M : ℕ, 0 < M ∧ ∀ m, 0 < m → m.totient ≤ B → m ∣ M) ∧
      ∀ M : ℕ, (∀ m, 0 < m → m.totient ≤ B → m ∣ M) →
        ∀ ζ : ℂ, IsOfFinOrder ζ → (minpoly ℚ ζ).natDegree ≤ B → ζ ^ M = 1 := by
  have hN : 0 < (Nat.factorial (B + 1)) ^ (B + 1) := pow_pos (Nat.factorial_pos _) _
  refine ⟨?_, ⟨_, hN, fun m hm hB => dvd_factorial_pow_of_totient_le hm hB⟩, ?_⟩
  · exact (Set.finite_Iic _).subset fun m hm =>
      Nat.le_of_dvd hN (dvd_factorial_pow_of_totient_le hm.1 hm.2)
  · intro M hM ζ hζ hdeg
    have hpos : 0 < orderOf ζ := hζ.orderOf_pos
    have htot : (orderOf ζ).totient ≤ B := by
      rw [← Polynomial.natDegree_cyclotomic (orderOf ζ) ℚ,
        Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf ζ) hpos]
      exact hdeg
    exact orderOf_dvd_iff_pow_eq_one.1 (hM _ hpos htot)

end GoldmanDenseOrbits
