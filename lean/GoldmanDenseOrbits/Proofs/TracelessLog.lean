-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import GoldmanDenseOrbits.Proofs.UnitaryBasis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Exponential

public section

open Matrix Complex
open scoped ComplexConjugate

namespace GoldmanDenseOrbits

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

private theorem unitary_diagonal_entries (d : Fin 3 → ℂ)
    (hd : diagonal d ∈ unitaryGroup (Fin 3) ℂ) (i : Fin 3) : ‖d i‖ = 1 := by
  have he := mem_unitaryGroup_iff'.mp hd
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] at he
  have hi : star (d i) * d i = 1 := by
    simpa using congrArg (fun A : Mat ↦ A i i) he
  exact CStarRing.norm_of_mem_unitary (U := d i) ⟨hi, (mul_comm _ _).trans hi⟩

/-- Choose two logarithms. The negative of their sum exponentiates to the
last eigenvalue by the determinant condition and fixes the trace exactly. -/
private theorem diagonal_log (d : Fin 3 → ℂ) (hd : diagonal d ∈ unitaryGroup (Fin 3) ℂ)
    (hp : d 0 * d 1 * d 2 = 1) :
    ∃ B ∈ su3, NormedSpace.exp B = diagonal d := by
  have habs := unitary_diagonal_entries d hd
  have hn (i : Fin 3) : d i ≠ 0 := norm_ne_zero_iff.mp (by rw [habs]; norm_num)
  have hc (i : Fin 3) : star (log (d i)) = -log (d i) := by
    apply Complex.ext <;> simp [Complex.log_re, habs]
  let l : Fin 3 → ℂ := ![log (d 0), log (d 1), -(log (d 0) + log (d 1))]
  refine ⟨diagonal l, ⟨?_, ?_⟩, ?_⟩
  · rw [diagonal_conjTranspose, diagonal_neg]
    congr 1
    funext i
    change star (l i) = -l i
    fin_cases i <;> simp [l, hc, add_comm]
  · simp [trace_diagonal, Fin.sum_univ_three, l]
  · rw [Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    congr 1
    funext i
    fin_cases i <;> simp [l, Complex.exp_log (hn _), Complex.exp_neg, Complex.exp_add]
    rw [← _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hp]

/-- A skew-Hermitian traceless logarithm of a special unitary matrix,
obtained by unitary diagonalization and a determinant correction. -/
theorem traceless_log {A : Mat} (hA : A ∈ specialUnitaryGroup (Fin 3) ℂ) :
    ∃ B ∈ su3, NormedSpace.exp B = A := by
  obtain ⟨ha, hdet⟩ := mem_specialUnitaryGroup_iff.mp hA
  obtain ⟨U, hU, d, hd⟩ := diagonalize_unitary ha
  have h1 := mem_unitaryGroup_iff.mp hU
  have h2 := mem_unitaryGroup_iff'.mp hU
  have hu : IsUnit U := ⟨⟨U, star U, h1, h2⟩, rfl⟩
  have hdu : diagonal d ∈ unitaryGroup (Fin 3) ℂ := by
    rw [← hd]
    exact (unitaryGroup (Fin 3) ℂ).mul_mem
      ((unitaryGroup (Fin 3) ℂ).mul_mem (mem_unitaryGroup_iff.mpr (by rw [star_star, h2])) ha) hU
  have hdp : d 0 * d 1 * d 2 = 1 := by
    rw [← Fin.prod_univ_three, ← det_diagonal, ← hd, det_mul, det_mul, hdet, mul_one,
      ← det_mul, h2, det_one]
  obtain ⟨B, ⟨hb, ht⟩, hB⟩ := diagonal_log d hdu hdp
  refine ⟨U * B * star U, ⟨?_, ?_⟩, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hb, neg_mul, mul_neg, mul_assoc]
  · rw [trace_mul_cycle, h2, one_mul, ht]
  · rw [← Matrix.inv_eq_right_inv h1, Matrix.exp_conj U B hu, Matrix.inv_eq_right_inv h1, hB,
      ← hd, ← mul_assoc U, ← mul_assoc U, h1, one_mul, mul_assoc, h1, mul_one]

end GoldmanDenseOrbits
