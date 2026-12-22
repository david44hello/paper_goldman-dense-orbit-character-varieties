-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing

/-!
# §10: explicit `3 × 3` matrix computations

Proofs of the explicit matrix identities of §10 (the `SU(3)` example): the reflections
`s(v) = 2 v v^* - I`, the relations, the formula for `Y = s(v_3) X_0 s(v_3)⁻¹` and its entries,
the eigenvalues of `(ad X_0)^2`, and the bracket of two off-block matrices.
-/

public section

namespace GoldmanDenseOrbits

open Matrix Complex

/-! ### The reflections `s(v)` -/

/-- Entry formula for `s(v) = 2 v v^* - I`. -/
theorem sMat_apply (v : Fin 3 → ℂ) (i j : Fin 3) :
    sMat v i j = 2 * (v i * star (v j)) - (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  simp only [sMat, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]

/-- For a unit vector `v`, the projection `v v^*` is idempotent. -/
theorem vecMulVec_star_idem (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v) := by
  rw [vecMulVec_mul_vecMulVec, hv, one_smul]

/-- For a unit vector `v`, `s(v)` is an involution. -/
theorem sMat_mul_self (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) : sMat v * sMat v = 1 := by
  have hP := vecMulVec_star_idem v hv
  set P := vecMulVec v (star v)
  have hexp : (P + P - 1) * (P + P - 1) = P * P + P * P + P * P + P * P - (P + P + P + P) + 1 := by
    noncomm_ring
  rw [sMat, two_smul, hexp, hP]
  abel

/-- `s(v)` is self-adjoint. -/
theorem star_sMat (v : Fin 3 → ℂ) : star (sMat v) = sMat v := by
  ext i j
  simp only [star_apply, sMat_apply, star_sub, star_mul, star_star, one_apply]
  by_cases h : i = j
  · subst h
    simp only [ite_true, star_ofNat, star_one]
    ring
  · simp [h, Ne.symm h, mul_comm]

/-- `det s(v) = 1` for a unit vector `v`. -/
theorem det_sMat (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) : (sMat v).det = 1 := by
  have hv3 : star (v 0) * v 0 + star (v 1) * v 1 + star (v 2) * v 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three, Pi.star_apply] using hv
  rw [det_fin_three]
  simp only [sMat_apply, one_apply]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, sub_zero]
  linear_combination (2 : ℂ) * hv3

/-! ### Real unit vectors -/

/-- A real vector `(a, b, c)` with `a^2 + b^2 + c^2 = 1` is a unit vector of `ℂ^3`. -/
theorem realVec_unit (a b c : ℝ) (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    star (realVec a b c) ⬝ᵥ realVec a b c = 1 := by
  have hC : ((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) = 1 := by rw [habc]; simp
  push_cast at hC
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, realVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Complex.star_def, Complex.conj_ofReal]
  linear_combination hC

/-! ### `(ad X_0)^2` -/

/-- `X_0 = diag(i, -i, 0)`. -/
theorem X0_eq_diagonal : X0 = diagonal ![I, -I, 0] := by
  rw [X0, Dmat, ← diagonal_smul]
  congr 1
  ext k
  fin_cases k <;> simp

/-- The commutator with a diagonal matrix, entrywise. -/
theorem comm_diagonal_apply (d : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    comm (diagonal d) M i j = (d i - d j) * M i j := by
  simp only [comm, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- `(ad X_0)^2` is diagonal in the matrix units, with eigenvalue `(x_i - x_j)^2`. -/
theorem adX0_sq_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    comm X0 (comm X0 M) i j = (![I, -I, 0] i - ![I, -I, 0] j) ^ 2 * M i j := by
  rw [X0_eq_diagonal, comm_diagonal_apply, comm_diagonal_apply]
  ring

/-! ### Target statements -/

theorem sec10_s_mem_SU3_proof (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    sMat v ∈ specialUnitaryGroup (Fin 3) ℂ ∧ sMat v * sMat v = 1 ∧ sMat v *ᵥ v = v ∧
      ∀ w, star v ⬝ᵥ w = 0 → sMat v *ᵥ w = -w := by
  have hsq := sMat_mul_self v hv
  refine ⟨mem_specialUnitaryGroup_iff.2 ⟨?_, det_sMat v hv⟩, hsq, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_sMat, hsq]
  · rw [sMat, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hv, MulOpposite.op_one,
      one_smul, two_smul, add_sub_cancel_right]
  · intro w hw
    rw [sMat, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, hw, MulOpposite.op_zero,
      zero_smul, smul_zero, zero_sub]

theorem sec10_relations_proof (v : Fin 3 → Fin 3 → ℂ) (hv : ∀ j, star (v j) ⬝ᵥ v j = 1) :
    sMat (v 0) * sMat (v 0) * sMat (v 1) * sMat (v 1) * sMat (v 2) * sMat (v 2) = 1 := by
  rw [sMat_mul_self _ (hv 0), one_mul, sMat_mul_self _ (hv 1), one_mul, sMat_mul_self _ (hv 2)]

theorem sec10_Y_formula_proof (a b c : ℝ) (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    sMat (realVec a b c) * X0 * (sMat (realVec a b c))⁻¹ =
      I • (Dmat - (2 : ℂ) • (vecMulVec (realVec a b c) (star (realVec a b c)) * Dmat +
          Dmat * vecMulVec (realVec a b c) (star (realVec a b c))) +
        ((4 * (a ^ 2 - b ^ 2) : ℝ) : ℂ) • vecMulVec (realVec a b c) (star (realVec a b c))) := by
  rw [inv_eq_right_inv (sMat_mul_self _ (realVec_unit a b c habc)), X0_eq_diagonal, Dmat]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, sMat_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [realVec, one_apply] <;>
    ring

theorem sec10_Y_entries_proof :
    4 * ((1 / Real.sqrt 2) ^ 2 - (1 / 2 : ℝ) ^ 2) = 1 ∧
      Ymat 0 1 = I / ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
      Ymat 0 2 = -I / ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
      Ymat 1 2 = 3 * I / 4 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : 4 * ((1 / Real.sqrt 2) ^ 2 - (1 / 2 : ℝ) ^ 2) = 1 := by
    rw [div_pow, h2]; norm_num
  have habc : (1 / Real.sqrt 2) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
    rw [div_pow, h2]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hY : Ymat = I • (Dmat - (2 : ℂ) • (vecMulVec v3 (star v3) * Dmat +
      Dmat * vecMulVec v3 (star v3)) + vecMulVec v3 (star v3)) := by
    rw [Ymat, v3, sec10_Y_formula_proof _ _ _ habc, h4, ofReal_one, one_smul]
  refine ⟨h4, ?_, ?_, ?_⟩ <;>
    rw [hY] <;>
    simp only [Dmat, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, mul_diagonal,
      diagonal_mul, vecMulVec_apply, Pi.star_apply, smul_eq_mul] <;>
    simp [v3, realVec] <;>
    field_simp <;>
    ring

theorem sec10_adX0_sq_proof :
    (∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsDiag → comm X0 (comm X0 M) = 0) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) → M i j = 0) →
          comm X0 (comm X0 M) = (-4 : ℂ) • M) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, (i = 2 ↔ j = 2) → M i j = 0) →
          comm X0 (comm X0 M) = -M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    ext i j
    rw [adX0_sq_apply, Matrix.zero_apply]
    by_cases h : i = j
    · subst h
      simp
    · rw [hM h, mul_zero]
  · intro M hM
    ext i j
    rw [adX0_sq_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    · have hc : (![I, -I, 0] i - ![I, -I, 0] j) ^ 2 = -4 := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> linear_combination 4 * I_sq
      rw [hc]
    · rw [hM i j h, mul_zero, mul_zero]
  · intro M hM
    ext i j
    rw [adX0_sq_apply, Matrix.neg_apply]
    by_cases h : (i = 2 ↔ j = 2)
    · rw [hM i j h, mul_zero, neg_zero]
    · have hc : (![I, -I, 0] i - ![I, -I, 0] j) ^ 2 = -1 := by
        fin_cases i <;> fin_cases j <;> simp at h ⊢
      rw [hc, neg_one_mul]

theorem sec10_bracket_U_proof :
    comm (Uoff ![1, 0]) (Uoff ![I, 0]) = (2 * I) • diagonal ![(1 : ℂ), 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [comm, Uoff] <;>
    ring

end GoldmanDenseOrbits
