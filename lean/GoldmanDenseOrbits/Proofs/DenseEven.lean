-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Proofs.ClosedLines
public import GoldmanDenseOrbits.Proofs.TracelessLog
public import GoldmanDenseOrbits.Proofs.EvenWords
public import GoldmanDenseOrbits.Proofs.LieSpan
public import Mathlib.Analysis.Matrix.Normed

/-!
# Density of the even words

The closure contains all exponentials of the two infinitesimal generators.
Differentiating conjugation in the closed subspace of exponential
directions shows that it is closed under commutators. The explicit Lie span
and a traceless logarithm for every special unitary matrix conclude the proof.
-/

public section

namespace GoldmanDenseOrbits

open Set Matrix Complex

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

private theorem exp_X (t : ℝ) :
    NormedSpace.exp (t • X0) = circleMat (-t) := by
  rw [X0_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def, circleMat,
    ← Complex.exp_eq_exp_ℂ]
  congr 1
  funext i
  fin_cases i <;> simp [Complex.real_smul, Complex.exp_zero]

private theorem exp_Y (t : ℝ) :
    NormedSpace.exp (t • Ymat) = sMat v3 * circleMat (-t) * sMat v3 := by
  have h : sMat v3 * sMat v3 = 1 := third_sq 0 0
  have hu : IsUnit (sMat v3) := ⟨⟨sMat v3, sMat v3, h, h⟩, rfl⟩
  have he : t • Ymat = sMat v3 * (t • X0) * (sMat v3)⁻¹ := by
    rw [Ymat, Matrix.mul_smul, Matrix.smul_mul]
  rw [he, Matrix.exp_conj _ _ hu, Matrix.inv_eq_right_inv h, exp_X]

open scoped Matrix.Norms.Operator in
private theorem all_exp_mem (S : Submonoid Mat) (hs : IsClosed (S : Set Mat))
    (hX : ∀ t : ℝ, NormedSpace.exp (t • X0) ∈ S)
    (hY : ∀ t : ℝ, NormedSpace.exp (t • Ymat) ∈ S) :
    specialUnitaryGroup (Fin 3) ℂ ≤ S := by
  obtain ⟨V, hV, hcomm⟩ := exponential_lines S hs
  have hle : lieClosure {X0, Ymat} ≤ V := by
    apply sInf_le
    exact ⟨Set.insert_subset ((hV _).mpr hX) (Set.singleton_subset_iff.mpr ((hV _).mpr hY)),
      hcomm⟩
  rw [sec10_lieSpan_su3_proved] at hle
  intro A hA
  obtain ⟨B, hB, rfl⟩ := traceless_log hA
  simpa only [one_smul] using! (hV B).mp (hle hB) 1

/-- The three involutions of the genus-two example have even-word image
dense in the full special unitary group for every irrational angle ratio. -/
theorem sec10_dense_even_proved (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) :
    let s : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      ![sMat (planeVec α), sMat (planeVec β), sMat v3]
    closure (↑(Submonoid.closure (Set.range fun ij : Fin 3 × Fin 3 ↦ s ij.1 * s ij.2)) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  let s := triple α β
  let S := (products s).topologicalClosure
  change (S : Set Mat) = (specialUnitaryGroup (Fin 3) ℂ : Set Mat)
  apply Set.Subset.antisymm (products_special α β)
  apply all_exp_mem S (products s).isClosed_topologicalClosure
  · intro t
    rw [exp_X]
    exact circle_in_even_closure α β hirr _
  · intro t
    rw [exp_Y]
    exact involution_conj s (third_sq α β) (circle_in_even_closure α β hirr _)

end GoldmanDenseOrbits
