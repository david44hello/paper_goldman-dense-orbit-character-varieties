-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Real.Irrational

/-!
# §10: the circle `s_1 s_2`, its density, and the element not conjugate to its inverse

Proofs of `sec10_s1s2_circle`, `sec10_circle_dense` and `sec10_inverse_not_conj` from
`GoldmanDenseOrbits.Paper.Statements`, as `*_proof` theorems with identical statements.
-/

public section

namespace GoldmanDenseOrbits

open Set Matrix Complex

/-! ### Unit complex numbers -/

/-- `star (e^z) = e^{conj z}`. -/
theorem star_exp_eq (z : ℂ) : star (exp z) = exp ((starRingEnd ℂ) z) := by
  rw [Complex.exp_conj]
  rfl

/-- If `Re z = 0` then `e^z` is a unit complex number. -/
theorem exp_mul_star_exp (z : ℂ) (hz : z.re = 0) : exp z * star (exp z) = 1 := by
  rw [star_exp_eq, ← Complex.exp_add, Complex.add_conj, hz]
  simp

/-- If `Re z = 0` then `star (e^z) = (e^z)⁻¹`. -/
theorem star_exp_eq_inv (z : ℂ) (hz : z.re = 0) : star (exp z) = (exp z)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm]
  exact exp_mul_star_exp z hz

/-! ### The plane vectors and their reflections -/

/-- The square root of two, as a complex number. -/
theorem sqrt_two_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero]
  positivity

theorem star_sqrt_two_complex : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) :=
  Complex.conj_ofReal _

/-- The plane vector in terms of the unit `u = e^{iα}`. -/
theorem planeVec_eq (α : ℝ) :
    planeVec α = ![(exp (α * I))⁻¹ / ((Real.sqrt 2 : ℝ) : ℂ), exp (α * I) / ((Real.sqrt 2 : ℝ) : ℂ), 0] := by
  rw [planeVec, Complex.exp_neg]

theorem re_ofReal_mul_I (x : ℝ) : ((x : ℂ) * I).re = 0 := by simp

/-- The reflection `s(v)` of a plane vector, in the eigenbasis. -/
theorem sMat_planeVec (α : ℝ) :
    sMat (planeVec α) =
      !![0, (exp (α * I))⁻¹ ^ 2, 0; exp (α * I) ^ 2, 0, 0; 0, 0, -1] := by
  have hu : exp (α * I) ≠ 0 := exp_ne_zero _
  have hsu : (starRingEnd ℂ) (exp (α * I)) = (exp (α * I))⁻¹ :=
    star_exp_eq_inv _ (re_ofReal_mul_I α)
  have hs := sqrt_two_sq_complex
  have hs0 := sqrt_two_ne_zero_complex
  rw [planeVec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sMat, vecMulVec, hsu] <;>
    field_simp <;> linear_combination -hs

/-- The plane vectors are unit vectors. -/
theorem planeVec_unit (α : ℝ) : star (planeVec α) ⬝ᵥ planeVec α = 1 := by
  have hu : exp (α * I) ≠ 0 := exp_ne_zero _
  have hsu : (starRingEnd ℂ) (exp (α * I)) = (exp (α * I))⁻¹ :=
    star_exp_eq_inv _ (re_ofReal_mul_I α)
  have hs := sqrt_two_sq_complex
  have hs0 := sqrt_two_ne_zero_complex
  rw [planeVec_eq]
  simp [dotProduct, Fin.sum_univ_three, hsu]
  field_simp
  linear_combination -hs

/-- Product of two reflection matrices of the shape of `sMat_planeVec`. -/
theorem refl_mul_refl (a b : ℂ) :
    !![0, a⁻¹ ^ 2, 0; a ^ 2, 0, 0; 0, 0, -1] * !![0, b⁻¹ ^ 2, 0; b ^ 2, 0, 0; 0, 0, (-1 : ℂ)] =
      diagonal ![a⁻¹ ^ 2 * b ^ 2, a ^ 2 * b⁻¹ ^ 2, 1] := by
  rw [Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem exp_sq (z : ℂ) : exp z ^ 2 = exp (2 * z) := by
  rw [sq, ← Complex.exp_add, two_mul]

theorem exp_inv_sq_mul_sq (α β : ℝ) :
    (exp (α * I))⁻¹ ^ 2 * exp (β * I) ^ 2 = exp (-(((2 * (α - β) : ℝ) : ℂ) * I)) := by
  rw [← Complex.exp_neg, exp_sq, exp_sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exp_sq_mul_inv_sq (α β : ℝ) :
    exp (α * I) ^ 2 * (exp (β * I))⁻¹ ^ 2 = exp ((((2 * (α - β) : ℝ) : ℂ) * I)) := by
  rw [← Complex.exp_neg, exp_sq, exp_sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `s_1 s_2` is the circle element of angle `2(α - β)`. -/
theorem sMat_planeVec_mul (α β : ℝ) :
    sMat (planeVec α) * sMat (planeVec β) = circleMat (2 * (α - β)) := by
  rw [sMat_planeVec, sMat_planeVec, refl_mul_refl, circleMat, exp_inv_sq_mul_sq,
    exp_sq_mul_inv_sq]

/-! ### The circle -/

theorem circleMat_mul (a b : ℝ) : circleMat a * circleMat b = circleMat (a + b) := by
  rw [circleMat, circleMat, circleMat, diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · show exp (-((a : ℂ) * I)) * exp (-((b : ℂ) * I)) = exp (-(((a + b : ℝ) : ℂ) * I))
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · show exp ((a : ℂ) * I) * exp ((b : ℂ) * I) = exp (((a + b : ℝ) : ℂ) * I)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · show (1 : ℂ) * 1 = 1
    rw [one_mul]

theorem circleMat_zero : circleMat 0 = 1 := by
  rw [circleMat, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

theorem circleMat_pow (θ : ℝ) (n : ℕ) : circleMat θ ^ n = circleMat (n * θ) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, circleMat_zero]
  | succ n ih =>
    rw [pow_succ, ih, circleMat_mul]
    congr 1
    push_cast
    ring

theorem circleMat_two_pi : circleMat (2 * Real.pi) = 1 := by
  rw [circleMat, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.exp_neg]

theorem circleMat_periodic : Function.Periodic circleMat (2 * Real.pi) := by
  intro θ
  rw [← circleMat_mul, circleMat_two_pi, Matrix.mul_one]

theorem continuous_circleMat : Continuous circleMat := by
  unfold circleMat
  apply Continuous.matrix_diagonal
  fun_prop

theorem isClosed_range_circleMat : IsClosed (range circleMat) :=
  (circleMat_periodic.compact_of_continuous (by positivity) continuous_circleMat).isClosed

/-! ### The element `gMat t` -/

theorem gMat_mem (t : ℝ) : gMat t ∈ specialUnitaryGroup (Fin 3) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [gMat, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    ext i
    fin_cases i
    · exact exp_mul_star_exp ((t : ℂ) * I) (by simp)
    · exact exp_mul_star_exp ((t : ℂ) * I) (by simp)
    · exact exp_mul_star_exp (-(2 * (t : ℂ)) * I) (by simp)
  · rw [gMat, det_diagonal, Fin.prod_univ_three]
    show exp ((t : ℂ) * I) * exp ((t : ℂ) * I) * exp (-(2 * (t : ℂ)) * I) = 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring

theorem gMat_inv (t : ℝ) :
    (gMat t)⁻¹ = diagonal ![exp (-(t * I)), exp (-(t * I)), exp ((2 * t) * I)] := by
  apply inv_eq_left_inv
  rw [gMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i
  · show exp (-((t : ℂ) * I)) * exp ((t : ℂ) * I) = 1
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · show exp (-((t : ℂ) * I)) * exp ((t : ℂ) * I) = 1
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  · show exp (2 * (t : ℂ) * I) * exp (-(2 * (t : ℂ)) * I) = 1
    rw [← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero]

/-- If `t / π` is irrational then `sin t ≠ 0`. -/
theorem sin_ne_zero_of_irrational (t : ℝ) (ht : Irrational (t / Real.pi)) : Real.sin t ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
  apply ht.ne_int n
  rw [← hn, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- If `sin t (1 - cos t) = 0` then `sin t = 0`. -/
theorem sin_eq_zero_of_mul (t : ℝ) (h : Real.sin t * (1 - Real.cos t) = 0) : Real.sin t = 0 := by
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · have hc : Real.cos t = 1 := by linarith
    have hsc := Real.sin_sq_add_cos_sq t
    rw [hc] at hsc
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)

/-! ### Target theorems -/

/-- §10: in the orthonormal eigenbasis, the plane vectors are unit vectors and `s_1 s_2` is the
circle element of angle `2(α - β)`, with `s_2 s_1` its inverse and powers along the circle. -/
theorem sec10_s1s2_circle_proof (α β : ℝ) :
    star (planeVec α) ⬝ᵥ planeVec α = 1 ∧
      sMat (planeVec α) * sMat (planeVec β) = circleMat (2 * (α - β)) ∧
      sMat (planeVec β) * sMat (planeVec α) = circleMat (-(2 * (α - β))) ∧
      ∀ n : ℕ, (sMat (planeVec α) * sMat (planeVec β)) ^ n = circleMat (n * (2 * (α - β))) := by
  refine ⟨planeVec_unit α, sMat_planeVec_mul α β, ?_, ?_⟩
  · rw [sMat_planeVec_mul]
    congr 1
    ring
  · intro n
    rw [sMat_planeVec_mul, circleMat_pow]

/-- §10: when `(α - β)/π` is irrational, the subgroup generated by `s_1 s_2` is dense in the
circle `diag(e^{-iθ}, e^{iθ}, 1)`. -/
theorem sec10_circle_dense_proof (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) :
    closure (range fun n : ℤ => circleMat (n * (2 * (α - β)))) = range circleMat := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_range_circleMat
    rintro _ ⟨n, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨θ, rfl⟩
    have hd : Dense (AddSubgroup.closure {2 * (α - β), 2 * Real.pi} : Set ℝ) := by
      rw [dense_addSubgroupClosure_pair_iff, mul_div_mul_left _ _ (two_ne_zero' ℝ)]
      exact hirr
    have hsub : circleMat '' (AddSubgroup.closure {2 * (α - β), 2 * Real.pi} : Set ℝ) ⊆
        range fun n : ℤ => circleMat (n * (2 * (α - β))) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
      refine ⟨m, ?_⟩
      simp only
      rw [(circleMat_periodic.zsmul k) (m • (2 * (α - β))), zsmul_eq_mul]
    exact closure_mono hsub (mem_closure_image continuous_circleMat.continuousAt (hd θ))

/-- §10: for `t/π` irrational, the element with eigenvalues `e^{it}, e^{it}, e^{-2it}` lies in
`SU(3)` and is not conjugate to its inverse, even in `GL_3(ℂ)`. -/
theorem sec10_inverse_not_conj_proof (t : ℝ) (ht : Irrational (t / Real.pi)) :
    gMat t ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      ¬ ∃ g : GL (Fin 3) ℂ, (g : Matrix (Fin 3) (Fin 3) ℂ) * gMat t * (g⁻¹ : GL (Fin 3) ℂ) =
        (gMat t)⁻¹ := by
  refine ⟨gMat_mem t, ?_⟩
  rintro ⟨g, hg⟩
  have htr := congrArg Matrix.trace hg
  rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, gMat_inv] at htr
  have him := congrArg Complex.im htr
  simp [gMat, trace_diagonal, Fin.sum_univ_three, Complex.exp_im] at him
  apply sin_ne_zero_of_irrational t ht
  apply sin_eq_zero_of_mul t
  rw [Real.sin_two_mul] at him
  linear_combination him / 4

end GoldmanDenseOrbits
