-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# Exponentials of matrices and one-parameter groups

Small facts on the matrix exponential, the embedding of `G` in the matrices, and the adjoint action.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem isEmbedding_toMat : IsEmbedding (toMat : G → Mat n) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem continuous_toMat : Continuous (toMat : G → Mat n) := isEmbedding_toMat.continuous

theorem toMat_injective : Function.Injective (toMat : G → Mat n) := isEmbedding_toMat.injective

private theorem tangent_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (x : R) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0 : ℝ)

theorem toMat_comm {a b : G} (h : a * b = b * a) : toMat a * toMat b = toMat b * toMat a := by
  rw [← toMat_mul, h, toMat_mul]

theorem hasDerivAt_exp_smul_zero (X : Mat n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := tangent_exp X

theorem exp_Ad (h : G) (X : Mat n) :
    NormedSpace.exp (Ad h X) = toMat h * NormedSpace.exp X * star (toMat h) :=
  NormedSpace.exp_units_conj
    (⟨toMat h, star (toMat h), toMat_mul_star h, star_mul_toMat h⟩ : (Mat n)ˣ) X

/-- The exponential is injective near zero. -/
theorem exists_injOn_exp : ∃ U ∈ 𝓝 (0 : Mat n), InjOn (NormedSpace.exp : Mat n → Mat n) U := by
  have he : HasStrictFDerivAt (NormedSpace.exp : Mat n → Mat n)
      (ContinuousLinearEquiv.refl ℝ (Mat n) : Mat n →L[ℝ] Mat n) 0 := hasStrictFDerivAt_exp_zero
  refine ⟨(he.toOpenPartialHomeomorph _).source,
    (he.toOpenPartialHomeomorph _).open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, ?_⟩
  exact (he.toOpenPartialHomeomorph _).injOn

/-- A matrix commuting with a one-parameter group commutes with its generator. -/
theorem commute_of_commute_exp {A X : Mat n}
    (h : ∀ s : ℝ, A * NormedSpace.exp (s • X) = NormedSpace.exp (s • X) * A) : A * X = X * A := by
  have h1 := (hasDerivAt_exp_smul_zero X).const_mul A
  have h2 := (hasDerivAt_exp_smul_zero X).mul_const A
  have h3 : (fun s : ℝ => A * NormedSpace.exp (s • X)) = fun s => NormedSpace.exp (s • X) * A :=
    funext h
  rw [h3] at h1
  exact h1.unique h2

/-- A subspace containing a one-parameter group contains its generator. -/
theorem mem_of_exp_mem {S : Submodule ℝ (Mat n)} {X : Mat n}
    (h : ∀ s : ℝ, NormedSpace.exp (s • X) ∈ S) : X ∈ S := by
  have hd := hasDerivAt_exp_smul_zero X
  refine S.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero ?_
  exact .of_forall fun t => S.smul_mem _ (S.sub_mem (h _) (h _))

theorem exp_add_of_mul_eq {X Y : Mat n} (h : X * Y = Y * X) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute h

theorem mem_fixAlg {h : G} {X : Mat n} : X ∈ fixAlg h ↔ X ∈ lieAlg G ∧ Ad h X = X := by
  simp [fixAlg, LinearMap.mem_ker, sub_eq_zero]

theorem Ad_eq_iff {h : G} {X : Mat n} : Ad h X = X ↔ toMat h * X = X * toMat h := by
  rw [Ad_apply]
  constructor
  · intro h1
    calc toMat h * X = toMat h * X * (star (toMat h) * toMat h) := by rw [star_mul_toMat, mul_one]
      _ = X * toMat h := by rw [← mul_assoc, h1]
  · intro h1
    rw [h1, mul_assoc, toMat_mul_star, mul_one]

/-- Entries of an analytic family of matrices are analytic, and conversely. -/
theorem analyticAt_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Mat n}
    {x : E} : AnalyticAt ℝ F x ↔ ∀ i j, AnalyticAt ℝ (fun y => F y i j) x := by
  constructor
  · intro h i j
    exact ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.analyticAt _).comp h
  · intro h
    have h1 : F = fun y => ∑ i, ∑ j, (Matrix.singleLinearMap (n := Fin n) (m := Fin n) ℝ i j :
        ℂ →ₗ[ℝ] Mat n).toContinuousLinearMap (F y i j) := by
      funext y
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F y)]
      rfl
    rw [h1]
    refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact ((Matrix.singleLinearMap (n := Fin n) (m := Fin n) ℝ i j :
        ℂ →ₗ[ℝ] Mat n).toContinuousLinearMap.analyticAt _).comp (h i j)

/-- Derivatives of families of matrices can be computed entry by entry. -/
theorem hasDerivAt_matrix_iff {F : ℝ → Mat n} {F' : Mat n} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s => F s i j) (F' i j) t := by
  constructor
  · intro h i j
    exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have h1 : ∀ A : Mat n, A = ∑ i, ∑ j, (Matrix.singleLinearMap (n := Fin n) (m := Fin n) ℝ i j :
        ℂ →ₗ[ℝ] Mat n).toContinuousLinearMap (A i j) := by
      intro A
      conv_lhs => rw [Matrix.matrix_eq_sum_single A]
      rfl
    rw [show F = fun y => ∑ i, ∑ j, (Matrix.singleLinearMap (n := Fin n) (m := Fin n) ℝ i j :
        ℂ →ₗ[ℝ] Mat n).toContinuousLinearMap (F y i j) from funext fun y => h1 _, h1 F']
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (Matrix.singleLinearMap (n := Fin n) (m := Fin n) ℝ i j :
        ℂ →ₗ[ℝ] Mat n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h i j)

end GoldmanDenseOrbits.Span
