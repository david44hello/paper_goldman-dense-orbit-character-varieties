-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

namespace GoldmanDenseOrbits

open NormedSpace Set Filter
open scoped Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- A differentiable curve through the identity in a closed monoid yields
the exponential of its initial velocity. A local logarithm exists by the
inverse function theorem. Its derivative at one is the identity, so taking
the nth power at parameter 1/n recovers the exponential in the limit. -/
private theorem exp_velocity (S : Submonoid R) (hs : IsClosed (S : Set R))
    {f : ℝ → R} {v : R} (hf : HasDerivAt f v 0) (hf0 : f 0 = 1)
    (hmem : ∀ t, f t ∈ S) : exp v ∈ S := by
  have he : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ R : R →L[ℝ] R) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp _ _
  have h0 : L (f 0) = 0 := by
    rw [hf0, ← exp_zero (𝔸 := R)]
    exact he.localInverse_apply_image
  have hL : HasFDerivAt L (1 : R →L[ℝ] R) (f 0) := by
    rw [hf0, ← exp_zero (𝔸 := R)]
    exact he.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ z in 𝓝 (f 0), exp (L z) = z := by
    rw [hf0, ← exp_zero (𝔸 := R)]
    exact he.eventually_right_inverse
  have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hd : HasDerivAt (fun t ↦ L (f t)) v 0 := hL.comp_hasDerivAt 0 hf
  have hlim := hd.tendsto_slope_zero.comp hseq
  simp only [Function.comp_def, inv_inv, zero_add, h0, sub_zero, Nat.cast_smul_eq_nsmul] at hlim
  apply hs.mem_of_tendsto hlim.exp
  filter_upwards [((hf.continuousAt.tendsto).comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually hinv] with n hn
  rw [exp_nsmul, show exp (L (f (n : ℝ)⁻¹)) = f (n : ℝ)⁻¹ from hn]
  exact S.pow_mem (hmem _) n

omit [NormedAlgebra ℚ R] in
private theorem tangent_exp (x : R) :
    HasDerivAt (fun s : ℝ ↦ exp (s • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0 : ℝ)

/-- Exponential directions are closed under addition by applying the
velocity lemma to the product of the two exponential curves. -/
private def directions (S : Submonoid R) (hs : IsClosed (S : Set R)) : Submodule ℝ R where
  carrier := {x | ∀ t : ℝ, exp (t • x) ∈ S}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro x y hx hy t
    have hd := (tangent_exp (t • x)).mul (tangent_exp (t • y))
    simp only [zero_smul, exp_zero, mul_one, one_mul, ← smul_add] at hd
    apply exp_velocity S hs hd (by simp)
    intro u
    simp only [Pi.mul_apply, smul_smul]
    exact S.mul_mem (hx _) (hy _)
  smul_mem' := by
    intro c x hx t
    rw [smul_smul]
    exact hx _

omit [NormedAlgebra ℝ R] in
private theorem conjugate_exp (x y : R) :
    exp (exp x * y * exp (-x)) = exp x * exp y * exp (-x) := by
  have hr : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]
  have hl : exp (-x) * exp x = 1 := by
    rw [← exp_add_of_commute (Commute.refl x).neg_left, neg_add_cancel, exp_zero]
  exact exp_units_conj (⟨exp x, exp (-x), hr, hl⟩ : Rˣ) y

/-- Differentiating conjugation inside the closed subspace of exponential
directions yields the commutator. -/
theorem exponential_lines [FiniteDimensional ℝ R] (S : Submonoid R)
    (hs : IsClosed (S : Set R)) :
    ∃ V : Submodule ℝ R, (∀ x, x ∈ V ↔ ∀ t : ℝ, exp (t • x) ∈ S) ∧
      ∀ x ∈ V, ∀ y ∈ V, x * y - y * x ∈ V := by
  let V := directions S hs
  refine ⟨V, fun _ ↦ Iff.rfl, ?_⟩
  intro x hx y hy
  let f := fun s : ℝ ↦ exp (s • x) * y * exp (s • (-x))
  have hf (s : ℝ) : f s ∈ V := by
    intro t
    unfold f
    rw [smul_neg, ← smul_mul_assoc, ← mul_smul_comm, conjugate_exp, ← neg_smul]
    exact S.mul_mem (S.mul_mem (hx _) (hy _)) (hx _)
  have hd : HasDerivAt f (x * y - y * x) 0 := by
    simpa only [zero_smul, exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg, f]
      using! ((tangent_exp x).mul_const y).mul (tangent_exp (-x))
  apply V.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero
  exact .of_forall fun t ↦ V.smul_mem _ (V.sub_mem (hf _) (hf _))

end GoldmanDenseOrbits
