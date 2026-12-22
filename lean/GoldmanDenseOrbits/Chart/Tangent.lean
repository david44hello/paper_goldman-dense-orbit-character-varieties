-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Chart.Exp
public import GoldmanDenseOrbits.Chart.Cocycle

/-!
# Tangent cocycles

The right logarithmic derivative of an analytic family of representations is a cocycle and depends
continuously on the parameter.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Chart

variable {n g m : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- An analytic family has analytic matrices. -/
theorem _root_.GoldmanDenseOrbits.IsAnalyticFamily.analyticAt {φ : (Fin m → ℝ) → Rep g G}
    {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) {t : Fin m → ℝ} (ht : t ∈ U) (s : Gen g) :
    AnalyticAt ℝ (fun t => toMat ((φ t).val s)) t :=
  analyticAt_iff_entries.mpr fun j k => h.2 s j k t ht

theorem _root_.GoldmanDenseOrbits.IsAnalyticFamily.analyticAt_ev {φ : (Fin m → ℝ) → Rep g G}
    {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) {t : Fin m → ℝ} (ht : t ∈ U) (x : SurfaceGroup g) :
    AnalyticAt ℝ (fun t => toMat ((φ t).ev x)) t :=
  Chart.analyticAt_ev (h.analyticAt ht) x

/-- The tangent cocycle through the derivative of the matrix-valued family. -/
theorem tangentCocycle_eq {φ : (Fin m → ℝ) → Rep g G} {t : Fin m → ℝ} {x : SurfaceGroup g}
    (h : DifferentiableAt ℝ (fun t => toMat ((φ t).ev x)) t) (i : Fin m) :
    tangentCocycle φ t i x =
      fderiv ℝ (fun t => toMat ((φ t).ev x)) t (Pi.single i 1) * star (toMat ((φ t).ev x)) := by
  rw [tangentCocycle]
  congr 1
  ext j k
  have h1 : HasFDerivAt (fun t => toMat ((φ t).ev x) j k)
      ((entryL j k).comp (fderiv ℝ (fun t => toMat ((φ t).ev x)) t)) t :=
    (entryL j k).hasFDerivAt.comp t h.hasFDerivAt
  rw [Matrix.of_apply, h1.fderiv]
  rfl

theorem hasDerivAt_line (t : Fin m → ℝ) (z : Fin m → ℝ) :
    HasDerivAt (fun u : ℝ => t + u • z) z 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add t
  rw [one_smul] at h
  exact h

/-- The derivative of a family at `t` in the direction `z`, along a line. -/
theorem hasDerivAt_along {f : (Fin m → ℝ) → Mat n} {t : Fin m → ℝ} (h : DifferentiableAt ℝ f t)
    (z : Fin m → ℝ) : HasDerivAt (fun u : ℝ => f (t + u • z)) (fderiv ℝ f t z) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f t) (t + (0 : ℝ) • z) := by
    rw [zero_smul, add_zero]; exact h.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (l := f) (f := fun u : ℝ => t + u • z) (0 : ℝ) h1
    (hasDerivAt_line t z)

/-- **Tangent cocycles are cocycles.** -/
theorem tangent_mem (hL : LieFacts G) {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) {t : Fin m → ℝ} (ht : t ∈ U) (i : Fin m) :
    tangentCocycle φ t i ∈ Z1 (φ t) := by
  have hd := fun x => (h.analyticAt_ev ht x).differentiableAt
  constructor
  · intro x
    rw [tangentCocycle_eq (hd x)]
    have h1 := hasDerivAt_mem_lieAlg (c := fun u : ℝ => (φ (t + u • Pi.single i 1)).ev x) (t := 0) hL
      (hasDerivAt_along (hd x) (Pi.single i 1))
    simpa using h1
  · intro x y
    rw [tangentCocycle_eq (hd x), tangentCocycle_eq (hd y), tangentCocycle_eq (hd (x * y))]
    have hx := hasDerivAt_along (hd x) (Pi.single i 1)
    have hy := hasDerivAt_along (hd y) (Pi.single i 1)
    have h1 := hx.mul hy
    have h2 : HasDerivAt (fun u : ℝ => toMat ((φ (t + u • Pi.single i 1)).ev x) *
        toMat ((φ (t + u • Pi.single i 1)).ev y))
        (fderiv ℝ (fun t => toMat ((φ t).ev (x * y))) t (Pi.single i 1)) 0 := by
      have h3 := hasDerivAt_along (hd (x * y)) (Pi.single i 1)
      simp only [ev_mul, toMat_mul] at h3 ⊢
      exact h3
    have h4 := h2.unique h1
    rw [zero_smul, add_zero] at h4
    rw [h4, ev_mul, toMat_mul, star_mul, Ad_apply, add_mul]
    congr 1
    · simp only [mul_assoc]
      rw [← mul_assoc (toMat ((φ t).ev y)) (star _), toMat_mul_star, one_mul]
    · simp only [mul_assoc]

/-- The derivative of the matrices of the generators, through the tangent cocycle. -/
theorem fderiv_val {φ : (Fin m → ℝ) → Rep g G} {t : Fin m → ℝ} (s : Gen g)
    (h : DifferentiableAt ℝ (fun t => toMat ((φ t).val s)) t) (i : Fin m) :
    fderiv ℝ (fun t => toMat ((φ t).val s)) t (Pi.single i 1) =
      tangentCocycle φ t i (PresentedGroup.of s) * toMat ((φ t).val s) := by
  have h1 : (fun t => toMat ((φ t).ev (PresentedGroup.of s))) = fun t => toMat ((φ t).val s) :=
    funext fun t => by rw [ev_of]
  have h2 : DifferentiableAt ℝ (fun t => toMat ((φ t).ev (PresentedGroup.of s))) t := by rwa [h1]
  rw [tangentCocycle_eq h2, h1, ev_of, mul_assoc, star_mul_toMat, mul_one]

/-- Tangent cocycles depend continuously on the parameter. -/
theorem continuousOn_tangentCocycle {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) (i : Fin m) (x : SurfaceGroup g) :
    ContinuousOn (fun t => tangentCocycle φ t i x) U := by
  have h1 : ContinuousOn (fun t => fderiv ℝ (fun t => toMat ((φ t).ev x)) t (Pi.single i 1) *
      star (toMat ((φ t).ev x))) U := by
    intro t ht
    have h2 := (h.analyticAt_ev ht x)
    have h3 : ContinuousAt (fun t => fderiv ℝ (fun t => toMat ((φ t).ev x)) t (Pi.single i 1)) t :=
      h2.fderiv.continuousAt.clm_apply continuousAt_const
    have h4 : ContinuousAt (fun t => star (toMat ((φ t).ev x))) t :=
      (starL n).continuous.continuousAt.comp h2.continuousAt
    exact (h3.mul h4).continuousWithinAt
  exact h1.congr fun t ht => tangentCocycle_eq (h.analyticAt_ev ht x).differentiableAt i

end GoldmanDenseOrbits.Chart
