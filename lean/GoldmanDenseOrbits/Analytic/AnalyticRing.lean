-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The ring of real analytic functions on an open connected set

For an open connected `U` in `ℝ^k` the analytic functions on `U` form a domain with the partial
derivatives as derivations.
-/

@[expose] public section

namespace GoldmanDenseOrbits

section AnalyticRing
open Set Filter Topology


variable {k : ℕ}

/-- Extension of a function on `U` by zero. -/
noncomputable def extZero (U : Set (Fin k → ℝ)) (g : U → ℝ) : (Fin k → ℝ) → ℝ :=
  Function.extend Subtype.val g 0

theorem extZero_apply {U : Set (Fin k → ℝ)} (g : U → ℝ) (x : U) : extZero U g x = g x :=
  Subtype.val_injective.extend_apply g 0 x

theorem extZero_of_mem {U : Set (Fin k → ℝ)} (g : U → ℝ) {y : Fin k → ℝ} (hy : y ∈ U) :
    extZero U g y = g ⟨y, hy⟩ :=
  extZero_apply g ⟨y, hy⟩

/-- The analytic functions on `U`, as a subalgebra of all functions on `U`. -/
noncomputable def analyticRing (U : Set (Fin k → ℝ)) (hU : IsOpen U) : Subalgebra ℝ (U → ℝ) where
  carrier := {g | AnalyticOnNhd ℝ (extZero U g) U}
  mul_mem' := by
    intro a b ha hb x hx
    refine ((ha x hx).mul (hb x hx)).congr ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [extZero_of_mem _ hy]
  add_mem' := by
    intro a b ha hb x hx
    refine ((ha x hx).add (hb x hx)).congr ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [extZero_of_mem _ hy]
  algebraMap_mem' := by
    intro r x hx
    refine (analyticAt_const (v := r)).congr ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [extZero_of_mem _ hy]
    rfl

section
variable {U : Set (Fin k → ℝ)} {hU : IsOpen U}

/-- The restriction of an analytic function to `U`, as an element of the ring. -/
noncomputable def toAnalyticRing (hU : IsOpen U) (F : (Fin k → ℝ) → ℝ) (hF : AnalyticOnNhd ℝ F U) :
    analyticRing U hU :=
  ⟨fun x => F x, fun x hx => (hF x hx).congr (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (extZero_of_mem (fun x : U => F x) hy).symm)⟩

@[simp] theorem toAnalyticRing_apply (F : (Fin k → ℝ) → ℝ) (hF : AnalyticOnNhd ℝ F U) (x : U) :
    (toAnalyticRing hU F hF : U → ℝ) x = F x := rfl

/-- On a connected open set the analytic functions form a domain. -/
theorem isDomain_analyticRing (hc : IsConnected U) : IsDomain (analyticRing U hU) := by
  have : Nonempty U := hc.nonempty.to_subtype
  have : Nontrivial (analyticRing U hU) := ⟨0, 1, fun h => by
    have := congrFun (congrArg Subtype.val h) (Classical.arbitrary U)
    simp at this⟩
  have : NoZeroDivisors (analyticRing U hU) := ⟨by
    intro a b hab
    by_contra hcon
    push Not at hcon
    obtain ⟨ha, hb⟩ := hcon
    obtain ⟨x, hx⟩ : ∃ x : U, (a : U → ℝ) x ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (Subtype.ext (funext h))
    apply hb
    have hcont : ContinuousAt (extZero U a) x := (a.2 x x.2).continuousAt
    have hne : ∀ᶠ y in 𝓝 (x : Fin k → ℝ), extZero U a y ≠ 0 :=
      hcont.eventually_ne (by rw [extZero_apply]; exact hx)
    have hzero : extZero U b =ᶠ[𝓝 (x : Fin k → ℝ)] 0 := by
      filter_upwards [hne, hU.mem_nhds x.2] with y hy hyU
      have h1 := congrFun (congrArg Subtype.val hab) (⟨y, hyU⟩ : U)
      have h2 : (a : U → ℝ) ⟨y, hyU⟩ * (b : U → ℝ) ⟨y, hyU⟩ = 0 := h1
      rw [← extZero_of_mem (a : U → ℝ) hyU, ← extZero_of_mem (b : U → ℝ) hyU] at h2
      exact (mul_eq_zero.mp h2).resolve_left hy
    have h3 := b.2.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.isPreconnected x.2 hzero
    refine Subtype.ext (funext fun y => ?_)
    rw [← extZero_apply (b : U → ℝ) y]
    exact h3 y.2⟩
  exact NoZeroDivisors.to_isDomain _

/-- The partial derivative in direction `l`. -/
noncomputable def partialD (hU : IsOpen U) (l : Fin k) :
    Derivation ℝ (analyticRing U hU) (analyticRing U hU) :=
  Derivation.mk'
    { toFun := fun a => toAnalyticRing hU (fun x => fderiv ℝ (extZero U a) x (Pi.single l 1))
        fun x hx => (((ContinuousLinearMap.apply ℝ ℝ (Pi.single l 1 : Fin k → ℝ)).analyticAt
          (fderiv ℝ (extZero U a) x)).comp (a.2.fderiv x hx) :)
      map_add' := by
        intro a b
        refine Subtype.ext (funext fun x => ?_)
        have h1 : extZero U ((a + b : analyticRing U hU) : U → ℝ) =ᶠ[𝓝 (x : Fin k → ℝ)]
            extZero U a + extZero U b := by
          filter_upwards [hU.mem_nhds x.2] with y hy
          simp [extZero_of_mem _ hy]
        change fderiv ℝ (extZero U ((a + b : analyticRing U hU) : U → ℝ)) x _ =
          fderiv ℝ (extZero U a) x _ + fderiv ℝ (extZero U b) x _
        rw [h1.fderiv_eq, fderiv_add (a.2 x x.2).differentiableAt (b.2 x x.2).differentiableAt]
        rfl
      map_smul' := by
        intro r a
        refine Subtype.ext (funext fun x => ?_)
        have h1 : extZero U ((r • a : analyticRing U hU) : U → ℝ) =ᶠ[𝓝 (x : Fin k → ℝ)]
            r • extZero U a := by
          filter_upwards [hU.mem_nhds x.2] with y hy
          simp [extZero_of_mem _ hy]
        change fderiv ℝ (extZero U ((r • a : analyticRing U hU) : U → ℝ)) x _ =
          r * fderiv ℝ (extZero U a) x _
        rw [h1.fderiv_eq, fderiv_const_smul (a.2 x x.2).differentiableAt]
        rfl }
    (by
      intro a b
      refine Subtype.ext (funext fun x => ?_)
      have h1 : extZero U ((a * b : analyticRing U hU) : U → ℝ) =ᶠ[𝓝 (x : Fin k → ℝ)]
          extZero U a * extZero U b := by
        filter_upwards [hU.mem_nhds x.2] with y hy
        simp [extZero_of_mem _ hy]
      change fderiv ℝ (extZero U ((a * b : analyticRing U hU) : U → ℝ)) x _ =
        (a : U → ℝ) x * fderiv ℝ (extZero U b) x _ + (b : U → ℝ) x * fderiv ℝ (extZero U a) x _
      rw [h1.fderiv_eq, fderiv_mul (a.2 x x.2).differentiableAt (b.2 x x.2).differentiableAt]
      simp [extZero_apply])

theorem partialD_toAnalyticRing (l : Fin k) (F : (Fin k → ℝ) → ℝ) (hF : AnalyticOnNhd ℝ F U) (x : U) :
    (partialD hU l (toAnalyticRing hU F hF) : U → ℝ) x = fderiv ℝ F x (Pi.single l 1) := by
  change fderiv ℝ (extZero U (toAnalyticRing hU F hF)) x _ = _
  have h1 : extZero U (toAnalyticRing hU F hF) =ᶠ[𝓝 (x : Fin k → ℝ)] F := by
    filter_upwards [hU.mem_nhds x.2] with y hy
    exact extZero_of_mem _ hy
  rw [h1.fderiv_eq]

end


end AnalyticRing

end GoldmanDenseOrbits
