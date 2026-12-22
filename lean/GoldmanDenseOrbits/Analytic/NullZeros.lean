-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Zero sets of analytic functions are null

A real analytic function on a connected open subset of `ℝ^k` that is not identically zero vanishes only
on a set of Lebesgue measure zero. Around a point where it is not zero this follows on every ray from the
one-variable case.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace GoldmanDenseOrbits

variable {k : ℕ}

/-- On a ball around a point where the function is not zero. -/
theorem null_zeros_ball {f : (Fin k → ℝ) → ℝ} {y : Fin k → ℝ} {r : ℝ}
    (hf : AnalyticOnNhd ℝ f (ball y r)) (hy : f y ≠ 0) :
    volume (ball y r ∩ {x | f x = 0}) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : ball y r ∩ {x | f x = 0} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hx
      exact hy (by rwa [Subsingleton.elim y x])
    rw [h1, measure_empty]
  have : Nontrivial (Fin k → ℝ) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    infer_instance
  -- the set, moved to the origin
  let S : Set (Fin k → ℝ) := {x | y + x ∈ ball y r ∧ f (y + x) = 0}
  have hS : MeasurableSet S := by
    have h1 : S = (fun x => y + x) ⁻¹' (ball y r ∩ {x | f x = 0}) := rfl
    rw [h1]
    refine (measurable_const_add y) ?_
    have h2 : ball y r ∩ {x | f x = 0} = ball y r \ (ball y r ∩ f ⁻¹' {0}ᶜ) := by
      ext x; by_cases hx : x ∈ ball y r <;> simp [hx]
    rw [h2]
    exact isOpen_ball.measurableSet.diff
      (hf.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton).measurableSet
  suffices h : volume S = 0 by
    have h1 : ball y r ∩ {x | f x = 0} = (fun x => -y + x) ⁻¹' S := by
      ext x
      change x ∈ ball y r ∧ f x = 0 ↔ y + (-y + x) ∈ ball y r ∧ f (y + (-y + x)) = 0
      rw [add_neg_cancel_left]
    rw [h1, measure_preimage_add]
    exact h
  have h0 : (0 : Fin k → ℝ) ∉ S := fun h => hy (by simpa using h.2)
  -- polar coordinates
  have hpol := (volume : Measure (Fin k → ℝ)).measurePreserving_homeomorphUnitSphereProd
  let T : Set (sphere (0 : Fin k → ℝ) 1 × Ioi (0 : ℝ)) :=
    {p | (p.2 : ℝ) • (p.1 : Fin k → ℝ) ∈ S}
  have hT : MeasurableSet T := by
    have hcont : Continuous fun p : sphere (0 : Fin k → ℝ) 1 × Ioi (0 : ℝ) =>
        (p.2 : ℝ) • (p.1 : Fin k → ℝ) := by fun_prop
    exact hcont.measurable hS
  have hTnull : ((volume : Measure (Fin k → ℝ)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (Fin k → ℝ) - 1))) T = 0 := by
    rw [Measure.measure_prod_null hT]
    refine Eventually.of_forall fun v => ?_
    -- one ray
    let I : Set ℝ := {s | y + s • (v : Fin k → ℝ) ∈ ball y r}
    have hIopen : IsOpen I := isOpen_ball.preimage (by fun_prop)
    have hIconv : Convex ℝ I := by
      have h1 : I = (AffineMap.lineMap y (y + (v : Fin k → ℝ))) ⁻¹' ball y r := by
        ext s; simp [I, AffineMap.lineMap_apply, add_comm]
      rw [h1]
      exact (convex_ball y r).affine_preimage _
    have hg : AnalyticOnNhd ℝ (fun s : ℝ => f (y + s • (v : Fin k → ℝ))) I := by
      intro s hs
      exact (hf _ hs).comp_of_eq (by fun_prop) rfl
    have hnull : volume (I ∩ {s | f (y + s • (v : Fin k → ℝ)) = 0}) = 0 := by
      by_cases hr : 0 < r
      · have h0I : (0 : ℝ) ∈ I := by simp [I, hr]
        rcases hg.eqOn_zero_or_eventually_ne_zero_of_preconnected hIconv.isPreconnected with h1 | h1
        · exact absurd (by simpa using h1 h0I) hy
        · have h2 := ae_restrict_le_codiscreteWithin (μ := volume) hIopen.measurableSet h1
          rw [mem_ae_iff, Measure.restrict_apply' hIopen.measurableSet] at h2
          convert h2 using 2
          ext s; simp [and_comm]
      · have h1 : I = ∅ := by
          ext s; simp only [I, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rw [ball_eq_empty.mpr (not_lt.mp hr)]; exact fun h => h
        rw [h1, empty_inter, measure_empty]
    have hsec : Prod.mk v ⁻¹' T = Subtype.val ⁻¹' (I ∩ {s | f (y + s • (v : Fin k → ℝ)) = 0}) := rfl
    change _ = (0 : ENNReal)
    beta_reduce
    rw [hsec]
    refine (withDensity_absolutelyContinuous _ _) ?_
    rw [comap_subtype_coe_apply measurableSet_Ioi]
    exact measure_mono_null (image_preimage_subset _ _) hnull
  have h3 := hpol.measure_preimage hT.nullMeasurableSet
  rw [hTnull] at h3
  have h4 : S ⊆ Subtype.val '' ((homeomorphUnitSphereProd (Fin k → ℝ)) ⁻¹' T) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
    refine ⟨⟨x, hx0⟩, ?_, rfl⟩
    simp only [mem_preimage, T, mem_ofPred_eq, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0), one_smul]
  refine measure_mono_null h4 ?_
  rw [← comap_subtype_coe_apply (measurableSet_singleton _).compl]
  exact h3

/-- **Zero sets are null.** -/
theorem null_zeros_of_analytic {U : Set (Fin k → ℝ)} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : (Fin k → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U) {y : Fin k → ℝ} (hy : y ∈ U) (hfy : f y ≠ 0) :
    volume (U ∩ {x | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx.1
  -- a point near `x` where the function is not zero
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ ball x (r / 2), f z ≠ 0 := by
    by_contra! hcon
    apply hfy
    refine hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx.1 ?_ hy
    filter_upwards [ball_mem_nhds x (half_pos hr)] with w hw using hcon w hw
  have hsub : ball z (r / 2) ⊆ U := fun w hw => hball (by
    calc dist w x ≤ dist w z + dist z x := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hw hz
      _ = r := add_halves r)
  refine ⟨ball z (r / 2) ∩ {x | f x = 0}, ?_, null_zeros_ball (hf.mono hsub) hfz⟩
  rw [mem_nhdsWithin]
  exact ⟨ball z (r / 2), isOpen_ball, by rwa [mem_ball_comm], fun w hw => ⟨hw.1, hw.2.2⟩⟩

end GoldmanDenseOrbits
