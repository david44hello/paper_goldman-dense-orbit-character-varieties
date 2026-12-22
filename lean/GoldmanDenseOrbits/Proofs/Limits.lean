-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

public section

open MeasureTheory Measure Filter Set ProbabilityTheory
open scoped BoundedContinuousFunction Topology ProbabilityTheory

namespace GoldmanDenseOrbits

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] {T : X → X}

omit [HasOuterApproxClosed X] in
/-- A weak limit of orbit averages is supported in every closed invariant
set containing the starting point. -/
theorem limit_stays [MeasurableSingletonClass X] [PerfectlyNormalSpace X]
    {x : X} {η : Measure X} [IsProbabilityMeasure η]
    (hw : Tendsto (fun n ↦ (empiricalMeasure T x n).toProbabilityMeasure)
      atTop (𝓝 η.toProbabilityMeasure))
    {S : Set X} (hc : IsClosed S) (hx : x ∈ S) (hT : MapsTo T S S) :
    ∀ᵐ y ∂η, y ∈ S := by
  obtain ⟨g, hg, hb⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance S hc
  let f : X →ᵇ ℝ := ⟨g, 1, fun u v ↦ Real.dist_le_of_mem_Icc_01 (hb u) (hb v)⟩
  have hz (n : ℕ) : (∫ y, f y ∂empiricalMeasure T x n) = 0 := by
    rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage, birkhoffSum]
    have hk (k : ℕ) : f (T^[k] x) = 0 := by
      have h := hT.iterate k hx
      rw [hg] at h
      exact h
    simp [hk]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f
  change Tendsto (fun n ↦ ∫ y, f y ∂empiricalMeasure T x n) atTop (𝓝 (∫ y, f y ∂η)) at ht
  simp_rw [hz] at ht
  have hi := (integral_eq_zero_iff_of_nonneg (f := ⇑f) (fun y ↦ (hb y).1)
    (f.integrable η)).mp (tendsto_nhds_unique ht tendsto_const_nhds)
  rw [hg]
  exact hi

variable [MeasurableSingletonClass X]

/-- A weak limit of empirical measures of a continuous map is invariant. -/
theorem limit_preserved {x : X} {η : Measure X} [IsProbabilityMeasure η]
    (hc : Continuous T)
    (hw : Tendsto (fun n ↦ (empiricalMeasure T x n).toProbabilityMeasure)
      atTop (𝓝 η.toProbabilityMeasure)) : MeasurePreserving T η η := by
  refine ⟨hc.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hc hw.mapClusterPt (g := f)
  apply tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder
  exact f.isBounded_range.subset (range_comp_subset_range _ _)

variable {ρ : Measure X} [IsFiniteMeasure ρ]

omit [HasOuterApproxClosed X] in
private theorem integral_orbit_average (hT : MeasurePreserving T ρ ρ)
    (f : X →ᵇ ℝ) (n : ℕ) :
    (∫ x, ∫ y, f y ∂empiricalMeasure T x n ∂ρ) = ∫ x, f x ∂ρ := by
  have hsum (k : ℕ) : (∫ x, f (T^[k] x) ∂ρ) = ∫ x, f x ∂ρ := by
    rw [← integral_map (hT.iterate k).measurable.aemeasurable
      f.continuous.aestronglyMeasurable, (hT.iterate k).map_eq]
  simp_rw [integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_apply_congr_ring NNReal ℝ, birkhoffAverage, birkhoffSum]
  rw [integral_smul, integral_finsetSum _ (f := fun k x ↦ f (T^[k] x)) (fun k _ ↦
    (hT.iterate k).integrable_comp_of_integrable (f.integrable ρ))]
  simp_rw [hsum, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]

/-- Bounded convergence applied to the empirical distributions proves
stationarity for every invariant finite measure, including restrictions. -/
theorem limit_stationary (hT : MeasurePreserving T ρ ρ)
    (K : Kernel X X) [IsMarkovKernel K]
    (hw : ∀ x, Tendsto (fun n ↦ (empiricalMeasure T x n).toProbabilityMeasure)
      atTop (𝓝 (K x).toProbabilityMeasure)) : K.Invariant ρ := by
  change K ∘ₘ ρ = ρ
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f.integrable _), Kernel.const_apply]
  let F := fun (n : ℕ) (x : X) ↦ ∫ y, f y ∂empiricalMeasure T x n
  have hm (n : ℕ) : AEStronglyMeasurable (F n) ρ := by
    apply Measurable.aestronglyMeasurable
    simp only [F, integral_empiricalMeasure_eq_birkhoffaverage,
      birkhoffAverage, birkhoffSum]
    exact measurable_const.smul (Finset.measurable_fun_sum _ fun k _ ↦
      f.continuous.measurable.comp (hT.iterate k).measurable)
  have ht : Tendsto (fun n ↦ ∫ x, F n x ∂ρ) atTop
      (𝓝 (∫ x, ∫ y, f y ∂K x ∂ρ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) hm (integrable_const _)
      (fun n ↦ ae_of_all _ fun x ↦ f.norm_integral_le_norm (empiricalMeasure T x n))
      (ae_of_all _ fun x ↦ ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hw x) f)
  simp only [F, integral_orbit_average hT] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end GoldmanDenseOrbits
