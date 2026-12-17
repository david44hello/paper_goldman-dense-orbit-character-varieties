-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Dynamics.Ergodic.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Algebra.MulAction

public section

open MeasureTheory Measure Filter Set TopologicalSpace ProbabilityTheory MulAction
open scoped ENNReal Topology Pointwise ProbabilityTheory

namespace GoldmanDenseOrbits

variable (Γ : Type*) {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

section Probability

variable [SMul Γ X] [MeasurableConstSMul Γ X]
    [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ]
    [IsProbabilityMeasure ν] [SMulInvariantMeasure Γ X ν]

include Γ in
/-- The density of an invariant probability absolutely continuous with respect to
an ergodic one is constant, even if no individual group element is ergodic. -/
theorem invariant_eq_of_ac (hac : ν ≪ μ) : ν = μ := by
  have hconst : ∃ c, ν.rnDeriv μ =ᵐ[μ] Function.const X c := by
    refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
    apply (eventuallyEmptyOrUniv_iff (s := ν.rnDeriv μ ⁻¹' U)).mp
    apply ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := Γ)
      (measurable_rnDeriv ν μ hU)
    intro g
    have he := (measurePreserving_smul g ν).rnDeriv_comp_aeEq (measurePreserving_smul g μ)
    filter_upwards [he] with x hx
    apply propext
    change ν.rnDeriv μ (g • x) ∈ U ↔ ν.rnDeriv μ x ∈ U
    rw [show ν.rnDeriv μ (g • x) = ν.rnDeriv μ x from hx]
  obtain ⟨c, hc⟩ := hconst
  have hscale : ν = c • μ := by
    ext s hs
    calc
      ν s = ∫⁻ x in s, ν.rnDeriv μ x ∂μ := (setLIntegral_rnDeriv hac _).symm
      _ = ∫⁻ _ in s, c ∂μ := lintegral_congr_ae (hc.filter_mono (ae_mono restrict_le_self))
      _ = (c • μ) s := by simp
  have hone : c = 1 := by
    have := congrArg (fun ρ : Measure X ↦ ρ univ) hscale
    simpa using this.symm
  simpa [hone] using hscale

/-- If every test-passing point escapes singularity for at least one member of
a countable family of stationary kernels, every invariant probability supported
on those points coincides with the reference probability. -/
theorem unique_of_smoothing {Word : Type*} [Countable Word]
    (K : Word → Kernel X X) (P : X → Prop)
    (stationary : ∀ (ρ : Measure X), IsFiniteMeasure ρ → SMulInvariantMeasure Γ X ρ →
      ∀ w, (K w).Invariant ρ)
    (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (good : ∀ᵐ x ∂ν, P x) : ν = μ := by
  apply invariant_eq_of_ac Γ
  apply (singularPart_eq_zero ν μ).mp
  by_contra hne
  let σ := ν.singularPart μ
  have : (ae σ).NeBot := ae_neBot.mpr hne
  have hinv : SMulInvariantMeasure Γ X σ := by
    refine ⟨fun g s hs ↦ ?_⟩
    exact ((measurePreserving_smul g ν).singularPart (measurePreserving_smul g μ)).measure_preimage
      hs.nullMeasurableSet
  obtain ⟨Z, hm, hμ, hσ⟩ := (ν.mutuallySingular_singularPart μ).symm
  have hstay : ∀ᵐ x ∂σ, ∀ w, ∀ᵐ z ∂K w x, z ∈ Z := by
    refine ae_all_iff.mpr fun w ↦ ?_
    apply Measure.ae_ae_of_ae_comp (κ := K w)
    have he : K w ∘ₘ σ = σ := stationary σ inferInstance hinv w
    rw [he]
    exact mem_ae_iff.mpr hσ
  have hP : ∀ᵐ x ∂σ, P x := good.filter_mono (ae_mono (singularPart_le ν μ))
  obtain ⟨x, hx, hw⟩ := (hP.and hstay).exists
  obtain ⟨w, hns⟩ := smooth x hx
  exact hns (MutuallySingular.symm ⟨Z, hm, hμ, mem_ae_iff.mp (hw w)⟩)

end Probability

section Orbits

variable [TopologicalSpace X] [BorelSpace X] [Group Γ]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [ErgodicSMul Γ X μ]

/-- The closure of an orbit carrying a measure with nonzero absolutely continuous
part has full measure. A full support reference measure makes the orbit dense. -/
theorem dense_of_orbit_smoothing (hfull : μ.support = univ) (x : X)
    (η : Measure X) (hη : ∀ᵐ y ∂η, y ∈ closure (orbit Γ x))
    (hns : ¬ (η ⟂ₘ μ)) : Dense (orbit Γ x) := by
  have h := aeconst_of_forall_smul_ae_eq Γ (μ := μ)
    (s := closure (orbit Γ x)) isClosed_closure.measurableSet.nullMeasurableSet
    (fun g ↦ by rw [← closure_smul, smul_orbit])
  rcases eventuallyEmptyOrUniv_iff.mp h with hall | hnone
  · intro y
    exact support_subset_of_isClosed isClosed_closure hall (hfull.symm ▸ mem_univ y)
  · exact False.elim (hns <| MutuallySingular.symm
      ⟨_, isClosed_closure.measurableSet, by simpa [ae_iff] using hnone, mem_ae_iff.mp hη⟩)

/-- Almost every orbit meets every open set of positive measure. -/
theorem ae_orbit_meets_open (U : Set X) (ho : IsOpen U) (hpos : 0 < μ U) :
    ∀ᵐ x ∂μ, (U ∩ orbit Γ x).Nonempty := by
  let S := {x | (U ∩ orbit Γ x).Nonempty}
  have hS : S = ⋃ g : Γ, (g • ·) ⁻¹' U := by
    ext x
    simp only [S, mem_ofPred_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨y, hy, g, rfl⟩
      exact ⟨g, hy⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, g, rfl⟩
  have hm : IsOpen S := hS ▸ isOpen_iUnion fun g ↦ ho.preimage (continuous_const_smul g)
  have hzero := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq
    (G := Γ) (μ := μ) hm.measurableSet (fun g ↦ by
      apply EventuallyEq.of_eq
      ext x
      simp only [S, mem_preimage, mem_ofPred_eq, orbit_smul])
  rcases eventuallyEmptyOrUniv_iff.mp hzero with hall | hnone
  · exact hall
  · have hz : μ S = 0 := by simpa [ae_iff] using hnone
    have hsub : U ⊆ S := fun y hy ↦ ⟨y, hy, mem_orbit_self _⟩
    exact False.elim (hpos.ne' (measure_mono_null hsub hz))

/-- A countable base suffices, with no countability restriction on the group. -/
theorem ae_support_subset_orbit_closure [SecondCountableTopology X] :
    ∀ᵐ x ∂μ, μ.support ⊆ closure (orbit Γ x) := by
  have hh : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis X, 0 < μ U → (U ∩ orbit Γ x).Nonempty := by
    refine (ae_ball_iff (countable_countableBasis X)).mpr fun U hU ↦ ?_
    by_cases hp : 0 < μ U
    · exact (ae_orbit_meets_open Γ U (isOpen_of_mem_countableBasis hU) hp).mono fun _ hx _ ↦ hx
    · exact ae_of_all _ fun _ h ↦ (hp h).elim
  filter_upwards [hh] with x hx
  intro y hy
  rw [(isBasis_countableBasis X).mem_closure_iff]
  exact fun U hU hyU ↦ hx U hU <| (mem_support_iff_forall y).mp hy U
    ((isOpen_of_mem_countableBasis hU).mem_nhds hyU)

/-- If every orbit on which all polynomial tests determine their values
throughout the space passes the criterion, any other ergodic probability is
supported in one proper zero set. The family of tests need not be countable. -/
theorem algebraic_support_alternative [SecondCountableTopology X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [ErgodicSMul Γ X ν]
    {Word Label : Type*} [Countable Word] (K : Word → Kernel X X) (P : X → Prop)
    (stationary : ∀ (ρ : Measure X), IsFiniteMeasure ρ → SMulInvariantMeasure Γ X ρ →
      ∀ w, (K w).Invariant ρ)
    (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hc : ∀ i, Continuous (p i))
    (necessity : ∀ x, (∀ i, (∀ y ∈ orbit Γ x, p i y = 0) → ∀ z, p i z = 0) → P x)
    (hne : ν ≠ μ) :
    ∃ i, (∀ y ∈ ν.support, p i y = 0) ∧ ∃ z, p i z ≠ 0 := by
  by_contra! h
  apply hne
  apply unique_of_smoothing Γ K P stationary smooth
  filter_upwards [ae_support_subset_orbit_closure Γ (μ := ν)] with x hx
  refine necessity x fun i horbit ↦ h i fun y hy ↦ ?_
  exact closure_minimal (t := {z | p i z = 0}) (fun z hz ↦ horbit z hz)
    (isClosed_eq (hc i) continuous_const) (hx hy)

end Orbits

end GoldmanDenseOrbits
