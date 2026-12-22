-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Algebra.MulAction

public section

open MeasureTheory Measure Filter Set ProbabilityTheory MulAction
open scoped Pointwise ProbabilityTheory

namespace GoldmanDenseOrbits

variable {G C X : Type*} [MeasurableSpace X]

/-- A stationary measure is invariant under a transformation if almost all of
its transition laws are invariant. -/
theorem preserves_of_stationary {ρ : Measure X} {T : X → X} (hT : Measurable T)
    {K : Kernel X X} (hs : K.Invariant ρ)
    (he : ∀ᵐ x ∂ρ, MeasurePreserving T (K x) (K x)) :
    MeasurePreserving T ρ ρ := by
  have h : K ∘ₘ ρ = ρ := hs
  refine ⟨hT, ?_⟩
  calc
    ρ.map T = (K ∘ₘ ρ).map T := by rw [h]
    _ = (K.map T) ∘ₘ ρ := Measure.map_comp ρ K hT
    _ = K ∘ₘ ρ := by
      apply Measure.comp_congr
      filter_upwards [he] with x hx
      rw [Kernel.map_apply _ hT, hx.map_eq]
    _ = ρ := h

section Ergodic

variable [Group G] [MulAction G X] [MeasurableConstSMul G X]
    {μ : Measure X} [IsFiniteMeasure μ] [ErgodicSMul G X μ]

/-- Passage from the full action to a subgroup containing prescribed powers
of a generating family. Each powered average must preserve finite measures
invariant by that power, and be invariant by the single generator almost
everywhere in the reference measure. The exponents can vary arbitrarily. -/
theorem ergodic_power_subgroup (Λ : Subgroup G) (t : C → G) (m : C → ℕ)
    (K : C → Kernel X X) (hgen : Subgroup.closure (range t) = ⊤)
    (hmem : ∀ c, t c ^ m c ∈ Λ)
    (hstat : ∀ c (ρ : Measure X), IsFiniteMeasure ρ →
      MeasurePreserving (fun y ↦ t c ^ m c • y) ρ ρ → (K c).Invariant ρ)
    (hone : ∀ c, ∀ᵐ x ∂μ, MeasurePreserving (t c • ·) (K c x) (K c x)) :
    ErgodicSMul Λ X μ := by
  have : SMulInvariantMeasure Λ X μ :=
    ⟨fun g _ hs ↦ (measurePreserving_smul (g : G) μ).measure_preimage hs.nullMeasurableSet⟩
  refine ⟨fun {s} hs hΛ ↦ ?_⟩
  apply aeconst_of_aestabilizer_eq_top (G := G) hs.nullMeasurableSet
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨c, rfl⟩
  have hp := (measurePreserving_smul (t c ^ m c) μ).restrict_preimage hs
  have hpow : (t c ^ m c • ·) ⁻¹' s =ᵐ[μ] s := hΛ ⟨_, hmem c⟩
  rw [restrict_congr_set hpow] at hp
  have h := preserves_of_stationary (measurable_const_smul (t c))
    (hstat c (μ.restrict s) inferInstance hp) (ae_restrict_of_ae (hone c))
  have hsub : s ≤ᵐ[μ] (t c • ·) ⁻¹' s := by
    apply (ae_restrict_iff' hs).mp
    exact h.quasiMeasurePreserving.ae (ae_restrict_mem hs)
  have he := ae_eq_of_ae_subset_of_measure_ge hsub
    ((measurePreserving_smul (t c) μ).measure_preimage hs.nullMeasurableSet).le
    hs.nullMeasurableSet (measure_ne_top _ _)
  rw [preimage_smul] at he
  exact inv_mem_iff.mp (mem_aestabilizer.mpr he.symm)

end Ergodic

/-- Kernels are composed in reverse list order, so the head acts last. -/
@[expose] noncomputable def wordKernel (K : C → Kernel X X) (w : List C) : Kernel X X :=
  w.foldr (fun c k ↦ K c ∘ₖ k) Kernel.id

theorem word_stationary (K : C → Kernel X X) (ρ : Measure X)
    (h : ∀ c, (K c).Invariant ρ) (w : List C) : (wordKernel K w).Invariant ρ := by
  induction w with
  | nil =>
    change ρ.bind (Kernel.id : Kernel X X) = ρ
    simp [show (⇑(Kernel.id : Kernel X X)) = Measure.dirac from funext Kernel.id_apply]
  | cons c w ih => exact (h c).comp ih

/-- Closure support propagates to every finite composition. -/
theorem word_orbit [TopologicalSpace X] [OpensMeasurableSpace X]
    (Γ : Type*) [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    (K : C → Kernel X X)
    (h : ∀ c x, ∀ᵐ y ∂K c x, y ∈ closure (orbit Γ x))
    (w : List C) (x : X) : ∀ᵐ y ∂wordKernel K w x, y ∈ closure (orbit Γ x) := by
  induction w with
  | nil =>
    rw [wordKernel, List.foldr_nil, Kernel.id_apply]
    exact (mem_ae_dirac_iff isClosed_closure.measurableSet).mpr (subset_closure (mem_orbit_self _))
  | cons c w ih =>
    rw [wordKernel, List.foldr_cons]
    apply Kernel.ae_comp_of_ae_ae isClosed_closure.measurableSet
    filter_upwards [ih] with y hy
    have hsub : orbit Γ y ⊆ closure (orbit Γ x) := by
      rintro _ ⟨g, rfl⟩
      exact (mapsTo_smul_orbit g x).closure (continuous_const_smul g) hy
    exact (h c y).mono fun _ hz ↦ closure_minimal hsub isClosed_closure hz

end GoldmanDenseOrbits
