-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Proofs.Measure
public import GoldmanDenseOrbits.Proofs.Averages
public import GoldmanDenseOrbits.Proofs.Limits
public import Mathlib.Topology.GDelta.MetrizableSpace

public section

open MeasureTheory Measure Filter Set ProbabilityTheory MulAction TopologicalSpace
open scoped Topology ProbabilityTheory

namespace GoldmanDenseOrbits

variable {G X C : Type*} [Group G] [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {μ : Measure X} [IsProbabilityMeasure μ] [ErgodicSMul G X μ]

/-- Transfer from full-group ergodicity to the powered subgroup, directly
from agreement of the weak orbit averages on a conull set for each generator. -/
theorem ergodic_of_common_limits (Λ : Subgroup G) (t : C → G) (m : C → ℕ)
    (K : C → Kernel X X) [∀ c, IsMarkovKernel (K c)]
    (hgen : Subgroup.closure (range t) = ⊤) (hmem : ∀ c, t c ^ m c ∈ Λ)
    (hw : ∀ c x, Tendsto
      (fun n ↦ (empiricalMeasure (t c ^ m c • ·) x n).toProbabilityMeasure)
      atTop (𝓝 (K c x).toProbabilityMeasure))
    (hu : ∀ c, ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ (empiricalMeasure (t c • ·) x n).toProbabilityMeasure)
      atTop (𝓝 (K c x).toProbabilityMeasure)) :
    ErgodicSMul Λ X μ := by
  apply ergodic_power_subgroup Λ t m K hgen hmem
  · intro c ρ _ hρ
    exact limit_stationary hρ (K c) (hw c)
  · intro c
    filter_upwards [hu c] with x hx
    exact limit_preserved (continuous_const_smul _) hx

/-- Joint topological and measure-theoretic reduction. The test family and its
obstructions are supplied separately from the smoothing property. A failing
point must lie in an invariant exceptional set on which some nontrivial test
function vanishes. The functions may, for instance, be coordinate polynomials. -/
theorem dynamics_from_twist_averages [SecondCountableTopology X] [Countable C]
    (Λ : Subgroup G) (t : C → G) (m : C → ℕ)
    (K : C → Kernel X X) [∀ c, IsMarkovKernel (K c)]
    (hfull : μ.support = univ)
    (hgen : Subgroup.closure (range t) = ⊤) (hmem : ∀ c, t c ^ m c ∈ Λ)
    (hw : ∀ c x, Tendsto
      (fun n ↦ (empiricalMeasure (t c ^ m c • ·) x n).toProbabilityMeasure)
      atTop (𝓝 (K c x).toProbabilityMeasure))
    (hu : ∀ c, ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ (empiricalMeasure (t c • ·) x n).toProbabilityMeasure)
      atTop (𝓝 (K c x).toProbabilityMeasure))
    {Label : Type*} (p : Label → X → ℝ) (hc : ∀ i, Continuous (p i)) (P : X → Prop)
    (bad : ∀ x, ¬ P x → ∃ S : Set X, x ∈ S ∧ (∀ g : G, MapsTo (g • ·) S S) ∧
      ∃ i, (∀ y ∈ S, p i y = 0) ∧ ∃ z, p i z ≠ 0)
    (smooth : ∀ x, P x → ∃ w : List C,
      ¬ ((w.foldr (fun c k ↦ K c ∘ₖ k) Kernel.id) x ⟂ₘ μ)) :
    ErgodicSMul Λ X μ ∧
    (∀ x, (Dense (orbit Λ x) ↔ ∀ i, (∀ y ∈ orbit Λ x, p i y = 0) → ∀ z, p i z = 0) ∧
      (Dense (orbit Λ x) ↔ P x)) ∧
    (∀ᵐ x ∂μ, Dense (orbit Λ x)) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure Λ X ν →
      (∀ᵐ x ∂ν, Dense (orbit Λ x)) → ν = μ) ∧
    (∀ ν : Measure X, IsProbabilityMeasure ν → ErgodicSMul Λ X ν → ν ≠ μ →
      ∃ i, (∀ y ∈ ν.support, p i y = 0) ∧ ∃ z, p i z ≠ 0) := by
  have : ContinuousConstSMul Λ X := ⟨fun g ↦ continuous_const_smul (g : G)⟩
  have herg : ErgodicSMul Λ X μ := ergodic_of_common_limits Λ t m K hgen hmem hw hu
  change ∀ x, P x → ∃ w : List C, ¬ (wordKernel K w x ⟂ₘ μ) at smooth
  have hstat : ∀ (ρ : Measure X), IsFiniteMeasure ρ → SMulInvariantMeasure Λ X ρ →
      ∀ w, (wordKernel K w).Invariant ρ := by
    intro ρ _ _
    apply word_stationary
    intro c
    exact limit_stationary (measurePreserving_smul (⟨_, hmem c⟩ : Λ) ρ) (K c) (hw c)
  have hstay (c : C) (x : X) : ∀ᵐ y ∂K c x, y ∈ closure (orbit Λ x) := by
    apply limit_stays (hw c x) isClosed_closure (subset_closure (mem_orbit_self _))
    exact (mapsTo_smul_orbit (⟨_, hmem c⟩ : Λ) x).closure (continuous_const_smul _)
  have hd (x : X) (hx : Dense (orbit Λ x)) (i : Label)
      (hi : ∀ y ∈ orbit Λ x, p i y = 0) (z : X) : p i z = 0 :=
    closure_minimal (t := {y | p i y = 0}) (fun y hy ↦ hi y hy)
      (isClosed_eq (hc i) continuous_const) (hx z)
  have hp (x : X) (hx : ∀ i, (∀ y ∈ orbit Λ x, p i y = 0) → ∀ z, p i z = 0) : P x := by
    by_contra h
    obtain ⟨S, hS, hg, i, hi, z, hz⟩ := bad x h
    apply hz
    apply hx i _ z
    rintro _ ⟨g, rfl⟩
    exact hi _ (hg g hS)
  have hf (x : X) (hx : P x) : Dense (orbit Λ x) := by
    obtain ⟨w, hns⟩ := smooth x hx
    exact dense_of_orbit_smoothing Λ hfull x _ (word_orbit Λ K hstay w x) hns
  refine ⟨herg, fun x ↦ ⟨⟨hd x, hf x ∘ hp x⟩, ⟨hp x ∘ hd x, hf x⟩⟩, ?_, ?_, ?_⟩
  · filter_upwards [ae_support_subset_orbit_closure Λ (μ := μ)] with x hx
    intro y
    exact hx (hfull.symm ▸ mem_univ y)
  · intro ν _ _ hν
    exact unique_of_smoothing Λ (wordKernel K) P hstat smooth (hν.mono fun x hx ↦ hp x (hd x hx))
  · intro ν _ _ hne
    exact algebraic_support_alternative Λ (wordKernel K) P hstat smooth p hc hp hne

end GoldmanDenseOrbits
