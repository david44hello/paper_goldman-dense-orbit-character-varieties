-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import GoldmanDenseOrbits.Proofs.Measure

public section

namespace GoldmanDenseOrbits

open MeasureTheory Measure Set ProbabilityTheory MulAction

theorem dense_test {X Label : Type*} [TopologicalSpace X]
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i)) {S : Set X} (hd : Dense S) :
    RealZariskiDense p S :=
  fun i hi z ↦ closure_minimal (t := {y | p i y = 0}) (fun y hy ↦ hi y hy)
    (isClosed_eq (hp i) continuous_const) (hd z)

theorem thm11_deduction_proved {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction Λ X] [ContinuousConstSMul Λ X]
    [MeasurableConstSMul Λ X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ] (hfull : μ.support = univ)
    (K : Word → Kernel X X) (hK : ∀ w x, ∀ᵐ y ∂(K w x), y ∈ closure (orbit Λ x))
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x) (x : X) :
    (Dense (orbit Λ x) ↔ RealZariskiDense p (orbit Λ x)) ∧
      (RealZariskiDense p (orbit Λ x) ↔ P x) := by
  have suffices_test (hx : P x) : Dense (orbit Λ x) := by
    obtain ⟨w, hns⟩ := smooth x hx
    exact dense_of_orbit_smoothing Λ hfull x (K w x) (hK w x) hns
  exact ⟨⟨dense_test p hp, suffices_test ∘ necessity x⟩,
    ⟨necessity x, dense_test p hp ∘ suffices_test⟩⟩

theorem thm12_unique_deduction_proved {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction Λ X]
    [ContinuousConstSMul Λ X] [MeasurableConstSMul Λ X] [Countable Word]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ] (hfull : μ.support = univ)
    (K : Word → Kernel X X)
    (stationary : ∀ ρ : Measure X, IsFiniteMeasure ρ → SMulInvariantMeasure Λ X ρ →
      ∀ w, (K w).Invariant ρ)
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x) :
    (∀ᵐ x ∂μ, Dense (orbit Λ x)) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure Λ X ν →
        (∀ᵐ x ∂ν, Dense (orbit Λ x)) → ν = μ := by
  constructor
  · filter_upwards [ae_support_subset_orbit_closure Λ (μ := μ)] with x hx
    intro y
    exact hx (hfull.symm ▸ mem_univ y)
  · intro ν _ _ hν
    exact unique_of_smoothing Λ K P stationary smooth
      (hν.mono fun x hx ↦ necessity x (dense_test p hp hx))

theorem thm12_dichotomy_deduction_proved {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction Λ X]
    [ContinuousConstSMul Λ X] [MeasurableConstSMul Λ X] [Countable Word]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ]
    (K : Word → Kernel X X)
    (stationary : ∀ ρ : Measure X, IsFiniteMeasure ρ → SMulInvariantMeasure Λ X ρ →
      ∀ w, (K w).Invariant ρ)
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x)
    (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul Λ X ν] (hne : ν ≠ μ) :
    ∃ i, (∀ y ∈ ν.support, p i y = 0) ∧ ∃ z, p i z ≠ 0 := by
  exact algebraic_support_alternative Λ K P stationary smooth p hp necessity hne

end GoldmanDenseOrbits
