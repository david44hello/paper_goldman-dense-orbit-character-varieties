-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Saturation
public import GoldmanDenseOrbits.Chart.Components
public import GoldmanDenseOrbits.Lie.Basic
public import GoldmanDenseOrbits.Cohomology.Omega
public import GoldmanDenseOrbits.Average.Kernel
public import GoldmanDenseOrbits.Average.Positive
public import GoldmanDenseOrbits.Chart.Facts
public import GoldmanDenseOrbits.Lie.Generic
public import GoldmanDenseOrbits.Lie.Pair
public import GoldmanDenseOrbits.Span.TwistSpan
public import GoldmanDenseOrbits.Algebra.Maximal
public import GoldmanDenseOrbits.Necessity.Necessity
public import GoldmanDenseOrbits.Necessity.Regular

/-!
# Theorems 1.1 and 1.2

Each proposition of `Main/Plan.lean` is proved in a module of its own. Together they reduce the two
theorems to the cited results, which are the visible hypotheses.
-/

@[expose] public section

open MeasureTheory Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [NeZero g]

/-- The facts used in the final deductions follow from the cited results. -/
theorem finalFacts (hg : 2 ≤ g) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G)
    (hgen : LickorishGenerate g) (hcomp : ComponentsFact g G) (htop : TopStratumFact g G)
    (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G)) (hν : IsSymplecticVolume ν)
    (hfin : FiniteVolumeFact g G ν) (herg : ErgodicFact g G ν) : FinalFacts g G ν :=
  have hL : LieFacts G := lieFacts n G hG hconn
  have hC : ComponentFacts g G := componentFacts hg hcomp
  have hO : OmegaStmt g G := omegaStmt hG
  have hCh : ChartFacts g G := chartFacts hL hO hG hnd
  have hP : PolynomialFacts g G := polynomialFacts hG
  have hgp : GoodPairStmt G := goodPair hL (generic hL hG hconn) hG hconn
  { two_le := hg
    lie := hL
    adjoint := adjointFacts hG hconn
    goodPair := hgp
    components := hC
    volume := volumeFacts hL hG hconn hg hgp hC hCh hO htop hnd ν hν hfin
    ergodic := herg
    generate := hgen
    twistSpan := twistSpan hL hO hCh hP hgen hnd hG
    maxAlgebra := maxAlgebra hG hL hO hgen hnd
    necessity := necessity hL hO hP hnd hG hconn
    kernels := kernels hG
    positive := positive hG hconn hL hO hCh hnd hν }

/-- **Theorem 1.1.** Let `g ≥ 2`, let `G` be closed and connected, and assume the cited results.
Let `Λ` contain, up to inner automorphisms, a positive power of every twist about a
nonseparating simple closed curve. For every representation `ρ`, with `X` the component of its character,
the following are equivalent: the orbit of the character under `Λ` is dense in `X`; it is real Zariski
dense in `X`; the four tests hold at `ρ`. -/
theorem thm_1_1 (hg : 2 ≤ g) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G)
    -- cited results
    (hgen : LickorishGenerate g) (hcomp : ComponentsFact g G) (htop : TopStratumFact g G)
    (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G)) (hν : IsSymplecticVolume ν)
    (hfin : FiniteVolumeFact g G ν) (herg : ErgodicFact g G ν)
    -- the data of the theorem
    (Λ : Subgroup (mcg g)) (hΛ : ContainsTwistPowers Λ) (ρ : Rep g G) :
    let X := connectedComponent (CharSpace.mk ρ)
    let orbit := MulAction.orbit Λ (CharSpace.mk ρ)
    List.TFAE [X ⊆ closure orbit, ZariskiDenseIn orbit X,
      CentralizerTest ρ ∧ AbelianTest ρ ∧ AlgebraTest ρ ∧ MotionTest ρ] := by
  have h := criterion (finalFacts hg hG hconn hgen hcomp htop hnd ν hν hfin herg) (saturate G Λ)
    hΛ.saturate ρ
  rw [orbit_saturate] at h
  exact h

/-- **Theorem 1.2.** Let `g ≥ 2`, let `G` be closed and connected, and assume the cited results.
Let `Λ` contain, up to inner automorphisms, a positive power of every twist about a
nonseparating simple closed curve. Let `X` be a component and `μ` the symplectic volume on `X`, normalized
to mass one. Then `μ` is a `Λ`-invariant probability giving full mass to the characters whose orbit is dense in `X`,
and it is the only one. Every ergodic `Λ`-invariant probability on `X` different from `μ` is supported in
the zero set of an invariant polynomial that does not vanish on all of `X`. -/
theorem thm_1_2 (hg : 2 ≤ g) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G)
    -- cited results
    (hgen : LickorishGenerate g) (hcomp : ComponentsFact g G) (htop : TopStratumFact g G)
    (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G)) (hν : IsSymplecticVolume ν)
    (hfin : FiniteVolumeFact g G ν) (herg : ErgodicFact g G ν)
    -- the data of the theorem
    (Λ : Subgroup (mcg g)) (hΛ : ContainsTwistPowers Λ) (ρ₀ : Rep g G) :
    let X := connectedComponent (CharSpace.mk ρ₀)
    let μ := (ν X)⁻¹ • ν.restrict X
    let good : Set (CharSpace g G) := {x | X ⊆ closure (MulAction.orbit Λ x)}
    (IsProbabilityMeasure μ ∧ SMulInvariantMeasure Λ (CharSpace g G) μ ∧ ∀ᵐ x ∂μ, x ∈ good) ∧
    (∀ μ' : Measure (CharSpace g G), IsProbabilityMeasure μ' → μ' Xᶜ = 0 →
      SMulInvariantMeasure Λ (CharSpace g G) μ' → (∀ᵐ x ∂μ', x ∈ good) → μ' = μ) ∧
    (∀ μ' : Measure (CharSpace g G), IsProbabilityMeasure μ' → μ' Xᶜ = 0 →
      ErgodicSMul Λ (CharSpace g G) μ' → μ' ≠ μ →
        ∃ p, IsInvariantPoly (g := g) G p ∧ μ' (zeroSet p)ᶜ = 0 ∧ ¬ X ⊆ zeroSet p) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := measures
    (finalFacts hg hG hconn hgen hcomp htop hnd ν hν hfin herg) (saturate G Λ) hΛ.saturate
    (CharSpace.mk ρ₀)
  simp only [orbit_saturate] at h3 h4
  exact ⟨⟨h1, invariant_of_saturate (h := h2), h3⟩, fun μ' h6 h7 _ => h4 μ' h6 h7 invariant_saturate,
    fun μ' h6 h7 _ => h5 μ' h6 h7 ergodic_saturate⟩

end GoldmanDenseOrbits
