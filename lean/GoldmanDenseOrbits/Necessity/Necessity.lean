-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Algebra
public import GoldmanDenseOrbits.Necessity.Motion

/-!
# Necessity of the four tests

Section 7: real Zariski density of the orbit implies the four tests, in a component that contains a
representation in general position passing them.
-/

@[expose] public noncomputable section

namespace GoldmanDenseOrbits

open Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- **Necessity.** -/
theorem necessity [NeZero g] (hL : LieFacts G) (hO : OmegaStmt g G) (hP : PolynomialFacts g G)
    (hnd : NondegenerateFact g G) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) : NecessityStmt g G := by
  have : CompactSpace G := compactSpace_of_isClosed hG
  intro Λ _ ρ σ hgood _ hab halg hmot hσ hZ
  have hcen := centralizerTest_of_dense hL hgood hσ hZ
  exact ⟨hcen, abelianTest_of_dense hP hab hσ hZ, algebraTest_of_dense hL hO hnd hgood halg hcen hσ hZ,
    motionTest_of_dense hmot hσ hZ⟩

end GoldmanDenseOrbits
