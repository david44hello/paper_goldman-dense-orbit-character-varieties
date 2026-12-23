-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.Exponential
public import GoldmanDenseOrbits.Lie.Ideals

/-!
# The Lie algebra of a closed connected subgroup of the unitary group

The proposition `LieFactsStmt`: the exponential description of the Lie algebra, the closed subgroup
theorem, and the orthogonal decomposition into the centre and the simple ideals.
-/

public section

namespace GoldmanDenseOrbits

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem adjointFacts (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) : AdjointFacts G where
  ad_mem := Ad_mem_lieAlg hG
  skew _ hX := star_eq_neg hG hX
  bracket_mem _ hW _ hX _ hY := bracket_mem hG hW hX hY
  map_bracket T _ hT _ hX := map_bracket hG T hX hT
  fixed _ hX := Ad_eq_of_commute hG hconn hX

/-- Basic facts on closed connected subgroups of the unitary groups. -/
theorem lieFacts : LieFactsStmt := fun _ _ hG hconn =>
  have F := adjointFacts hG hconn
  { mem_iff := mem_lieAlg hG
    bracket := (lieAlg_facts hG).2
    ad_mem := Ad_mem_lieAlg hG
    exp_nhds := exp_nhds hG
    finite := finite_simpleIdeals F
    sup := centre_sup_simpleIdeals F
    orth := fun _ _ hW hW' hne => hW.orth F hW' hne
    orth_centre := fun _ hW => hW.orth_centre F
    commute := fun _ _ hW hW' hne => hW.commute F hW' hne
    scalar := fun _ hW T hTW hT => hW.scalar F T hTW hT }

end GoldmanDenseOrbits
