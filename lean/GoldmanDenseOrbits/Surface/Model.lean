-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Statement.Defs

/-!
# Representations and characters: first properties
-/

@[expose] public section

open scoped commutatorElement

namespace GoldmanDenseOrbits

variable {g : ℕ} {G : Type*} [Group G]

namespace Rep

theorem conj_apply (h : G) (a : Rep g G) (s : Gen g) : (h • a).val s = h * a.val s * h⁻¹ := by
  rw [← hom_of, hom_conj, hom_of]

section Topology

variable [TopologicalSpace G]

theorem isEmbedding_val : Topology.IsEmbedding (val : Rep g G → Gen g → G) :=
  ⟨⟨rfl⟩, val_injective⟩

theorem continuous_apply (s : Gen g) : Continuous fun a : Rep g G => a.val s :=
  (_root_.continuous_apply s).comp isEmbedding_val.continuous

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Rep g G} :
    Continuous f ↔ ∀ s, Continuous fun x => (f x).val s := by
  rw [isEmbedding_val.continuous_iff, continuous_pi_iff]; rfl

variable [IsTopologicalGroup G]

/-- Substituting a tuple in a word is continuous. -/
theorem continuous_lift {S : Type*} (x : FreeGroup S) :
    Continuous fun a : S → G => FreeGroup.lift a x := by
  induction x using FreeGroup.induction_on with
  | one => simpa using continuous_const
  | of s => simpa using _root_.continuous_apply s
  | inv_of s h =>
    simp only [map_inv]
    exact h.inv
  | mul x y hx hy =>
    simp only [map_mul]
    exact hx.mul hy

theorem continuous_hom (x : FreeGroup (Gen g)) : Continuous fun a : Rep g G => a.hom x :=
  (continuous_lift x).comp isEmbedding_val.continuous

theorem isClosedEmbedding_val [T2Space G] :
    Topology.IsClosedEmbedding (val : Rep g G → Gen g → G) := by
  refine ⟨isEmbedding_val, ?_⟩
  have h : Set.range (val : Rep g G → Gen g → G) = {a | FreeGroup.lift a (relator g) = 1} :=
    Set.ext fun a => ⟨by rintro ⟨b, rfl⟩; exact b.rel, fun h => ⟨⟨a, h⟩, rfl⟩⟩
  rw [h]
  exact isClosed_eq (continuous_lift _) continuous_const

instance : ContinuousSMul G (Rep g G) where
  continuous_smul := by
    rw [continuous_iff]
    intro s
    simp_rw [conj_apply]
    exact (continuous_fst.mul ((continuous_apply s).comp continuous_snd)).mul continuous_fst.inv

instance : ContinuousConstSMul (mcg g) (Rep g G) where
  continuous_const_smul φ := by
    rw [continuous_iff]
    intro s
    simp_rw [← hom_of (φ • _), hom_mcg]
    exact continuous_hom _

instance [T2Space G] : T2Space (Rep g G) := isEmbedding_val.t2Space

instance [T2Space G] [CompactSpace G] : CompactSpace (Rep g G) := isClosedEmbedding_val.compactSpace

end Topology

end Rep

namespace CharSpace

theorem mk_eq_mk {a b : Rep g G} : mk a = mk b ↔ ∃ h : G, h • b = a := by
  change (Quotient.mk _ a = Quotient.mk _ b) ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply]; rfl

theorem mk_smul (h : G) (a : Rep g G) : mk (h • a) = mk a := mk_eq_mk.mpr ⟨h, rfl⟩

theorem smul_mk (φ : mcg g) (a : Rep g G) : φ • mk a = mk (φ • a) := rfl

section Topology

variable [TopologicalSpace G]

theorem continuous_mk : Continuous (mk : Rep g G → CharSpace g G) := continuous_quotient_mk'

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk : Rep g G → CharSpace g G) :=
  isQuotientMap_quotient_mk'

variable [IsTopologicalGroup G]

instance : ContinuousConstSMul (mcg g) (CharSpace g G) where
  continuous_const_smul φ := by
    rw [isQuotientMap_mk.continuous_iff]
    exact continuous_mk.comp (continuous_const_smul φ)

end Topology

end CharSpace

end GoldmanDenseOrbits
