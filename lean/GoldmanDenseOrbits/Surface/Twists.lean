-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Surface.Model

/-!
# Mapping classes on words and characters
-/

@[expose] public section

open scoped commutatorElement

namespace GoldmanDenseOrbits

variable {g : ℕ}

/-- The value on a word, computed through the surface group. -/
theorem Rep.toSurfaceGroupHom_mk {G : Type*} [Group G] (a : Rep g G) (z : FreeGroup (Gen g)) :
    a.toSurfaceGroupHom (PresentedGroup.mk {relator g} z) = a.hom z := by
  have h2 : a.toSurfaceGroupHom.comp (PresentedGroup.mk {relator g}) = a.hom := by
    ext s
    exact (PresentedGroup.toGroup.of (rels := {relator g})
      (h := by rintro r rfl; exact a.rel)).trans (a.hom_of s).symm
  exact DFunLike.congr_fun h2 z

/-- Words that agree in the surface group have the same value under every representation. -/
theorem Rep.hom_eq_of_mk_eq {G : Type*} [Group G] (a : Rep g G) {x y : FreeGroup (Gen g)}
    (h : PresentedGroup.mk {relator g} x = PresentedGroup.mk {relator g} y) : a.hom x = a.hom y := by
  rw [← a.toSurfaceGroupHom_mk x, h, a.toSurfaceGroupHom_mk y]

/-- Under the generation theorem every mapping class acts on characters as a product of the
standard twists. -/
theorem LickorishGenerate.exists_smul_eq (h : LickorishGenerate g) (φ : mcg g) :
    ∃ ψ ∈ Subgroup.closure (lickorishTwists g), ∀ {G : Type*} [Group G] (x : CharSpace g G),
      φ • x = ψ • x := by
  obtain ⟨ψ, hψ, w, hw⟩ := h φ⁻¹
  refine ⟨ψ⁻¹, inv_mem hψ, fun {G} _ x => ?_⟩
  obtain ⟨a, rfl⟩ := CharSpace.mk_surjective x
  rw [CharSpace.smul_mk, CharSpace.smul_mk, CharSpace.mk_eq_mk]
  refine ⟨a.hom w, Rep.hom_injective ?_⟩
  ext s
  rw [Rep.hom_conj, Rep.hom_mcg, Rep.hom_mcg, inv_inv, a.hom_eq_of_mk_eq (hw _)]
  simp

end GoldmanDenseOrbits
