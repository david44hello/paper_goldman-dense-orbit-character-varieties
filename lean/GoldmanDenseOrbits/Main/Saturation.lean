-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Assembly

/-!
# Inner automorphisms

Mapping classes that differ by an inner automorphism of the surface group act in the same way on
characters. So a group `Λ` may be enlarged by all mapping classes that act like one of its elements.
Orbits, invariant measures and ergodicity stay the same.
-/

@[expose] public section

open MeasureTheory Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- Mapping classes that differ by an inner automorphism act in the same way on characters. -/
theorem smul_eq_of_conj {φ φ₀ : mcg g} {w : FreeGroup (Gen g)}
    (h : ∀ x, PresentedGroup.mk {relator g} ((φ : MulAut (FreeGroup (Gen g))) x) =
      PresentedGroup.mk {relator g} (w * (φ₀ : MulAut (FreeGroup (Gen g))) x * w⁻¹))
    (x : CharSpace g G) : φ • x = φ₀ • x := by
  have key : ∀ y : CharSpace g G, φ⁻¹ • y = φ₀⁻¹ • y := by
    intro y
    obtain ⟨a, rfl⟩ := CharSpace.mk_surjective y
    rw [CharSpace.smul_mk, CharSpace.smul_mk, CharSpace.mk_eq_mk]
    refine ⟨a.hom w, Rep.hom_injective ?_⟩
    ext1 s
    rw [Rep.hom_conj, Rep.hom_mcg, Rep.hom_mcg, inv_inv, inv_inv, a.hom_eq_of_mk_eq (h _)]
    simp
  have h1 := key (φ • x)
  rw [inv_smul_smul] at h1
  exact (eq_inv_smul_iff.mp h1).symm

variable (G) in
/-- All mapping classes that act on characters like an element of `Λ`. -/
def saturate (Λ : Subgroup (mcg g)) : Subgroup (mcg g) where
  carrier := {φ | ∃ φ₀ ∈ Λ, ∀ x : CharSpace g G, φ • x = φ₀ • x}
  one_mem' := ⟨1, Λ.one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro φ ψ ⟨φ₀, hφ, h1⟩ ⟨ψ₀, hψ, h2⟩
    exact ⟨φ₀ * ψ₀, Λ.mul_mem hφ hψ, fun x => by rw [mul_smul, mul_smul, h2, h1]⟩
  inv_mem' := by
    rintro φ ⟨φ₀, hφ, h1⟩
    exact ⟨φ₀⁻¹, Λ.inv_mem hφ, fun x => inv_smul_eq_iff.mpr (by rw [h1, smul_inv_smul])⟩

variable {Λ : Subgroup (mcg g)}

theorem le_saturate : Λ ≤ saturate G Λ := fun φ hφ => ⟨φ, hφ, fun _ => rfl⟩

theorem ContainsTwistPowers.saturate [NeZero g] (h : ContainsTwistPowers Λ) :
    HasTwistPowers (saturate G Λ) := fun ψ => by
  obtain ⟨m, hm, φ, hφ, w, hw⟩ := h ψ
  exact ⟨m, hm, φ, hφ, smul_eq_of_conj hw⟩

theorem orbit_saturate (x : CharSpace g G) :
    MulAction.orbit (saturate G Λ) x = MulAction.orbit Λ x := by
  ext y
  constructor
  · rintro ⟨⟨φ, φ₀, hφ, h⟩, rfl⟩
    exact ⟨⟨φ₀, hφ⟩, (h x).symm⟩
  · rintro ⟨⟨φ, hφ⟩, rfl⟩
    exact ⟨⟨φ, le_saturate hφ⟩, rfl⟩

variable {μ : Measure (CharSpace g G)}

theorem invariant_saturate [h : SMulInvariantMeasure Λ (CharSpace g G) μ] :
    SMulInvariantMeasure (saturate G Λ) (CharSpace g G) μ := by
  refine ⟨?_⟩
  rintro ⟨φ, φ₀, hφ, h1⟩ s hs
  have h2 := h.measure_preimage_smul ⟨φ₀, hφ⟩ hs
  rw [← h2]
  congr 1
  ext y
  exact iff_of_eq (congrArg (· ∈ s) (h1 y))

theorem invariant_of_saturate [h : SMulInvariantMeasure (saturate G Λ) (CharSpace g G) μ] :
    SMulInvariantMeasure Λ (CharSpace g G) μ :=
  ⟨fun φ _ hs => h.measure_preimage_smul ⟨φ.1, le_saturate φ.2⟩ hs⟩

theorem ergodic_saturate [h : ErgodicSMul Λ (CharSpace g G) μ] :
    ErgodicSMul (saturate G Λ) (CharSpace g G) μ :=
  { invariant_saturate (Λ := Λ) with
    aeconst_of_forall_preimage_smul_ae_eq := fun {_} hs h1 =>
      h.aeconst_of_forall_preimage_smul_ae_eq hs fun φ => h1 ⟨φ.1, le_saturate φ.2⟩ }

end GoldmanDenseOrbits
