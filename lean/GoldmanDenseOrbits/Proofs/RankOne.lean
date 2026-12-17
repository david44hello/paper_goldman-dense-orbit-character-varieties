-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace GoldmanDenseOrbits
open Module Set

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (W : Set V)

/-- A product along a path links the end vectors. The scalar introduced
by each edge is nonzero and can be removed immediately. -/
private theorem rankOne_path {a b : V} (ha : a ∈ W)
    (hpath : Relation.ReflTransGen (fun u v ↦ u ∈ W ∧ v ∈ W ∧ ω u v ≠ 0) a b) :
    (ω b).smulRight a ∈ Algebra.adjoin ℝ (rankOneOp ω '' W) := by
  let A := Algebra.adjoin ℝ (rankOneOp ω '' W)
  have hgen (v : V) (hv : v ∈ W) : (ω v).smulRight v ∈ A :=
    Algebra.subset_adjoin ⟨v, hv, rfl⟩
  induction hpath with
  | refl => exact hgen a ha
  | @tail b c _ edge ih =>
    have hprod : (ω b).smulRight a * (ω c).smulRight c =
        (ω b c) • (ω c).smulRight a := by
      ext z
      simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul,
        LinearMap.smul_apply, smul_smul, mul_comm]
    apply (A.toSubmodule.smul_mem_iff edge.2.2).mp
    rw [← hprod]
    exact A.mul_mem ih (hgen c edge.2.1)

end

/-- The spanning vectors supply all dual coordinates by nondegeneracy.
The path products therefore supply all matrix columns in a basis. -/
theorem sec62_rankOne_generate_proved {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (halt : ∀ a b, ω a b = -ω b a)
    (hnd : ∀ a, (∀ b, ω a b = 0) → a = 0) (W : Set V) (hspan : Submodule.span ℝ W = ⊤)
    (hconn : ∀ w ∈ W, ∀ w' ∈ W,
      Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ ω a b ≠ 0) w w') :
    Algebra.adjoin ℝ (rankOneOp ω '' W) = ⊤ := by
  let A := Algebra.adjoin ℝ (rankOneOp ω '' W)
  have hdual : Submodule.span ℝ (ω '' W) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! he
    have hker : Submodule.span ℝ W ≤ LinearMap.ker (ω z) := by
      apply Submodule.span_le.mpr
      intro w hw
      rw [SetLike.mem_coe, LinearMap.mem_ker, halt, he (ω w) ⟨w, hw, rfl⟩, neg_zero]
    rw [hspan] at hker
    exact hz (hnd z fun b ↦ hker Submodule.mem_top)
  let B : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V := LinearMap.smulRightₗ
  have hcol (a : V) (ha : a ∈ W) (f : V →ₗ[ℝ] ℝ) : f.smulRight a ∈ A := by
    have hle : Submodule.span ℝ (ω '' W) ≤ A.toSubmodule.comap (B.flip a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, hb, rfl⟩
      exact rankOne_path ω W ha (hconn a ha b hb)
    rw [hdual] at hle
    exact hle (Submodule.mem_top (x := f))
  have hfull (a : V) (f : V →ₗ[ℝ] ℝ) : f.smulRight a ∈ A := by
    have hle : Submodule.span ℝ W ≤ A.toSubmodule.comap (B f) :=
      Submodule.span_le.mpr fun w hw ↦ hcol w hw f
    rw [hspan] at hle
    exact hle (Submodule.mem_top (x := a))
  apply top_unique
  intro T _
  let b := finBasis ℝ V
  have he : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, Basis.coord_apply, ← map_smul, ← map_sum, Basis.sum_repr]
  rw [he]
  exact A.sum_mem fun _ _ ↦ hfull _ _

end GoldmanDenseOrbits
