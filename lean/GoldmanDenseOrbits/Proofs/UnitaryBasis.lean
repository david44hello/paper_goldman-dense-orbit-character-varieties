-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.UnitaryGroup

public section

namespace GoldmanDenseOrbits

open Module Module.End Matrix
open scoped InnerProductSpace ComplexConjugate

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : End ℂ E)
    (hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y)

include hT

/-- An eigenvector of an isometry gives a left eigenfunctional with the
same eigenvalue. This also covers the zero vector in each eigenspace. -/
private theorem eigenfunctional {z : ℂ} {v : E} (hv : v ∈ eigenspace T z) (w : E) :
    inner ℂ v (T w) = z * inner ℂ v w := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hz := mem_eigenspace_iff.mp hv
  have hu : conj z * z = 1 := by
    apply mul_right_cancel₀ (inner_self_ne_zero.mpr hv0 : inner ℂ v v ≠ 0)
    have h := hT v v
    rw [hz, inner_smul_left, inner_smul_right, ← mul_assoc] at h
    exact h.trans (one_mul _).symm
  have h := hT v w
  rw [hz, inner_smul_left] at h
  rw [← h, ← mul_assoc, mul_comm z, hu, one_mul]

/-- A nonzero invariant orthogonal complement would supply an additional
eigenvector, which would be orthogonal to itself. -/
private theorem complete_unitary_eigenspaces [FiniteDimensional ℂ E] :
    (⨆ z : Eigenvalues T, eigenspace T z)ᗮ = ⊥ := by
  let W := (⨆ z : Eigenvalues T, eigenspace T z)ᗮ
  have hw : ∀ v ∈ W, T v ∈ W := by
    unfold W
    rw [← Submodule.iInf_orthogonal]
    refine T.iInf_invariant (fun z v hv u hu ↦ ?_)
    rw [eigenfunctional T hT hu, hv u hu, mul_zero]
  by_contra hn
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T.restrict hw)
  obtain ⟨v, hv, hne⟩ := hz.exists_hasEigenvector
  have he : (v : E) ∈ eigenspace T z :=
    mem_eigenspace_iff.mpr (congrArg Subtype.val (mem_eigenspace_iff.mp hv))
  have hnz : (v : E) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  let j : Eigenvalues T := ⟨z, hasEigenvalue_of_hasEigenvector ⟨he, hnz⟩⟩
  have hmem : (v : E) ∈ ⨆ r : Eigenvalues T, eigenspace T r :=
    (le_iSup (fun r : Eigenvalues T ↦ eigenspace T r) j) he
  exact (inner_self_ne_zero.mpr hnz : inner ℂ (v : E) v ≠ 0) (v.property _ hmem)

private theorem unitary_eigenbasis [FiniteDimensional ℂ E] {n : ℕ}
    (hn : finrank ℂ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin n → ℂ), ∀ i, T (b i) = d i • b i := by
  classical
  have orth : OrthogonalFamily ℂ (fun z : Eigenvalues T ↦ eigenspace T z)
      (fun z ↦ (eigenspace T z).subtypeₗᵢ) := by
    rintro z w hne ⟨x, hx⟩ ⟨y, hy⟩
    have h := eigenfunctional T hT hx y
    rw [mem_eigenspace_iff.mp hy, inner_smul_right] at h
    change inner ℂ x y = 0
    by_contra hxy
    exact hne (Subtype.ext (mul_right_cancel₀ hxy h.symm))
  have hsum := orth.isInternal_iff.mpr (complete_unitary_eigenspaces T hT)
  refine ⟨hsum.subordinateOrthonormalBasis hn orth,
    fun i ↦ (hsum.subordinateOrthonormalBasisIndex hn i orth).val, fun i ↦ ?_⟩
  exact mem_eigenspace_iff.mp (hsum.subordinateOrthonormalBasis_subordinate hn i orth)

end

/-- Diagonalize a unitary matrix by putting the orthonormal eigenvectors
in the columns of the change-of-basis matrix. -/
theorem diagonalize_unitary {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A ∈ unitaryGroup (Fin n) ℂ) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ, ∃ d, star U * A * U = diagonal d := by
  let T := Matrix.toEuclideanLin A
  have hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y := by
    intro x y
    rw [← LinearMap.adjoint_inner_right]
    have hi : (LinearMap.adjoint T).comp T = LinearMap.id := by
      unfold T
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change (toLpLin 2 2 (star A)).comp (toLpLin 2 2 A) = LinearMap.id
      rw [← toLpLin_mul_same, mem_unitaryGroup_iff'.mp hA, toLpLin_one]
    rw [← LinearMap.comp_apply, hi, LinearMap.id_apply]
  obtain ⟨b, d, hb⟩ := unitary_eigenbasis T hT (n := n) (by simp [finrank_euclideanSpace])
  let s := EuclideanSpace.basisFun (Fin n) ℂ
  let U := s.toBasis.toMatrix b
  have hU : U ∈ unitaryGroup (Fin n) ℂ := s.toMatrix_orthonormalBasis_mem_unitary b
  have hu (i j : Fin n) : U i j = (b j) i := by
    rw [show U = s.toBasis.toMatrix b from rfl, Basis.toMatrix_apply, s.coe_toBasis_repr_apply]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  have he : A * U = U * diagonal d := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal, hu, mul_comm]
    simp_rw [hu]
    exact congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) (hb j)
  exact ⟨U, hU, d, by rw [mul_assoc, he, ← mul_assoc, mem_unitaryGroup_iff'.mp hU, one_mul]⟩

end GoldmanDenseOrbits
