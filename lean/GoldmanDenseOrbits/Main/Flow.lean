-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Defs

/-!
# Twisting by a centralizing element, and the invariant inner product

`twistBy ψ ρ z` changes the gluing of `ρ` along the curve `ψ(a_1)` by an element `z` that commutes with
the holonomy of the curve. For powers of the holonomy this is a power of the Dehn twist.
-/

@[expose] public noncomputable section

open scoped commutatorElement
open MeasureTheory Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The inner product -/

theorem ip_add_left (X Y Z : Mat n) : ip (X + Y) Z = ip X Z + ip Y Z := by
  simp [ip, add_mul]

theorem ip_smul_left (r : ℝ) (X Y : Mat n) : ip (r • X) Y = r * ip X Y := by
  simp [ip]

theorem ip_comm (X Y : Mat n) : ip X Y = ip Y X := by
  have h : Matrix.trace (Y * star X) = star (Matrix.trace (X * star Y)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simp [ip, h]

/-- The inner product as a bilinear form. -/
def ipForm (n : ℕ) : LinearMap.BilinForm ℝ (Mat n) :=
  LinearMap.mk₂ ℝ ip ip_add_left ip_smul_left
    (fun X Y Z => by rw [ip_comm, ip_add_left, ip_comm Y, ip_comm Z])
    (fun r X Y => by rw [ip_comm, ip_smul_left, ip_comm Y]; rfl)

@[simp] theorem ipForm_apply (X Y : Mat n) : ipForm n X Y = ip X Y := rfl

theorem ip_self_eq (X : Mat n) : ip X X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  simp only [ip, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

theorem ip_self_nonneg (X : Mat n) : 0 ≤ ip X X := by
  rw [ip_self_eq]; positivity

theorem ip_self_eq_zero {X : Mat n} : ip X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [ip_self_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h
    ext i j
    have h1 := h i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h1
    simpa using h1 j (Finset.mem_univ _)
  · rintro rfl; simp [ip]

theorem star_mul_toMat (h : G) : star (toMat h) * toMat h = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (h : Matrix.unitaryGroup (Fin n) ℂ).2

theorem toMat_mul_star (h : G) : toMat h * star (toMat h) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (h : Matrix.unitaryGroup (Fin n) ℂ).2

@[simp] theorem toMat_mul (h k : G) : toMat (h * k) = toMat h * toMat k := rfl

@[simp] theorem toMat_one : toMat (1 : G) = 1 := rfl

theorem toMat_inv (h : G) : toMat h⁻¹ = star (toMat h) := rfl

theorem Ad_apply (h : G) (X : Mat n) : Ad h X = toMat h * X * star (toMat h) := rfl

theorem Ad_mul (h k : G) (X : Mat n) : Ad (h * k) X = Ad h (Ad k X) := by
  simp [Ad_apply, mul_assoc]

@[simp] theorem Ad_one (X : Mat n) : Ad (1 : G) X = X := by simp [Ad_apply]

/-- The inner product is invariant under the adjoint action. -/
theorem ip_Ad (h : G) (X Y : Mat n) : ip (Ad h X) (Ad h Y) = ip X Y := by
  have h1 : Ad h X * star (Ad h Y) = toMat h * (X * star Y) * star (toMat h) := by
    simp only [Ad_apply, star_mul, star_star]
    calc _ = toMat h * X * (star (toMat h) * toMat h) * (star Y * star (toMat h)) := by
          simp only [mul_assoc]
      _ = _ := by rw [star_mul_toMat, mul_one]; simp only [mul_assoc]
  rw [ip, h1, Matrix.trace_mul_cycle, star_mul_toMat, one_mul]
  rfl

/-- Every real subspace of matrices has an orthogonal projection. -/
theorem exists_orthProj (W : Submodule ℝ (Mat n)) :
    ∃ P : Mat n →ₗ[ℝ] Mat n, (∀ X, P X ∈ W) ∧ ∀ X, ∀ Y ∈ W, ip (X - P X) Y = 0 := by
  have hrefl : (ipForm n).IsRefl := fun X Y h => by
    rw [ipForm_apply, ip_comm]; exact h
  have hnd : ((ipForm n).restrict W).Nondegenerate := by
    constructor
    · intro X hX
      have h1 := hX X
      exact Subtype.ext (ip_self_eq_zero.mp h1)
    · intro X hX
      have h1 := hX X
      exact Subtype.ext (ip_self_eq_zero.mp h1)
  have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hnd
  refine ⟨W.subtype ∘ₗ W.projectionOnto _ hc, fun X => Submodule.coe_mem _, fun X Y hY => ?_⟩
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.mp
    (show X ∈ W ⊔ (ipForm n).orthogonal W from hc.sup_eq_top ▸ Submodule.mem_top)
  have h1 : W.projectionOnto _ hc A = ⟨A, hA⟩ := Submodule.projectionOnto_apply_left hc ⟨A, hA⟩
  have h2 : W.projectionOnto _ hc B = 0 := Submodule.projectionOnto_apply_right hc ⟨B, hB⟩
  have h3 : A + B - (W.subtype ∘ₗ W.projectionOnto _ hc) (A + B) = B := by
    simp [h1, h2]
  rw [h3, ip_comm]
  exact hB Y hY

/-- The orthogonal projection to a subspace. -/
def orthProj (W : Submodule ℝ (Mat n)) : Mat n →ₗ[ℝ] Mat n := (exists_orthProj W).choose

theorem orthProj_mem (W : Submodule ℝ (Mat n)) (X : Mat n) : orthProj W X ∈ W :=
  (exists_orthProj W).choose_spec.1 X

theorem ip_sub_orthProj (W : Submodule ℝ (Mat n)) (X : Mat n) {Y : Mat n} (hY : Y ∈ W) :
    ip (X - orthProj W X) Y = 0 :=
  (exists_orthProj W).choose_spec.2 X Y hY

/-! ### Twisting -/

section Twisting

variable {H : Type*} [Group H]

theorem lift_relator (a : Gen g → H) :
    FreeGroup.lift a (relator g) =
      ((List.finRange g).map fun i => ⁅a (i, false), a (i, true)⁆).prod := by
  simp only [relator, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [genA, genB]

/-- Replace `b_1` by `b_1 z`, for `z` commuting with `a_1`. -/
def insertB [NeZero g] (ρ : Rep g H) (z : H) (hz : Commute z (ρ.val (0, false))) : Rep g H where
  val := Function.update ρ.val (0, true) (ρ.val (0, true) * z)
  rel := by
    rw [lift_relator, ← ρ.rel, lift_relator]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · have h1 : z * (ρ.val (0, false))⁻¹ * z⁻¹ = (ρ.val (0, false))⁻¹ := by
        rw [(hz.inv_right).eq]; simp
      simp only [ne_eq, Prod.mk.injEq, Bool.false_eq_true, and_false, not_false_eq_true,
        Function.update_of_ne, Function.update_self, commutatorElement_def, mul_inv_rev]
      calc _ = ρ.val (0, false) * ρ.val (0, true) * (z * (ρ.val (0, false))⁻¹ * z⁻¹) *
            (ρ.val (0, true))⁻¹ := by group
        _ = _ := by rw [h1]
    · simp [hi]

theorem ofHom_ev [NeZero g] (ψ : mcg g) (ρ : Rep g G) :
    (ψ⁻¹ • ρ).val (0, false) = ρ.ev (curve ψ) := by
  rw [← Rep.hom_of, Rep.hom_mcg, inv_inv]
  exact (ρ.toSurfaceGroupHom_mk _).symm

/-- The gluing of `ρ` along the curve `ψ(a_1)` changed by `z`. -/
def twistBy [NeZero g] (ψ : mcg g) (ρ : Rep g G) (z : Subgroup.centralizer {ρ.ev (curve ψ)}) :
    Rep g G :=
  ψ • insertB (ψ⁻¹ • ρ) z (by
    rw [ofHom_ev]
    exact (Subgroup.mem_centralizer_singleton_iff.mp z.2))

end Twisting

end GoldmanDenseOrbits
