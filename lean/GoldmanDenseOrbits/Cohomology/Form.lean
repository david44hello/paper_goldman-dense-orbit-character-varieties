-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Cohomology.Primitive

/-!
# The form `ω` on cocycles

`ω` vanishes on coboundaries, is antisymmetric, and is preserved by mapping classes. Each statement
follows from an explicit primitive on the free group.
-/

@[expose] public noncomputable section

open scoped commutatorElement
open Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} {ρ : Rep g G}

theorem ip_zero_left (Y : Mat n) : ip 0 Y = 0 := by simp [ip]

theorem ip_zero_right (Y : Mat n) : ip Y 0 = 0 := by simp [ip]

theorem omega_left {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ) (X : Mat n)
    (h : ∀ x, u x = Ad (ρ.ev x) X - X) : omega ρ u v = 0 := by
  have hb : IsPrim ρ u v fun x => - ip X (v (wordMk x)) := by
    intro x y
    simp only [wordMk_mul, Z1_mul hv, ip_add_right, h, ip_sub_left, ip_Ad]
    ring
  rw [← hb.value hu, wordMk_relator, Z1_one hv, ip_zero_right, neg_zero]

theorem omega_antisymm {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ) :
    omega ρ u v = - omega ρ v u := by
  obtain ⟨b, hb⟩ := exists_prim hu hv
  have hb' : IsPrim ρ v u fun x => ip (u (wordMk x)) (v (wordMk x)) - b x := by
    intro x y
    simp only [wordMk_mul, Z1_mul hu, Z1_mul hv, ip_add_left, ip_add_right, ip_Ad, hb x y]
    rw [ip_comm (v (wordMk x))]
    ring
  rw [← hb.value hu, ← hb'.value hv, wordMk_relator, Z1_one hu, ip_zero_left]
  ring

/-! ### Mapping classes -/

theorem mcgAct_mk (φ : mcg g) (x : FreeGroup (Gen g)) :
    mcgAct φ (wordMk x) = wordMk ((φ : MulAut (FreeGroup (Gen g))) x) := by
  have h : (mcgAct φ).comp (PresentedGroup.mk {relator g}) =
      (PresentedGroup.mk {relator g}).comp (φ : MulAut (FreeGroup (Gen g))).toMonoidHom := by
    ext s
    change mcgAct φ (PresentedGroup.of s) = _
    rw [mcgAct, PresentedGroup.toGroup.of]
    rfl
  exact DFunLike.congr_fun h x

theorem wordMk_surjective : Function.Surjective (wordMk : FreeGroup (Gen g) → SurfaceGroup g) :=
  PresentedGroup.mk_surjective _

theorem mcgAct_mcgAct_inv (φ : mcg g) (x : SurfaceGroup g) : mcgAct φ (mcgAct φ⁻¹ x) = x := by
  obtain ⟨w, rfl⟩ := wordMk_surjective x
  rw [mcgAct_mk, mcgAct_mk]
  exact congrArg wordMk ((φ : MulAut (FreeGroup (Gen g))).apply_symm_apply w)

theorem ev_smul (φ : mcg g) (ρ : Rep g G) (x : SurfaceGroup g) :
    (φ • ρ).ev x = ρ.ev (mcgAct φ⁻¹ x) := by
  obtain ⟨w, rfl⟩ := wordMk_surjective x
  rw [mcgAct_mk, ev_mk, ev_mk, Rep.hom_mcg]

theorem ev_inv_smul (φ : mcg g) (ρ : Rep g G) (x : SurfaceGroup g) :
    (φ⁻¹ • ρ).ev x = ρ.ev (mcgAct φ x) := by
  rw [ev_smul, inv_inv]

theorem pull_mem {ρ σ : Rep g G} {φ : mcg g} (h : ∀ x, σ.ev x = ρ.ev (mcgAct φ x))
    {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) : (fun x => u (mcgAct φ x)) ∈ Z1 σ :=
  ⟨fun x => hu.1 _, fun x y => by simp only [map_mul, Z1_mul hu, h]⟩

/-- A primitive takes the same value on all conjugates of the relator. -/
theorem IsPrim.conj {u v : SurfaceGroup g → Mat n} {b : FreeGroup (Gen g) → ℝ} (hb : IsPrim ρ u v b)
    (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ) (w : FreeGroup (Gen g)) :
    b (w * relator g * w⁻¹) = b (relator g) := by
  have h1 := hb (w * relator g) w⁻¹
  have h2 := hb w (relator g)
  have h3 := hb w w⁻¹
  rw [wordMk_mul, wordMk_relator, mul_one] at h1
  rw [wordMk_relator, Z1_one hv, map_zero, ip_zero_right] at h2
  rw [mul_inv_cancel, hb.one hu] at h3
  linarith

theorem omega_pull {ρ σ : Rep g G} {φ : mcg g} (h : ∀ x, σ.ev x = ρ.ev (mcgAct φ x))
    {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ) :
    omega σ (fun x => u (mcgAct φ x)) (fun x => v (mcgAct φ x)) = omega ρ u v := by
  obtain ⟨b, hb⟩ := exists_prim hu hv
  have hb' : IsPrim σ (fun x => u (mcgAct φ x)) (fun x => v (mcgAct φ x))
      fun x => b ((φ : MulAut (FreeGroup (Gen g))) x) := by
    intro x y
    simp only [map_mul, h, mcgAct_mk]
    exact hb _ _
  rw [← hb'.value (pull_mem h hu), ← hb.value hu]
  obtain ⟨w, hw⟩ := isConj_iff.mp φ.2
  rw [← hw]
  exact hb.conj hu hv w

/-! ### Dimension -/

theorem Z1_ext {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ)
    (h : ∀ s, u (PresentedGroup.of s) = v (PresentedGroup.of s)) : u = v := by
  have hinv : ∀ {w : SurfaceGroup g → Mat n}, w ∈ Z1 ρ → ∀ x, w x⁻¹ = - Ad (ρ.ev x⁻¹) (w x) := by
    intro w hw x
    have h1 := Z1_mul hw x⁻¹ x
    rw [inv_mul_cancel, Z1_one hw] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have key : ∀ x : FreeGroup (Gen g), u (wordMk x) = v (wordMk x) := by
    intro x
    induction x using FreeGroup.induction_on with
    | one => rw [wordMk_one, Z1_one hu, Z1_one hv]
    | of s => exact h s
    | inv_of s ih => rw [wordMk_inv, hinv hu, hinv hv, ih]
    | mul x y hx hy => rw [wordMk_mul, Z1_mul hu, Z1_mul hv, hx, hy]
  funext x
  obtain ⟨w, rfl⟩ := wordMk_surjective x
  exact key w

theorem finiteDimensional_Z1 : FiniteDimensional ℝ (Z1 ρ) := by
  let L : Z1 ρ →ₗ[ℝ] (Gen g → Mat n) :=
    { toFun := fun u s => u.1 (PresentedGroup.of s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L fun u v h => Subtype.ext ?_
  exact Z1_ext u.2 v.2 (congrFun h)

end GoldmanDenseOrbits
