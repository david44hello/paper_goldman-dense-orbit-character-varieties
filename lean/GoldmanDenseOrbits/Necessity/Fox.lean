-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Regular
public import GoldmanDenseOrbits.Necessity.Lie

/-!
# Cocycles from their values on the generators

`fox τ w` computes the value of a cocycle on the word `w` from its values on the generators. It is a
regular function of the representation `τ`. A tuple of values belongs to a cocycle on the surface group
exactly when `fox τ` of the relator kills it.
-/

@[expose] public noncomputable section

open scoped Topology
open Set

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- Linear maps from the values on the generators to matrices. -/
abbrev FoxMap (g n : ℕ) := (Gen g → Mat n) →ₗ[ℝ] Mat n

/-- The affine map `Y ↦ A + Ad h Y`. -/
def affPerm (h : G) (A : FoxMap g n) : Equiv.Perm (FoxMap g n) where
  toFun Y := A + Ad h ∘ₗ Y
  invFun Y := Ad h⁻¹ ∘ₗ (Y - A)
  left_inv Y := by refine LinearMap.ext fun ξ => ?_; simp
  right_inv Y := by refine LinearMap.ext fun ξ => ?_; simp

theorem affPerm_apply (h : G) (A Y : FoxMap g n) : affPerm h A Y = A + Ad h ∘ₗ Y := rfl

theorem affPerm_inv_apply (h : G) (A Y : FoxMap g n) : (affPerm h A)⁻¹ Y = Ad h⁻¹ ∘ₗ (Y - A) := rfl

/-- The value of a cocycle on a word, as a linear function of its values on the generators. -/
def fox (τ : Rep g G) (w : FreeGroup (Gen g)) : FoxMap g n :=
  FreeGroup.lift (fun s => affPerm (τ.val s) (LinearMap.proj s)) w 0

theorem lift_affPerm (τ : Rep g G) (w : FreeGroup (Gen g)) (Y : FoxMap g n) :
    FreeGroup.lift (fun s => affPerm (τ.val s) (LinearMap.proj s)) w Y = fox τ w + Ad (τ.hom w) ∘ₗ Y := by
  induction w using FreeGroup.induction_on generalizing Y with
  | one => refine LinearMap.ext fun ξ => ?_; simp [fox]
  | of s => refine LinearMap.ext fun ξ => ?_; simp [fox, affPerm_apply]
  | inv_of s h => refine LinearMap.ext fun ξ => ?_; simp [fox, affPerm_inv_apply, sub_eq_add_neg, add_comm]
  | mul x y hx hy =>
    have h1 : fox τ (x * y) = fox τ x + Ad (τ.hom x) ∘ₗ fox τ y := by
      rw [fox, map_mul, Equiv.Perm.mul_apply, hx]
      rfl
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx, h1]
    refine LinearMap.ext fun ξ => ?_
    simp [Ad_mul, add_assoc]

@[simp] theorem fox_one (τ : Rep g G) : fox τ 1 = 0 := by simp [fox]

theorem fox_mul (τ : Rep g G) (x y : FreeGroup (Gen g)) :
    fox τ (x * y) = fox τ x + Ad (τ.hom x) ∘ₗ fox τ y := by
  rw [fox, map_mul, Equiv.Perm.mul_apply, lift_affPerm]
  rfl

theorem fox_of (τ : Rep g G) (s : Gen g) : fox τ (FreeGroup.of s) = LinearMap.proj s := by
  refine LinearMap.ext fun ξ => ?_; simp [fox, affPerm_apply]

theorem fox_inv (τ : Rep g G) (x : FreeGroup (Gen g)) : fox τ x⁻¹ = - (Ad (τ.hom x⁻¹) ∘ₗ fox τ x) := by
  have h := fox_mul τ x⁻¹ x
  rw [inv_mul_cancel, fox_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A cocycle on the free group is computed by `fox`. -/
theorem fox_unique (τ : Rep g G) {U : FreeGroup (Gen g) → Mat n}
    (hU : ∀ x y, U (x * y) = U x + Ad (τ.hom x) (U y)) (w : FreeGroup (Gen g)) :
    U w = fox τ w fun s => U (FreeGroup.of s) := by
  have h1 : U 1 = 0 := by simpa using hU 1 1
  induction w using FreeGroup.induction_on with
  | one => simp [h1]
  | of s => simp [fox_of]
  | inv_of s h =>
    have h2 := hU (FreeGroup.of s)⁻¹ (FreeGroup.of s)
    rw [inv_mul_cancel, h1] at h2
    rw [fox_inv, fox_of]
    exact eq_neg_of_add_eq_zero_left h2.symm
  | mul x y hx hy => rw [hU, hx, hy, fox_mul]; rfl

/-- `fox` is a cocycle in the word. -/
theorem fox_cocycle (τ : Rep g G) (ξ : Gen g → Mat n) (x y : FreeGroup (Gen g)) :
    fox τ (x * y) ξ = fox τ x ξ + Ad (τ.hom x) (fox τ y ξ) := by rw [fox_mul]; rfl

/-- Conjugation. -/
theorem fox_conj (h : G) (τ : Rep g G) (w : FreeGroup (Gen g)) (ξ : Gen g → Mat n) :
    fox (h • τ) w (fun s => Ad h (ξ s)) = Ad h (fox τ w ξ) := by
  have h1 := fox_unique (h • τ) (U := fun w => Ad h (fox τ w ξ)) (fun x y => by
    rw [fox_cocycle, map_add, Rep.hom_conj, Ad_mul, Ad_mul, Ad_inv_Ad]) w
  rw [h1]
  simp [fox_of]

/-- Values in a stable subspace. -/
theorem fox_mem (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W)
    {ξ : Gen g → Mat n} (hξ : ∀ s, ξ s ∈ W) (w : FreeGroup (Gen g)) : fox τ w ξ ∈ W := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of s => simpa [fox_of] using hξ s
  | inv_of s h => rw [fox_inv]; exact W.neg_mem (hW _ _ h)
  | mul x y hx hy => rw [fox_cocycle]; exact W.add_mem hx (hW _ _ hy)

/-- Composition of linear maps as a bilinear map. -/
def compBilin (E F F' : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup F'] [Module ℝ F'] : (F →ₗ[ℝ] F') →ₗ[ℝ] (E →ₗ[ℝ] F) →ₗ[ℝ] (E →ₗ[ℝ] F') :=
  LinearMap.mk₂ ℝ (fun A B => A ∘ₗ B) (fun _ _ _ => LinearMap.add_comp _ _ _)
    (fun _ _ _ => LinearMap.smul_comp _ _ _) (fun _ _ _ => LinearMap.comp_add _ _ _)
    (fun _ _ _ => LinearMap.comp_smul _ _ _)

/-- `fox` is regular in the representation. -/
theorem vf_fox (w : FreeGroup (Gen g)) :
    (fun τ : Rep g G => fox τ w) ∈ vf (reg g G) (FoxMap g n) := by
  induction w using FreeGroup.induction_on with
  | one => simpa using vf_const (𝒜 := reg g G) (0 : FoxMap g n)
  | of s => simpa [fox_of] using vf_const (𝒜 := reg g G) (LinearMap.proj s : FoxMap g n)
  | inv_of s h =>
    simp only [fox_inv]
    exact vf_neg (vf_bilin (compBilin _ _ _) (vf_Ad_hom _) h)
  | mul x y hx hy =>
    simp only [fox_mul]
    exact vf_add hx (vf_bilin (compBilin _ _ _) (vf_Ad_hom _) hy)

/-! ### Cocycles on the surface group -/

/-- The class of a word in the surface group. -/
abbrev word (w : FreeGroup (Gen g)) : SurfaceGroup g := PresentedGroup.mk {relator g} w

theorem Z1.mul {τ : Rep g G} (u : Z1 τ) (x y : SurfaceGroup g) :
    u.1 (x * y) = u.1 x + Ad (τ.ev x) (u.1 y) := u.2.2 x y

theorem Z1.mem {τ : Rep g G} (u : Z1 τ) (x : SurfaceGroup g) : u.1 x ∈ lieAlg G := u.2.1 x

theorem Z1.one {τ : Rep g G} (u : Z1 τ) : u.1 1 = 0 := by
  simpa [Rep.ev] using Z1.mul u 1 1

theorem hom_inv_smul (ψ : mcg g) (τ : Rep g G) (w : FreeGroup (Gen g)) :
    (ψ⁻¹ • τ).hom w = τ.hom ((ψ : MulAut (FreeGroup (Gen g))) w) := by
  rw [Rep.hom_mcg, inv_inv]

/-- A cocycle for `τ`, read along the generators `ψ(s)`. -/
theorem Z1.eq_fox {τ : Rep g G} (u : Z1 τ) (ψ : mcg g) (w : FreeGroup (Gen g)) :
    u.1 (word ((ψ : MulAut (FreeGroup (Gen g))) w)) =
      fox (ψ⁻¹ • τ) w fun s => u.1 (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) :=
  fox_unique (ψ⁻¹ • τ) (U := fun w => u.1 (word ((ψ : MulAut (FreeGroup (Gen g))) w))) (fun x y => by
    rw [hom_inv_smul, map_mul, word, map_mul, Z1.mul, Rep.ev_mk]) w

theorem Z1.eq_fox_one {τ : Rep g G} (u : Z1 τ) (w : FreeGroup (Gen g)) :
    u.1 (word w) = fox τ w fun s => u.1 (word (FreeGroup.of s)) :=
  fox_unique τ (U := fun w => u.1 (word w)) (fun x y => by
    rw [word, map_mul, Z1.mul, Rep.ev_mk]) w

/-- A cocycle is determined by its values on the generators `ψ(s)`. -/
theorem Z1.ext_gen {τ : Rep g G} {u v : Z1 τ} (ψ : mcg g)
    (h : ∀ s, u.1 (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) =
      v.1 (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)))) : u = v := by
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  obtain ⟨w', rfl⟩ := (ψ : MulAut (FreeGroup (Gen g))).surjective w
  exact (Z1.eq_fox u ψ w').trans ((congrArg _ (funext h)).trans (Z1.eq_fox v ψ w').symm)

/-- Values on the generators killed by the relator come from a cocycle. -/
theorem exists_cocycle (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hWg : W ≤ lieAlg G)
    (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {ξ : Gen g → Mat n} (hξ : ∀ s, ξ s ∈ W)
    (hR : fox τ (relator g) ξ = 0) :
    ∃ u : Z1 τ, (∀ x, u.1 x ∈ W) ∧ ∀ w, u.1 (word w) = fox τ w ξ := by
  let N : Subgroup (FreeGroup (Gen g)) :=
    { carrier := {w | fox τ w ξ = 0 ∧ τ.hom w = 1}
      one_mem' := by simp
      mul_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [fox_cocycle, h1, h3]; simp, by rw [map_mul, h2, h4, mul_one]⟩
      inv_mem' := by
        rintro a ⟨h1, h2⟩
        exact ⟨by rw [fox_inv]; simp [h1], by rw [map_inv, h2, inv_one]⟩ }
  have hN : N.Normal := ⟨fun a ha b => by
    obtain ⟨h1, h2⟩ := ha
    refine ⟨?_, by simp [h2]⟩
    rw [fox_cocycle, fox_cocycle, h1, map_zero, add_zero, map_mul, h2, mul_one]
    have h3 := fox_cocycle τ ξ b b⁻¹
    rw [mul_inv_cancel, fox_one] at h3
    exact h3.symm⟩
  have hle : Subgroup.normalClosure ({relator g} : Set (FreeGroup (Gen g))) ≤ N :=
    Subgroup.normalClosure_le_normal (by
      rintro _ rfl
      exact ⟨hR, τ.hom_relator⟩)
  have hwd : ∀ w w' : FreeGroup (Gen g), word w = word w' → fox τ w ξ = fox τ w' ξ := by
    intro w w' h
    have h1 : w * w'⁻¹ ∈ N := by
      refine hle ?_
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv]
      exact mul_inv_eq_one.mpr h
    have h2 := fox_cocycle τ ξ (w * w'⁻¹) w'
    rw [inv_mul_cancel_right, h1.1, h1.2] at h2
    simpa using h2
  let f : SurfaceGroup g → Mat n := fun x => fox τ (Rep.exists_word x).choose ξ
  have hf : ∀ w, f (word w) = fox τ w ξ := fun w => hwd _ _ (Rep.exists_word (word w)).choose_spec
  have hfW : ∀ x, f x ∈ W := fun x => fox_mem τ hW hξ _
  refine ⟨⟨f, fun x => hWg (hfW x), fun x y => ?_⟩, hfW, hf⟩
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  obtain ⟨w', rfl⟩ := Rep.exists_word y
  rw [← map_mul]
  change f (word _) = f (word _) + Ad _ (f (word _))
  rw [hf, hf, hf, fox_cocycle, Rep.ev_mk]

end GoldmanDenseOrbits.Necessity
