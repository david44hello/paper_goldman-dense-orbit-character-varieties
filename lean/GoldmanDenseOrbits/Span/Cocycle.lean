-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# The twist directions in the space of cocycles

`IsPerp ρ u`: the cocycle `u` pairs to zero with every infinitesimal twist. `twistDist ρ`: the cocycles
that pair to zero with all these `u`. It contains the coboundaries and all twist directions, and mapping
classes carry it to the corresponding space at the image point. If there is a cocycle `u` with `IsPerp ρ u`
which is not a coboundary, then `twistDist ρ` is not everything.
-/

@[expose] public noncomputable section

open Set

namespace GoldmanDenseOrbits.Span

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Linearity of `ω` -/

theorem omega_add_left (ρ : Rep g G) (u u' v : SurfaceGroup g → Mat n) :
    omega ρ (u + u') v = omega ρ u v + omega ρ u' v := by
  simp only [omega, Pi.add_apply, ip_add_left, Finset.sum_add_distrib]
  ring

theorem omega_smul_left (ρ : Rep g G) (r : ℝ) (u v : SurfaceGroup g → Mat n) :
    omega ρ (r • u) v = r * omega ρ u v := by
  simp only [omega, Pi.smul_apply, ip_smul_left, ← Finset.mul_sum]
  ring

/-! ### Mapping classes -/

theorem mcgAct_mk (φ : mcg g) (x : FreeGroup (Gen g)) :
    mcgAct φ (PresentedGroup.mk {relator g} x) =
      PresentedGroup.mk {relator g} ((φ : MulAut (FreeGroup (Gen g))) x) := by
  have h : (mcgAct φ).comp (PresentedGroup.mk {relator g}) =
      (PresentedGroup.mk {relator g}).comp (φ : MulAut (FreeGroup (Gen g))).toMonoidHom := by
    ext s
    change FreeGroup.lift (fun s => PresentedGroup.mk {relator g}
      ((φ : MulAut (FreeGroup (Gen g))) (.of s))) (FreeGroup.of s) = _
    rw [FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h x

theorem mcgAct_mul (φ ψ : mcg g) (x : SurfaceGroup g) :
    mcgAct φ (mcgAct ψ x) = mcgAct (φ * ψ) x := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [mcgAct_mk, mcgAct_mk, mcgAct_mk]
  rfl

theorem mcgAct_one (x : SurfaceGroup g) : mcgAct (1 : mcg g) x = x := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [mcgAct_mk]
  rfl

theorem ev_mk (ρ : Rep g G) (x : FreeGroup (Gen g)) :
    ρ.ev (PresentedGroup.mk {relator g} x) = ρ.hom x := ρ.toSurfaceGroupHom_mk x

theorem ev_mul (ρ : Rep g G) (x y : SurfaceGroup g) : ρ.ev (x * y) = ρ.ev x * ρ.ev y := map_mul _ _ _

theorem ev_inv_smul (φ : mcg g) (ρ : Rep g G) (x : SurfaceGroup g) :
    (φ⁻¹ • ρ).ev x = ρ.ev (mcgAct φ x) := by
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [mcgAct_mk, ev_mk, ev_mk, Rep.hom_mcg, inv_inv]

theorem mcgAct_curve [NeZero g] (φ ψ : mcg g) : mcgAct φ (curve ψ) = curve (φ * ψ) := by
  rw [curve, mcgAct_mk]
  rfl

/-- The pullback of cocycles under a mapping class. -/
def pull (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) : Z1 ρ →ₗ[ℝ] Z1 σ where
  toFun u := ⟨fun x => u.1 (mcgAct φ x), fun x => u.2.1 _, fun x y => by
    change u.1 (mcgAct φ (x * y)) = u.1 (mcgAct φ x) + _
    rw [map_mul, u.2.2, h, ev_inv_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_apply (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) (u : Z1 ρ) (x : SurfaceGroup g) :
    (pull φ h u).1 x = u.1 (mcgAct φ x) := rfl

theorem pull_pull (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) (h' : ρ = φ⁻¹⁻¹ • σ) (u : Z1 σ) :
    pull φ h (pull φ⁻¹ h' u) = u := by
  refine Subtype.ext (funext fun x => ?_)
  rw [pull_apply, pull_apply, mcgAct_mul, inv_mul_cancel, mcgAct_one]

theorem pull_mem_B1 (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) {u : Z1 ρ} (hu : u ∈ B1 ρ) :
    pull φ h u ∈ B1 σ := by
  obtain ⟨X, hX, h1⟩ := hu
  exact ⟨X, hX, fun x => by rw [pull_apply, h1, h, ev_inv_smul]⟩

section Twist

variable [NeZero g]

theorem omega_pull (hO : OmegaStmt g G) (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) (u v : Z1 ρ) :
    omega σ (pull φ h u).1 (pull φ h v).1 = omega ρ u.1 v.1 := by
  subst h
  exact (hO ρ).pullback φ u v

/-- `u` pairs to zero with all infinitesimal twists. -/
def IsPerp (ρ : Rep g G) (u : Z1 ρ) : Prop :=
  ∀ ψ : mcg g, ∀ Y ∈ fixAlg (ρ.ev (curve ψ)), ip (u.1 (curve ψ)) Y = 0

theorem IsPerp.pull (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ) {u : Z1 ρ} (hu : IsPerp ρ u) :
    IsPerp σ (pull φ h u) := by
  intro ψ Y hY
  rw [h, ev_inv_smul, mcgAct_curve] at hY
  rw [pull_apply, mcgAct_curve]
  exact hu _ Y hY

/-- The cocycles that pair to zero with every `u` pairing to zero with all twists. -/
def twistDist (ρ : Rep g G) : Submodule ℝ (Z1 ρ) where
  carrier := {v | ∀ u : Z1 ρ, IsPerp ρ u → omega ρ v.1 u.1 = 0}
  zero_mem' := fun u _ => by
    have h := omega_smul_left ρ 0 (0 : SurfaceGroup g → Mat n) u.1
    rw [smul_zero, zero_mul] at h
    exact h
  add_mem' := fun {v w} hv hw u hu => by
    rw [Submodule.coe_add, omega_add_left, hv u hu, hw u hu, add_zero]
  smul_mem' := fun r v hv u hu => by
    rw [Submodule.coe_smul, omega_smul_left, hv u hu, mul_zero]

theorem mem_twistDist {ρ : Rep g G} {v : Z1 ρ} :
    v ∈ twistDist ρ ↔ ∀ u : Z1 ρ, IsPerp ρ u → omega ρ v.1 u.1 = 0 := Iff.rfl

theorem B1_le_twistDist (hO : OmegaStmt g G) (ρ : Rep g G) : B1 ρ ≤ twistDist ρ :=
  fun v hv u _ => (hO ρ).left v hv u

theorem pull_mem_twistDist (hO : OmegaStmt g G) (φ : mcg g) {ρ σ : Rep g G} (h : σ = φ⁻¹ • ρ)
    {v : Z1 ρ} (hv : v ∈ twistDist ρ) : pull φ h v ∈ twistDist σ := by
  intro u hu
  have h' : ρ = φ⁻¹⁻¹ • σ := by rw [h, inv_inv, smul_inv_smul]
  rw [← pull_pull φ h h' u, omega_pull hO]
  exact hv _ (hu.pull φ⁻¹ h')

/-- `r + 1` linear functions vanishing on coboundaries are linearly dependent on `twistDist ρ`. -/
def RankLe (ρ : Rep g G) (r : ℕ) : Prop :=
  ∀ l : Fin (r + 1) → (Z1 ρ →ₗ[ℝ] ℝ), (∀ j, ∀ b ∈ B1 ρ, l j b = 0) →
    ∃ c : Fin (r + 1) → ℝ, c ≠ 0 ∧ ∀ v ∈ twistDist ρ, ∑ j, c j * l j v = 0

theorem RankLe.of_smul (hO : OmegaStmt g G) (φ : mcg g) {ρ : Rep g G} {r : ℕ} (hr : RankLe ρ r) :
    RankLe (φ • ρ) r := by
  intro l hl
  have h : φ • ρ = φ⁻¹⁻¹ • ρ := by rw [inv_inv]
  have h' : ρ = φ⁻¹⁻¹⁻¹ • φ • ρ := by rw [inv_inv, inv_smul_smul]
  obtain ⟨c, hc, hc'⟩ := hr (fun j => (l j).comp (pull φ⁻¹ h))
    (fun j b hb => hl j _ (pull_mem_B1 _ h hb))
  refine ⟨c, hc, fun v hv => ?_⟩
  have h1 := hc' _ (pull_mem_twistDist hO φ⁻¹⁻¹ h' hv)
  simp only [LinearMap.comp_apply, pull_pull] at h1
  exact h1

/-- If the twists do not span, the rank of `twistDist` is smaller than the dimension. -/
theorem exists_rankLe (hO : OmegaStmt g G) (hnd : NondegenerateFact g G) {ρ : Rep g G}
    (htop : CharSpace.mk ρ ∈ topStratum G) {u : Z1 ρ} (hu : IsPerp ρ u) (hu' : u ∉ B1 ρ) :
    ∃ r, r < Module.finrank ℝ (H1 ρ) ∧ RankLe ρ r := by
  have := (hO ρ).finiteDimensional
  let D : Submodule ℝ (H1 ρ) := (twistDist ρ).map (B1 ρ).mkQ
  have hD : D < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htopD
    apply hu'
    refine hnd ρ htop u fun v => ?_
    have h1 : (B1 ρ).mkQ v ∈ D := htopD ▸ Submodule.mem_top
    obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp h1
    have h2 : v - w ∈ B1 ρ := by
      rw [← Submodule.ker_mkQ (B1 ρ), LinearMap.mem_ker, map_sub, hwv, sub_self]
    have h3 : v ∈ twistDist ρ := by
      have h4 := (twistDist ρ).add_mem hw (B1_le_twistDist hO ρ h2)
      rwa [add_sub_cancel] at h4
    rw [(hO ρ).antisymm, h3 u hu, neg_zero]
  refine ⟨Module.finrank ℝ D, Submodule.finrank_lt hD.ne, fun l hl => ?_⟩
  let l' : Fin (Module.finrank ℝ D + 1) → Module.Dual ℝ D := fun j =>
    ((B1 ρ).liftQ (l j) fun b hb => LinearMap.mem_ker.mpr (hl j b hb)).comp D.subtype
  have h1 : ¬ LinearIndependent ℝ l' := by
    intro h2
    have h3 := h2.fintype_card_le_finrank
    rw [Subspace.dual_finrank_eq, Fintype.card_fin] at h3
    omega
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h1
  refine ⟨c, fun h => hj (congrFun h j), fun v hv => ?_⟩
  have h2 := LinearMap.congr_fun hc ⟨(B1 ρ).mkQ v, Submodule.mem_map_of_mem hv⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h2
  exact h2

end Twist

/-! ### Cocycles are determined on generators -/

theorem Z1_one {ρ : Rep g G} (u : Z1 ρ) : u.1 1 = 0 := by
  have h := u.2.2 1 1
  have h1 : ρ.ev 1 = 1 := map_one _
  rw [h1, Ad_one, mul_one] at h
  simpa using h

/-- Two cocycles that agree on the images of the generators under a mapping class are equal. -/
theorem cocycle_ext (ψ : mcg g) {ρ : Rep g G} {u v : Z1 ρ}
    (h : ∀ s, u.1 (mcgAct ψ (PresentedGroup.of s)) = v.1 (mcgAct ψ (PresentedGroup.of s))) : u = v := by
  have h1 : ∀ w : FreeGroup (Gen g), u.1 (mcgAct ψ (PresentedGroup.mk {relator g} w)) =
      v.1 (mcgAct ψ (PresentedGroup.mk {relator g} w)) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [map_one, map_one, Z1_one, Z1_one]
    | of s => exact h s
    | inv_of s hs =>
      have h2 : ∀ (w : Z1 ρ) (x : SurfaceGroup g), Ad (ρ.ev x) (w.1 x⁻¹) = - w.1 x := by
        intro w x
        have h3 := w.2.2 x x⁻¹
        rw [mul_inv_cancel, Z1_one] at h3
        exact (neg_eq_of_add_eq_zero_right h3.symm).symm
      set x := mcgAct ψ (PresentedGroup.mk {relator g} (FreeGroup.of s)) with hx
      rw [map_inv, map_inv, ← hx]
      have h4 : Ad (ρ.ev x) (u.1 x⁻¹) = Ad (ρ.ev x) (v.1 x⁻¹) := by rw [h2, h2, hs]
      have h5 := congrArg (Ad (ρ.ev x)⁻¹) h4
      rwa [← Ad_mul, ← Ad_mul, inv_mul_cancel, Ad_one, Ad_one] at h5
    | mul x y hx hy => rw [map_mul, map_mul, u.2.2, v.2.2, hx, hy]
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (mcgAct ψ⁻¹ x)
  have h2 := h1 w
  rwa [hw, mcgAct_mul, mul_inv_cancel, mcgAct_one] at h2

end GoldmanDenseOrbits.Span
