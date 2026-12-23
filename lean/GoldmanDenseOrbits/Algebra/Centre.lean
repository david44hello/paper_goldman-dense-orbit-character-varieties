-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Algebra.Twist

/-!
# The central block

The classes with values in the centre `𝔷` are `H ⊗ 𝔷` with `H = H¹(S, ℝ)`.

* `omegaR g`: the intersection form on `H`. `omega_tensorZ`: `ω (θ ⊗ X, v) = ω (θ, ⟨X, v⟩)`.
* `CentralAction ρ T S`: `T` acts on the central block as `S ⊗ 1`. An infinitesimal twist acts as a rank-one
  operator.
* `hat ρ z S`: the operator `S ⊗ 1` on the central block, zero on the simple blocks.
* `hat_mem`: these operators lie in every algebra that contains those of the rank-one operators of the
  nonseparating curves.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Real cohomology -/

/-- `H¹(S, ℝ)`. -/
abbrev HomR (g : ℕ) := Additive (SurfaceGroup g) →+ ℝ

theorem HomR.ext {θ η : HomR g} (h : ∀ x : SurfaceGroup g, θ (Additive.ofMul x) = η (Additive.ofMul x)) :
    θ = η := AddMonoidHom.ext fun x => h x.toMul

theorem HomR.map_mul (θ : HomR g) (x y : SurfaceGroup g) :
    θ (Additive.ofMul (x * y)) = θ (Additive.ofMul x) + θ (Additive.ofMul y) := by
  rw [ofMul_mul, map_add]

theorem HomR.map_conj (θ : HomR g) (x y : SurfaceGroup g) :
    θ (Additive.ofMul (y * x * y⁻¹)) = θ (Additive.ofMul x) := by
  rw [HomR.map_mul, HomR.map_mul, ofMul_inv, map_neg]
  ring

instance : FiniteDimensional ℝ (HomR g) := by
  let f : HomR g →ₗ[ℝ] (Gen g → ℝ) :=
    { toFun := fun θ s => θ (Additive.ofMul (PresentedGroup.of s))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).mpr fun θ h => ?_)
  have h1 : ∀ w : FreeGroup (Gen g), θ (Additive.ofMul (PresentedGroup.mk {relator g} w)) = 0 := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [_root_.map_one, ofMul_one, map_zero]
    | of s => exact congrFun h s
    | inv_of s ih => rw [_root_.map_inv, ofMul_inv, map_neg, ih, neg_zero]
    | mul u v hu hv => rw [_root_.map_mul, HomR.map_mul, hu, hv, add_zero]
  refine HomR.ext fun x => ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective {relator g} x
  exact h1 w

/-- The intersection form on `H¹(S, ℝ)`. -/
def omegaR (g : ℕ) : LinearMap.BilinForm ℝ (HomR g) :=
  LinearMap.mk₂ ℝ (fun θ η => (∑ k : Fin (relatorLetters g).length,
      θ (Additive.ofMul ((relatorLetters g).take k).prod) *
        η (Additive.ofMul ((relatorLetters g).get k))) -
      ∑ s : Gen g, θ (Additive.ofMul (PresentedGroup.of s)) *
        η (Additive.ofMul (PresentedGroup.of s : SurfaceGroup g)⁻¹))
    (fun θ θ' η => by simp only [AddMonoidHom.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun r θ η => by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (fun θ η η' => by simp only [AddMonoidHom.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun r θ η => by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]; ring)

variable (ρ : Rep g G)

/-- The cocycle `θ ⊗ X`. -/
def tensorZ {X : Mat n} (hX : X ∈ centreAlg G) : HomR g →ₗ[ℝ] Z1 ρ where
  toFun θ := ⟨fun x => θ (Additive.ofMul x) • X, fun x => Submodule.smul_mem _ _ hX.1, fun x y => by
    change θ (Additive.ofMul (x * y)) • X = θ (Additive.ofMul x) • X +
      Ad (ρ.ev x) (θ (Additive.ofMul y) • X)
    rw [HomR.map_mul, add_smul, map_smul, Ad_eq_of_mem_centre hX]⟩
  map_add' θ η := Subtype.ext (funext fun x => add_smul _ _ _)
  map_smul' r θ := Subtype.ext (funext fun x => mul_smul _ _ _)

theorem tensorZ_apply {X : Mat n} (hX : X ∈ centreAlg G) (θ : HomR g) (x : SurfaceGroup g) :
    (tensorZ ρ hX θ).1 x = θ (Additive.ofMul x) • X := rfl

theorem tensorZ_eq_zero {X : Mat n} (hX : X ∈ centreAlg G) (h : X = 0) (θ : HomR g) :
    tensorZ ρ hX θ = 0 := by
  subst h
  exact Subtype.ext (funext fun x => smul_zero _)

/-- The coefficient `⟨X, v⟩` of a cocycle at a central vector. -/
def coeffZ {X : Mat n} (hX : X ∈ centreAlg G) : Z1 ρ →ₗ[ℝ] HomR g where
  toFun v :=
    { toFun := fun x => ip X (v.1 x.toMul)
      map_zero' := by rw [toMul_zero, Z1.map_one, ip_zero_right]
      map_add' := fun x y => by
        rw [toMul_add, Z1.map_mul, ip_add_right, ip_comm X (Ad _ _), ip_Ad_left,
          Ad_eq_of_mem_centre hX, ip_comm (v.1 _)] }
  map_add' u v := HomR.ext fun x => ip_add_right _ _ _
  map_smul' r v := HomR.ext fun x => ip_smul_right _ _ _

theorem coeffZ_apply {X : Mat n} (hX : X ∈ centreAlg G) (v : Z1 ρ) (x : SurfaceGroup g) :
    coeffZ ρ hX v (Additive.ofMul x) = ip X (v.1 x) := rfl

theorem coeffZ_tensorZ {X Y : Mat n} (hX : X ∈ centreAlg G) (hY : Y ∈ centreAlg G) (θ : HomR g) :
    coeffZ ρ hX (tensorZ ρ hY θ) = ip X Y • θ := by
  refine HomR.ext fun x => ?_
  change ip X (θ (Additive.ofMul x) • Y) = ip X Y * θ (Additive.ofMul x)
  rw [ip_smul_right, mul_comm]

theorem omega_tensorZ {X : Mat n} (hX : X ∈ centreAlg G) (θ : HomR g) (v : Z1 ρ) :
    omega ρ (tensorZ ρ hX θ).1 v.1 = omegaR g θ (coeffZ ρ hX v) := by
  have h : ∀ (r : ℝ) (h : G) (Y : Mat n), ip (r • X) (Ad h Y) = r * ip X Y := by
    intro r h Y
    rw [ip_smul_left, ip_comm X, ip_Ad_left, Ad_eq_of_mem_centre hX, ip_comm]
  simp only [omega, tensorZ_apply, h]
  rfl

/-- The coefficient on cohomology. -/
def coeffH {X : Mat n} (hX : X ∈ centreAlg G) : H1 ρ →ₗ[ℝ] HomR g :=
  (B1 ρ).liftQ (coeffZ ρ hX) (by
    rintro u ⟨Y, -, h⟩
    rw [LinearMap.mem_ker]
    refine HomR.ext fun x => ?_
    change ip X (u.1 x) = 0
    rw [h, ip_coboundary (Ad_eq_of_mem_centre hX _)])

theorem coeffH_cls {X : Mat n} (hX : X ∈ centreAlg G) (u : Z1 ρ) :
    coeffH ρ hX (cls ρ u) = coeffZ ρ hX u := rfl

/-! ### Operators on the central block -/

/-- `T` acts on the central block as `S ⊗ 1`. -/
def CentralAction (T : Module.End ℝ (H1 ρ)) (S : Module.End ℝ (HomR g)) : Prop :=
  ∀ (θ : HomR g) (X : Mat n) (hX : X ∈ centreAlg G),
    T (cls ρ (tensorZ ρ hX θ)) = cls ρ (tensorZ ρ hX (S θ))

/-- The operator `S ⊗ 1` on the central block and zero on the simple blocks, for an orthonormal basis `z`
of the centre. -/
def hat {m : ℕ} {z : Fin m → Mat n} (hz : ∀ i, z i ∈ centreAlg G) :
    Module.End ℝ (HomR g) →ₗ[ℝ] Module.End ℝ (H1 ρ) where
  toFun S := ∑ i, cls ρ ∘ₗ tensorZ ρ (hz i) ∘ₗ S ∘ₗ coeffH ρ (hz i)
  map_add' S S' := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' r S := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, Finset.smul_sum, RingHom.id_apply]

variable {ρ} {m : ℕ} {z : Fin m → Mat n} (hz : ∀ i, z i ∈ centreAlg G)

theorem hat_apply (S : Module.End ℝ (HomR g)) (a : H1 ρ) :
    hat ρ hz S a = ∑ i, cls ρ (tensorZ ρ (hz i) (S (coeffH ρ (hz i) a))) := by
  simp [hat, LinearMap.sum_apply]

theorem hat_mul (ho : IsOrtho z) (S S' : Module.End ℝ (HomR g)) :
    hat ρ hz (S * S') = hat ρ hz S * hat ρ hz S' := by
  refine LinearMap.ext fun a => ?_
  rw [Module.End.mul_apply, hat_apply, hat_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [Module.End.mul_apply, hat_apply, map_sum]
  simp only [coeffH_cls, coeffZ_tensorZ, ho _ _, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- An operator with a central action, restricted to the central block. -/
theorem CentralAction.mul_projH (hr : Module.finrank ℝ (centreAlg G) = m) (ho : IsOrtho z)
    {T : Module.End ℝ (H1 ρ)} {S : Module.End ℝ (HomR g)} (h : CentralAction ρ T S) :
    T * projH ρ isAdStable_centre = hat ρ hz S := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  have h1 : projZ ρ isAdStable_centre u = ∑ i, tensorZ ρ (hz i) (coeffZ ρ (hz i) u) := by
    refine Subtype.ext (funext fun x => ?_)
    rw [projZ_apply, orthProj_frame hr hz ho, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensorZ_apply, coeffZ_apply, ip_comm]
  rw [Module.End.mul_apply, projH_cls, h1, map_sum, map_sum, hat_apply]
  exact Finset.sum_congr rfl fun i _ => h _ _ (hz i)

variable [NeZero g] (hS : SymplecticFacts ρ)

/-- `θ` is the class dual to `x`. -/
def IsDual (x : SurfaceGroup g) (θ : HomR g) : Prop := ∀ η : HomR g, omegaR g θ η = - η (Additive.ofMul x)

include hS

/-- An infinitesimal twist acts on the central block as a rank-one operator of `H¹(S, ℝ)`. -/
theorem _root_.GoldmanDenseOrbits.IsInfTwist.centralAction {x : SurfaceGroup g}
    {N : Module.End ℝ (H1 ρ)} (hN : IsInfTwist ρ x N) {θ : HomR g} (hθ : IsDual x θ) :
    CentralAction ρ N (rankOneOp (omegaR g) θ) := by
  intro η X hX
  refine hS.ext fun v => ?_
  have hXf : X ∈ fixAlg (ρ.ev x) := mem_fixAlg.mpr ⟨hX.1, Ad_eq_of_mem_centre hX _⟩
  rw [hN.form hS.omega, omegaH_cls hS.omega, omega_tensorZ, tensorZ_apply,
    orthProj_of_mem (Submodule.smul_mem _ _ hXf), rankOneOp, LinearMap.smulRight_apply, map_smul,
    LinearMap.smul_apply, hθ, hθ, coeffZ_apply, ip_smul_left, smul_eq_mul, neg_mul_neg]

/-! ### The intersection form, for a nonzero centre -/

section Nonzero

variable {X : Mat n} (hX : X ∈ centreAlg G) (hX0 : X ≠ 0)

include hX hX0

theorem omegaR_nondeg : ∀ θ : HomR g, (∀ η, omegaR g θ η = 0) → θ = 0 := by
  intro θ h
  obtain ⟨Y, -, hY⟩ := hS.nondeg (tensorZ ρ hX θ) fun v => by rw [omega_tensorZ, h]
  refine HomR.ext fun x => ?_
  have h1 := congrArg (ip X) (hY x)
  rw [ip_coboundary (Ad_eq_of_mem_centre hX _), tensorZ_apply, ip_smul_right] at h1
  exact (mul_eq_zero.mp h1).resolve_right fun h0 => hX0 (ip_self_eq_zero.mp h0)

theorem omegaR_antisymm (θ η : HomR g) : omegaR g θ η = - omegaR g η θ := by
  have h1 := hS.omega.antisymm (tensorZ ρ hX θ) (tensorZ ρ hX η)
  rw [omega_tensorZ, omega_tensorZ, coeffZ_tensorZ, coeffZ_tensorZ, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_neg] at h1
  exact mul_left_cancel₀ (fun h0 => hX0 (ip_self_eq_zero.mp h0)) h1

theorem exists_isDual (x : SurfaceGroup g) : ∃ θ : HomR g, IsDual x θ :=
  exists_vec (omegaR_nondeg hS hX hX0)
    { toFun := fun η => - η (Additive.ofMul x)
      map_add' := fun η η' => by rw [AddMonoidHom.add_apply, neg_add]
      map_smul' := fun r η => by
        rw [AddMonoidHom.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_neg] }

theorem IsDual.pairing {ψ : mcg g} {θ η : HomR g} (hθ : IsDual (curve ψ) θ) (hη : IsDual (curveB ψ) η) :
    omegaR g θ η = 1 := by
  have hf : X ∈ fixAlg (ρ.ev (curveB ψ)) := mem_fixAlg.mpr ⟨hX.1, Ad_eq_of_mem_centre hX _⟩
  have ht : ∀ {x : SurfaceGroup g} {θ : HomR g}, IsDual x θ →
      IsTw ρ x X (cls ρ (tensorZ ρ hX θ)) := by
    intro x θ h v
    rw [omegaH_cls hS.omega, omega_tensorZ, h, coeffZ_apply]
  have h1 := (ht hθ).pairing hS (ht hη) hf
  rw [omegaH_cls hS.omega, omega_tensorZ, coeffZ_tensorZ, map_smul, smul_eq_mul] at h1
  exact mul_left_cancel₀ (fun h0 => hX0 (ip_self_eq_zero.mp h0)) (h1.trans (mul_one _).symm)

/-- The operators `S ⊗ 1` lie in every algebra that contains those for the rank-one operators of the
nonseparating curves. -/
theorem hat_mem (hgen : LickorishGenerate g) (hspan : TwistsSpan ρ) (ho : IsOrtho z)
    (A : NonUnitalSubalgebra ℝ (Module.End ℝ (H1 ρ)))
    (hA : ∀ (ψ : mcg g) (θ : HomR g), IsDual (curve ψ) θ → hat ρ hz (rankOneOp (omegaR g) θ) ∈ A)
    (S : Module.End ℝ (HomR g)) : hat ρ hz S ∈ A := by
  have hnd := omegaR_nondeg hS hX hX0
  let A' : NonUnitalSubalgebra ℝ (Module.End ℝ (HomR g)) :=
    { carrier := {S | hat ρ hz S ∈ A}
      add_mem' := fun {S S'} h h' => by
        change hat ρ hz (S + S') ∈ A
        rw [map_add]; exact A.add_mem h h'
      zero_mem' := by
        change hat ρ hz 0 ∈ A
        rw [map_zero]; exact A.zero_mem
      mul_mem' := fun {S S'} h h' => by
        change hat ρ hz (S * S') ∈ A
        rw [hat_mul hz ho]; exact A.mul_mem h h'
      smul_mem' := fun r S h => by
        change hat ρ hz (r • S) ∈ A
        rw [map_smul]; exact A.smul_mem r h }
  let W : Set (HomR g) := {θ | ∃ ψ : mcg g, IsDual (curve ψ) θ}
  have htop : ∀ θ : HomR g, θ ∈ Submodule.span ℝ W := by
    intro θ
    by_contra hcon
    obtain ⟨f, hfθ, hf⟩ := Submodule.exists_le_ker_of_notMem hcon
    obtain ⟨η, hη⟩ := exists_vec hnd f
    have h1 : tensorZ ρ hX η ∈ B1 ρ := by
      refine hspan _ fun ψ Y hY => ?_
      obtain ⟨κ, hκ⟩ := exists_isDual hS hX hX0 (curve ψ)
      have h2 : f κ = 0 := hf (Submodule.subset_span ⟨ψ, hκ⟩)
      rw [← hη, omegaR_antisymm hS hX hX0, hκ, neg_neg] at h2
      rw [tensorZ_apply, h2, zero_smul, ip_zero_left]
    apply hfθ
    have h3 : η = 0 := hnd η fun κ => by
      have h4 := hS.omega.left _ h1 (tensorZ ρ hX κ)
      rw [omega_tensorZ, coeffZ_tensorZ, map_smul, smul_eq_mul] at h4
      exact (mul_eq_zero.mp h4).resolve_left fun h0 => hX0 (ip_self_eq_zero.mp h0)
    rw [← hη, h3, map_zero, LinearMap.zero_apply]
  have hB : ∀ (φ : mcg g) (θ : HomR g), IsDual (curveB φ) θ → θ ∈ W := by
    intro φ θ h
    rw [← curve_flip] at h
    exact ⟨_, h⟩
  have hsymm : ∀ a b, Edge (omegaR g) W a b → Edge (omegaR g) W b a := by
    rintro a b ⟨ha, hb, hab⟩
    exact ⟨hb, ha, by rw [omegaR_antisymm hS hX hX0]; exact neg_ne_zero.mpr hab⟩
  have hedge : ∀ (φ : mcg g) (θ η : HomR g), IsDual (curve φ) θ → IsDual (curveB φ) η →
      Edge (omegaR g) W θ η := fun φ θ η h h' =>
    ⟨⟨φ, h⟩, hB φ η h', by rw [IsDual.pairing hS hX hX0 h h']; exact one_ne_zero⟩
  have hconn : ∀ w ∈ W, ∀ w' ∈ W, Relation.ReflTransGen (Edge (omegaR g) W) w w' := by
    rintro w ⟨ψ, hw⟩ w' ⟨ψ', hw'⟩
    refine connected_of_curves hgen (Edge (omegaR g) W) hsymm (fun x => {θ | IsDual x θ})
      (fun x y => ?_) (fun φ e he e' he' => ?_) (fun φ f hf => ?_) ψ ψ' w hw w' hw'
    · ext θ
      simp only [mem_ofPred_eq, IsDual, HomR.map_conj]
    · obtain ⟨f, hf⟩ := exists_isDual hS hX hX0 (curveB φ)
      exact ⟨f, hf, hedge φ e f he hf, hedge φ e' f he' hf⟩
    · obtain ⟨e, he⟩ := exists_isDual hS hX hX0 (curve φ)
      exact ⟨e, he, hedge φ e f he hf⟩
  have hfin : S ∈ A' := mem_of_block hnd A' (W := W) (by rintro w ⟨ψ, hw⟩; exact hA ψ w hw) hconn 1
    htop (fun _ _ => rfl) S (fun _ => htop _) fun _ => rfl
  exact hfin

end Nonzero

end GoldmanDenseOrbits.MaximalAlgebra
