-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Block

/-!
# The twists span when their algebra is maximal

If `ω` is nondegenerate at `σ` and `σ` passes the algebra test, then the images of the infinitesimal twists
span the cohomology. For a functional that vanishes on all these images is a common eigenvector of the
algebra. The block operators `v ↦ ω(u, v) u` and their central analogues show that it is zero.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The central analogue of `ω` -/

/-- The word formula of `ω`, for a real-valued function and a function with values in a vector space. -/
def omegaV {F : Type*} [AddCommGroup F] [Module ℝ F] (θ : RealHom g) (f : SurfaceGroup g → F) : F :=
  (∑ k : Fin (relatorLetters g).length, θ (Additive.ofMul ((relatorLetters g).take k).prod) •
      f ((relatorLetters g).get k)) -
    ∑ s : Gen g, θ (Additive.ofMul (PresentedGroup.of s)) • f (PresentedGroup.of s)⁻¹

theorem omegaV_add {F : Type*} [AddCommGroup F] [Module ℝ F] (θ : RealHom g) (f f' : SurfaceGroup g → F) :
    omegaV θ (f + f') = omegaV θ f + omegaV θ f' := by
  simp only [omegaV, Pi.add_apply, smul_add, Finset.sum_add_distrib]; abel

theorem omegaV_smul {F : Type*} [AddCommGroup F] [Module ℝ F] (θ : RealHom g) (r : ℝ)
    (f : SurfaceGroup g → F) : omegaV θ (r • f) = r • omegaV θ f := by
  simp only [omegaV, Pi.smul_apply, smul_sub, Finset.smul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem map_omegaV {F F' : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']
    (L : F →ₗ[ℝ] F') (θ : RealHom g) (f : SurfaceGroup g → F) : L (omegaV θ f) = omegaV θ fun x => L (f x) := by
  simp only [omegaV, map_sub, map_sum, map_smul]

/-- `ω` with a central cocycle on the left. -/
theorem omega_cenC (τ : Rep g G) (θ : RealHom g) (X : centreAlg G) (v : SurfaceGroup g → Mat n) :
    omega τ (cenC τ θ X).1 v = omegaV θ fun x => ip (X : Mat n) (v x) := by
  have h1 : ∀ x (Y : Mat n), ip (X : Mat n) (Ad (τ.ev x) Y) = ip (X : Mat n) Y := fun x Y => by
    conv_lhs => rw [← ev_centre τ x X.2]
    exact ip_Ad _ _ _
  simp only [omega, omegaV, cenC_apply, ip_smul_left, h1, smul_eq_mul]

section Span

variable [NeZero g] {τ : Rep g G}

/-- A functional vanishing on the images of the generators is a common eigenvector of the algebra. -/
theorem eigen_of_mem_twistAlg (hL : LieFacts G) (hO : OmegaFacts τ) (hnd : Nondeg τ) {ℓ : H1 τ →ₗ[ℝ] ℝ}
    (hℓ : ∀ ψ : mcg g, ∀ v, ℓ (NT hL hO ψ v) = 0) {T : Module.End ℝ (H1 τ)} (hT : T ∈ twistAlg τ) :
    ∃ a : ℝ, ∀ v, ℓ (T v) = a * ℓ v := by
  induction hT using Algebra.adjoin_induction with
  | mem N hN =>
    obtain ⟨ψ, -, hN⟩ := hN
    exact ⟨0, fun v => by rw [eq_NT hL hO hnd hN, hℓ, zero_mul]⟩
  | algebraMap r => exact ⟨r, fun v => by rw [Module.algebraMap_end_apply, map_smul, smul_eq_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, fun v => by rw [LinearMap.add_apply, map_add, ha, hb, add_mul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, fun v => by rw [Module.End.mul_apply, ha, hb, mul_assoc]⟩

variable (hL : LieFacts G) (hO : OmegaFacts τ)

include hL in
/-- The rank-one operator `v ↦ ω(u, v) u` of a cocycle with values in a simple ideal. -/
theorem rankOne_mem_blockAlg {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) {u : Z1 τ}
    (hu : u ∈ Z1W τ W) : (omegaR hO u).smulRight ((B1 τ).mkQ u) ∈ blockAlg τ := by
  refine ⟨fun W' hW' v hv => ?_, 0, fun θ X hX v v' hv hv' => ?_⟩
  · refine ⟨omega τ u.1 v.1 • u, ?_, by
      rw [LinearMap.smulRight_apply, omegaR_mk, map_smul]⟩
    rcases eq_or_ne W W' with rfl | hne
    · exact (Z1W τ W).smul_mem _ hu
    · have h1 : omega τ u.1 v.1 = 0 := omega_eq_zero_of_perp fun x y k =>
        hL.orth W W' hW hW' hne _ (hu x) _ (hW'.1.2 k _ (hv y))
      rw [h1, zero_smul]; exact (Z1W τ W').zero_mem
  · have h1 : omega τ u.1 v.1 = 0 := omega_eq_zero_of_perp fun x y k => by
      rw [hv y]
      exact hL.orth_centre W hW _ (hu x) _ (centreAlg_stable k _ (Submodule.smul_mem _ _ hX))
    have h2 : v' = 0 := Subtype.ext (funext fun x => by
      rw [hv']; change (0 : ℝ) • X = 0; rw [zero_smul])
    rw [LinearMap.smulRight_apply, omegaR_mk, h1, zero_smul, h2, map_zero]

/-- The contraction of the central part of a cocycle with `θ`. -/
def contr (τ : Rep g G) (θ : RealHom g) : Z1 τ →ₗ[ℝ] centreAlg G where
  toFun u := omegaV θ fun x => projTo (centreAlg G) (u.1 x)
  map_add' u v := by
    rw [← omegaV_add]; congr 1; ext1 x; exact map_add _ _ _
  map_smul' r u := by
    rw [RingHom.id_apply, ← omegaV_smul]; congr 1; ext1 x; exact map_smul _ r _

/-- The operator `θ' X ↦ ω(θ, θ') θ X` on the central block. -/
def cenOp (τ : Rep g G) (θ : RealHom g) : Module.End ℝ (H1 τ) :=
  (B1 τ).liftQ ((B1 τ).mkQ ∘ₗ cenC τ θ ∘ₗ contr τ θ) fun u hu => by
    have h1 : contr τ θ u = 0 := by
      have h2 : ∀ x, projTo (centreAlg G) (u.1 x) = 0 := fun x => by
        have h3 := congrArg (fun v : Z1 τ => v.1 x) (cenZ_B1 τ hu)
        exact Subtype.ext h3
      change omegaV θ (fun x => projTo (centreAlg G) (u.1 x)) = 0
      simp only [h2, omegaV, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, h1, map_zero, map_zero]

omit [NeZero g] in
theorem cenOp_mk (θ : RealHom g) (u : Z1 τ) :
    cenOp τ θ ((B1 τ).mkQ u) = (B1 τ).mkQ (cenC τ θ (contr τ θ u)) := rfl

omit [NeZero g] in
theorem contr_cenC (θ θ' : RealHom g) (X : centreAlg G) :
    contr τ θ (cenC τ θ' X) = omegaV θ (fun x => θ' (Additive.ofMul x)) • X := by
  change omegaV θ (fun x => projTo (centreAlg G) (θ' (Additive.ofMul x) • (X : Mat n))) = _
  have h1 := map_omegaV (LinearMap.toSpanSingleton ℝ (centreAlg G) X) θ fun x => θ' (Additive.ofMul x)
  rw [LinearMap.toSpanSingleton_apply] at h1
  rw [h1]
  congr 1
  ext1 x
  rw [map_smul, projTo_coe]; rfl

omit [NeZero g] in
include hL in
theorem cenOp_mem_blockAlg (θ : RealHom g) : cenOp τ θ ∈ blockAlg τ := by
  let S : Module.End ℝ (RealHom g) :=
    { toFun := fun θ' => omegaV θ (fun x => θ' (Additive.ofMul x)) • θ
      map_add' := fun a b => by
        rw [← add_smul, ← omegaV_add]; rfl
      map_smul' := fun r a => by
        rw [RingHom.id_apply, smul_smul]
        congr 1
        exact omegaV_smul θ r fun x => a (Additive.ofMul x) }
  refine ⟨fun W hW u hu => ⟨0, (Z1W τ W).zero_mem, ?_⟩, S, fun θ' X hX u v hu hv => ?_⟩
  · have h1 : contr τ θ u = 0 := by
      have h2 : ∀ x, projTo (centreAlg G) (u.1 x) = 0 := fun x =>
        Subtype.ext (orthProj_centre_ideal hL hW (hu x))
      change omegaV θ (fun x => projTo (centreAlg G) (u.1 x)) = 0
      simp only [h2, omegaV, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [cenOp_mk, h1, map_zero]
  · have h1 : u = cenC τ θ' ⟨X, hX⟩ := Subtype.ext (funext hu)
    rw [cenOp_mk, h1, contr_cenC]
    congr 1
    refine Subtype.ext (funext fun x => ?_)
    rw [hv, cenC_apply]
    change θ _ • (_ • X) = (omegaV θ _ * θ _) • X
    rw [smul_smul, mul_comm]

/-- The component of a cocycle along a central vector is a homomorphism. -/
def compHom (τ : Rep g G) (u : Z1 τ) (X : centreAlg G) : RealHom g where
  toFun x := ip (X : Mat n) (u.1 (Additive.toMul x))
  map_zero' := by rw [toMul_zero, Z1.one, ip_zero_right]
  map_add' x y := by
    rw [toMul_add, Z1.mul, ip_add_right]
    congr 1
    conv_lhs => rw [← ev_centre τ (Additive.toMul x) X.2]
    exact ip_Ad _ _ _

/-- **The twists span.** A functional vanishing on the images of all infinitesimal twists is zero, if the
algebra of the twists is maximal and `ω` is nondegenerate. -/
theorem eq_zero_of_vanish (hnd : Nondeg τ) (halg : AlgebraTest τ) {ℓ : H1 τ →ₗ[ℝ] ℝ}
    (hℓ : ∀ ψ : mcg g, ∀ v, ℓ (NT hL hO ψ v) = 0) : ℓ = 0 := by
  have heig : ∀ T ∈ blockAlg τ, ∃ a : ℝ, ∀ v, ℓ (T v) = a * ℓ v := fun T hT =>
    eigen_of_mem_twistAlg hL hO hnd hℓ ((halg T).mpr hT)
  -- blocks with values in a simple ideal
  have hideal : ∀ W, IsSimpleIdeal G W → ∀ u ∈ Z1W τ W, ℓ ((B1 τ).mkQ u) = 0 := by
    intro W hW u hu
    by_contra hne
    obtain ⟨a, ha⟩ := heig _ (rankOne_mem_blockAlg hL hO hW hu)
    have h1 : ∀ v : Z1 τ, omega τ u.1 v.1 * ℓ ((B1 τ).mkQ u) = a * ℓ ((B1 τ).mkQ v) := fun v => by
      have h2 := ha ((B1 τ).mkQ v)
      rwa [LinearMap.smulRight_apply, omegaR_mk, map_smul, smul_eq_mul] at h2
    have ha0 : a = 0 := by
      have h2 := h1 u
      rw [omega_self hO, zero_mul] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_right hne
    have h3 : u ∈ B1 τ := hnd u fun v => by
      have h2 := h1 v
      rw [ha0, zero_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_right hne
    refine hne ?_
    rw [show (B1 τ).mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h3, map_zero]
  -- the central block
  have hcentre : ∀ (θ : RealHom g) (X : centreAlg G), ℓ ((B1 τ).mkQ (cenC τ θ X)) = 0 := by
    intro θ X
    by_contra hne
    obtain ⟨a, ha⟩ := heig _ (cenOp_mem_blockAlg hL θ)
    have h1 : ∀ θ' : RealHom g, omegaV θ (fun x => θ' (Additive.ofMul x)) * ℓ ((B1 τ).mkQ (cenC τ θ X)) =
        a * ℓ ((B1 τ).mkQ (cenC τ θ' X)) := fun θ' => by
      have h2 := ha ((B1 τ).mkQ (cenC τ θ' X))
      rwa [cenOp_mk, contr_cenC, map_smul, map_smul, map_smul, smul_eq_mul] at h2
    have hX : ip (X : Mat n) X ≠ 0 := fun h => hne (by
      have h2 : X = 0 := Subtype.ext (ip_self_eq_zero.mp h)
      rw [h2, map_zero, map_zero, map_zero])
    have hself : omegaV θ (fun x => θ (Additive.ofMul x)) = 0 := by
      have h2 := omega_self hO (cenC τ θ X)
      rw [omega_cenC] at h2
      have h3 := map_omegaV (LinearMap.mulRight ℝ (ip (X : Mat n) X)) θ fun x => θ (Additive.ofMul x)
      have h4 : (fun x => ip (X : Mat n) ((cenC τ θ X).1 x)) =
          fun x => LinearMap.mulRight ℝ (ip (X : Mat n) X) (θ (Additive.ofMul x)) := by
        ext1 x
        rw [cenC_apply, ip_smul_right]; rfl
      rw [h4, ← h3, LinearMap.mulRight_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_right hX
    have ha0 : a = 0 := by
      have h2 := h1 θ
      rw [hself, zero_mul] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_right hne
    have h3 : cenC τ θ X ∈ B1 τ := hnd _ fun v => by
      rw [omega_cenC]
      have h2 := h1 (compHom τ v X)
      rw [ha0, zero_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_right hne
    refine hne ?_
    rw [show (B1 τ).mkQ (cenC τ θ X) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h3, map_zero]
  -- the central part of a cocycle
  have hcen : ∀ u : Z1 τ, ℓ ((B1 τ).mkQ (cenZ τ τ u)) = 0 := by
    intro u
    let b := Module.finBasis ℝ (centreAlg G)
    let θ : Fin (finrank ℝ (centreAlg G)) → RealHom g := fun k =>
      { toFun := fun x => b.coord k (projTo (centreAlg G) (u.1 (Additive.toMul x)))
        map_zero' := by rw [toMul_zero, Z1.one, map_zero, map_zero]
        map_add' := fun x y => by
          rw [toMul_add, Z1.mul, map_add, map_add]
          congr 2
          exact Subtype.ext (orthProj_centre_Ad _ _) }
    have h1 : cenZ τ τ u = ∑ k, cenC τ (θ k) (b k) := by
      refine Subtype.ext (funext fun x => ?_)
      have h2 : ∀ s : Finset (Fin (finrank ℝ (centreAlg G))), (∑ k ∈ s, cenC τ (θ k) (b k) : Z1 τ).1 x =
          ((∑ k ∈ s, b.coord k (projTo (centreAlg G) (u.1 x)) • b k : centreAlg G) : Mat n) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ih,
            Submodule.coe_add]
          rfl
      rw [h2]
      have h3 := b.sum_repr (projTo (centreAlg G) (u.1 x))
      exact (congrArg Subtype.val h3).symm
    rw [h1, map_sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => hcentre _ _
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := (B1 τ).mkQ_surjective x
  rw [cocycle_decomposition hL τ u, map_add, map_sum, map_add, map_sum, hcen, zero_add]
  exact Finset.sum_eq_zero fun W _ => hideal W (mem_ideals.mp W.2) _ (projZ_mem τ _ u)

/-- An operator with vanishing matrix coefficients between the finite maps is zero. -/
theorem eq_zero_of_coeff (hnd : Nondeg τ) (halg : AlgebraTest τ) {M : Module.End ℝ (H1 τ)}
    (hM : ∀ ψ' ψ : mcg g, ∀ X, eT τ ψ' (M (betaT hL hO ψ X)) = 0) : M = 0 := by
  -- a class killed by all `e_c` is zero
  have h1 : ∀ x : H1 τ, (∀ ψ : mcg g, eT τ ψ x = 0) → x = 0 := by
    intro x hx
    obtain ⟨u, rfl⟩ := (B1 τ).mkQ_surjective x
    have h2 : omegaR hO u = 0 := eq_zero_of_vanish hL hO hnd halg fun ψ v => by
      obtain ⟨v, rfl⟩ := (B1 τ).mkQ_surjective v
      rw [NT_mk, map_neg, omegaR_mk, hO.antisymm, omega_twC, neg_neg]
      set Y := projTo (fixAlg (τ.ev (curve ψ))) (v.1 (curve ψ))
      have h3 := hx ψ
      rw [eT_mk] at h3
      rw [ip_comm, ← ip_orthProj_left _ _ Y.2, h3, ip_zero_left, neg_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr (hnd u fun v => ?_)
    exact LinearMap.congr_fun h2 ((B1 τ).mkQ v)
  have h2 : ∀ ψ : mcg g, ∀ X, M (betaT hL hO ψ X) = 0 := fun ψ X => h1 _ fun ψ' => hM ψ' ψ X
  refine LinearMap.ext fun x => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun ℓ => ?_
  have h3 : ℓ ∘ₗ M = 0 := eq_zero_of_vanish hL hO hnd halg fun ψ v => by
    change ℓ (M (-(betaT hL hO ψ _))) = 0
    rw [map_neg, h2, neg_zero, map_zero]
  exact LinearMap.congr_fun h3 x

end Span

end GoldmanDenseOrbits.Necessity
