-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Algebra.Generation
public import GoldmanDenseOrbits.Algebra.Projection

/-!
# The form on cohomology and the vectors of the twists

* `omegaH ρ`: the form `ω` on `V = H¹(S, 𝔤)`. It is nondegenerate on the top stratum.
* `projH ρ K`: the projection of `V` to the classes with values in a stable subspace `K`.
* `IsTw ρ x e w`: `w` is the twist vector of `e` along `x`, that is `ω (w, v) = -⟨e, v(x)⟩`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Cocycles -/

section Cocycle

variable {ρ : Rep g G}

theorem ev_mul (ρ : Rep g G) (x y : SurfaceGroup g) : ρ.ev (x * y) = ρ.ev x * ρ.ev y :=
  map_mul ρ.toSurfaceGroupHom x y

theorem ev_one (ρ : Rep g G) : ρ.ev 1 = 1 := map_one ρ.toSurfaceGroupHom

theorem ev_inv (ρ : Rep g G) (x : SurfaceGroup g) : ρ.ev x⁻¹ = (ρ.ev x)⁻¹ :=
  map_inv ρ.toSurfaceGroupHom x

theorem ev_pow (ρ : Rep g G) (x : SurfaceGroup g) (k : ℕ) : ρ.ev (x ^ k) = ρ.ev x ^ k :=
  map_pow ρ.toSurfaceGroupHom x k

theorem Z1.map_mul (u : Z1 ρ) (x y : SurfaceGroup g) : u.1 (x * y) = u.1 x + Ad (ρ.ev x) (u.1 y) :=
  u.2.2 x y

theorem Z1.map_one (u : Z1 ρ) : u.1 1 = 0 := by
  have h := Z1.map_mul u 1 1
  rw [mul_one, ev_one, Ad_one] at h
  exact left_eq_add.mp h

theorem Z1.map_inv (u : Z1 ρ) (x : SurfaceGroup g) : u.1 x = - Ad (ρ.ev x) (u.1 x⁻¹) := by
  have h := Z1.map_mul u x x⁻¹
  rw [mul_inv_cancel, Z1.map_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Fixed vectors pair to zero with coboundaries. -/
theorem ip_coboundary {h : G} {e : Mat n} (he : Ad h e = e) (X : Mat n) : ip e (Ad h X - X) = 0 := by
  rw [ip_sub_right, ip_comm, ip_Ad_left, Ad_inv_of_fix he, ip_comm, sub_self]

/-- The pairing of a fixed vector with the value of a cocycle is invariant under conjugation. -/
theorem ip_conj (u : Z1 ρ) (x y : SurfaceGroup g) {e : Mat n} (he : Ad (ρ.ev x) e = e) :
    ip (Ad (ρ.ev y) e) (u.1 (y * x * y⁻¹)) = ip e (u.1 x) := by
  have h1 : Ad (ρ.ev (y * x * y⁻¹)) (Ad (ρ.ev y) e) = Ad (ρ.ev y) e := by
    rw [← Ad_mul, ← ev_mul, inv_mul_cancel_right, ev_mul, Ad_mul, he]
  have h2 : u.1 (y * x * y⁻¹) = Ad (ρ.ev y) (u.1 x) -
      (Ad (ρ.ev (y * x * y⁻¹)) (u.1 y) - u.1 y) := by
    have h3 := Z1.map_mul u (y * x * y⁻¹) y
    rw [inv_mul_cancel_right, Z1.map_mul] at h3
    rw [sub_sub_eq_add_sub, eq_sub_iff_add_eq, ← h3, add_comm]
  rw [h2, ip_sub_right, ip_coboundary h1, sub_zero, ip_Ad]

end Cocycle

/-! ### The form on cohomology -/

section Form

variable (ρ : Rep g G)

/-- The class of a cocycle. -/
abbrev cls : Z1 ρ →ₗ[ℝ] H1 ρ := (B1 ρ).mkQ

theorem exists_section : ∃ s : H1 ρ →ₗ[ℝ] Z1 ρ, cls ρ ∘ₗ s = LinearMap.id :=
  (B1 ρ).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)

/-- A linear choice of cocycles. -/
def lift1 : H1 ρ →ₗ[ℝ] Z1 ρ := (exists_section ρ).choose

theorem cls_lift1 (v : H1 ρ) : cls ρ (lift1 ρ v) = v :=
  LinearMap.congr_fun (exists_section ρ).choose_spec v

theorem cls_surjective (v : H1 ρ) : ∃ u : Z1 ρ, cls ρ u = v := ⟨lift1 ρ v, cls_lift1 ρ v⟩

theorem cls_eq_zero {u : Z1 ρ} : cls ρ u = 0 ↔ u ∈ B1 ρ := Submodule.Quotient.mk_eq_zero _

/-- The chosen cocycle differs from the given one by a coboundary. -/
theorem lift1_cls (u : Z1 ρ) : ∃ X ∈ lieAlg G, ∀ x,
    (lift1 ρ (cls ρ u)).1 x = u.1 x + (Ad (ρ.ev x) X - X) := by
  have h : lift1 ρ (cls ρ u) - u ∈ B1 ρ := by
    rw [← cls_eq_zero, map_sub, cls_lift1, sub_self]
  obtain ⟨X, hX, h1⟩ := h
  refine ⟨X, hX, fun x => ?_⟩
  rw [← h1 x]
  simp

/-- The form `ω` on cohomology. -/
def omegaH : LinearMap.BilinForm ℝ (H1 ρ) :=
  (omegaForm ρ).compl₁₂ ((Z1 ρ).subtype ∘ₗ lift1 ρ) ((Z1 ρ).subtype ∘ₗ lift1 ρ)

/-! ### Projections -/

/-- The projection of cocycles to a stable subspace. -/
def projZ {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) : Module.End ℝ (Z1 ρ) where
  toFun u := ⟨fun x => orthProj K (u.1 x), fun x => hK.1 (orthProj_mem K _), fun x y => by
    change orthProj K (u.1 (x * y)) = orthProj K (u.1 x) + Ad (ρ.ev x) (orthProj K (u.1 y))
    rw [Z1.map_mul, map_add, Ad_orthProj hK.2]⟩
  map_add' u v := Subtype.ext (funext fun x => map_add (orthProj K) (u.1 x) (v.1 x))
  map_smul' r u := Subtype.ext (funext fun x => map_smul (orthProj K) r (u.1 x))

theorem projZ_apply {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (u : Z1 ρ) (x : SurfaceGroup g) :
    (projZ ρ hK u).1 x = orthProj K (u.1 x) := rfl

/-- The projection of cohomology to the classes with values in a stable subspace. -/
def projH {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) : Module.End ℝ (H1 ρ) :=
  (B1 ρ).mapQ (B1 ρ) (projZ ρ hK) (by
    rintro u ⟨X, -, h⟩
    refine ⟨orthProj K X, hK.1 (orthProj_mem K X), fun x => ?_⟩
    rw [projZ_apply, h, map_sub, Ad_orthProj hK.2])

theorem projH_cls {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (u : Z1 ρ) :
    projH ρ hK (cls ρ u) = cls ρ (projZ ρ hK u) := rfl

theorem projZ_of_mem {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) {u : Z1 ρ} (hu : ∀ x, u.1 x ∈ K) :
    projZ ρ hK u = u := Subtype.ext (funext fun x => orthProj_of_mem (hu x))

theorem projZ_mem {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (u : Z1 ρ) (x : SurfaceGroup g) :
    (projZ ρ hK u).1 x ∈ K := orthProj_mem K _

variable {ρ}

theorem omega_projZ {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (u v : Z1 ρ) :
    omega ρ (projZ ρ hK u).1 v.1 = omega ρ u.1 (projZ ρ hK v).1 := by
  simp only [omega, projZ_apply, ip_orthProj, Ad_orthProj hK.2]

theorem projH_projH {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (a : H1 ρ) :
    projH ρ hK (projH ρ hK a) = projH ρ hK a := by
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  rw [projH_cls, projH_cls, projZ_of_mem ρ hK (projZ_mem ρ hK u)]

/-! ### Twist vectors -/

variable (ρ)

/-- `w` is the vector of the twist by `e` along `x`. -/
def IsTw (x : SurfaceGroup g) (e : Mat n) (w : H1 ρ) : Prop :=
  ∀ v : Z1 ρ, omegaH ρ w (cls ρ v) = - ip e (v.1 x)

variable {ρ}

theorem IsTw.conj {x : SurfaceGroup g} {e : Mat n} {w : H1 ρ} (h : IsTw ρ x e w)
    (he : Ad (ρ.ev x) e = e) (y : SurfaceGroup g) : IsTw ρ (y * x * y⁻¹) (Ad (ρ.ev y) e) w :=
  fun v => by rw [h, ip_conj v x y he]

/-! ### Points of the top stratum -/

theorem omegaH_cls [NeZero g] (hO : OmegaFacts ρ) (u v : Z1 ρ) :
    omegaH ρ (cls ρ u) (cls ρ v) = omega ρ u.1 v.1 := by
  have hl : ∀ u u' v : Z1 ρ, cls ρ u = cls ρ u' → omega ρ u.1 v.1 = omega ρ u'.1 v.1 := by
    intro u u' v h
    have h1 := hO.left (u - u') ((Submodule.Quotient.eq _).mp h) v
    rw [← omegaForm_apply, Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    exact h1
  change omega ρ (lift1 ρ (cls ρ u)).1 (lift1 ρ (cls ρ v)).1 = _
  rw [hl _ u _ (cls_lift1 ρ _), hO.antisymm, hl _ v _ (cls_lift1 ρ _), ← hO.antisymm]

/-- What is used about a point of the top stratum. -/
structure SymplecticFacts [NeZero g] (ρ : Rep g G) : Prop where
  lie : LieFacts G
  omega : OmegaFacts ρ
  nondeg : ∀ u : Z1 ρ, (∀ v : Z1 ρ, GoldmanDenseOrbits.omega ρ u.1 v.1 = 0) → u ∈ B1 ρ

variable [NeZero g] (hS : SymplecticFacts ρ)

include hS

theorem SymplecticFacts.finite : FiniteDimensional ℝ (H1 ρ) :=
  have := hS.omega.finiteDimensional
  inferInstance

theorem SymplecticFacts.nd : ∀ a, (∀ b, omegaH ρ a b = 0) → a = 0 := by
  intro a h
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  exact (cls_eq_zero ρ).mpr (hS.nondeg u fun v => by rw [← omegaH_cls hS.omega]; exact h _)

theorem SymplecticFacts.antisymm (a b : H1 ρ) : omegaH ρ a b = - omegaH ρ b a := by
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  obtain ⟨v, rfl⟩ := cls_surjective ρ b
  rw [omegaH_cls hS.omega, omegaH_cls hS.omega]
  exact hS.omega.antisymm u v

/-- Classes are determined by their pairings with cocycles. -/
theorem SymplecticFacts.ext {a b : H1 ρ} (h : ∀ v : Z1 ρ, omegaH ρ a (cls ρ v) = omegaH ρ b (cls ρ v)) :
    a = b := by
  refine sub_eq_zero.mp (hS.nd _ fun c => ?_)
  obtain ⟨v, rfl⟩ := cls_surjective ρ c
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

/-- Operators are determined by their forms on cocycles. -/
theorem SymplecticFacts.op_ext {S T : Module.End ℝ (H1 ρ)}
    (h : ∀ u v : Z1 ρ, omegaH ρ (S (cls ρ u)) (cls ρ v) = omegaH ρ (T (cls ρ u)) (cls ρ v)) : S = T := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  exact hS.ext (h u)

omit hS

/-- The projections are symmetric for the form. -/
theorem omegaH_projH (hO : OmegaFacts ρ) {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (a b : H1 ρ) :
    omegaH ρ (projH ρ hK a) b = omegaH ρ a (projH ρ hK b) := by
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  obtain ⟨v, rfl⟩ := cls_surjective ρ b
  rw [projH_cls, projH_cls, omegaH_cls hO, omegaH_cls hO, omega_projZ]

include hS in
theorem IsTw.unique {x : SurfaceGroup g} {e : Mat n} {w w' : H1 ρ} (h : IsTw ρ x e w)
    (h' : IsTw ρ x e w') : w = w' := hS.ext fun v => by rw [h, h']

include hS in
theorem exists_isTw (x : SurfaceGroup g) {e : Mat n} (he : e ∈ fixAlg (ρ.ev x)) :
    ∃ w, IsTw ρ x e w := by
  have := hS.finite
  let f : H1 ρ →ₗ[ℝ] ℝ := (B1 ρ).liftQ
    (-(ipForm n e ∘ₗ LinearMap.proj x ∘ₗ (Z1 ρ).subtype)) (by
      rintro u ⟨X, -, h⟩
      have h1 : ip e (u.1 x) = 0 := by rw [h, ip_coboundary (mem_fixAlg.mp he).2]
      simpa using h1)
  obtain ⟨w, hw⟩ := exists_vec hS.nd f
  exact ⟨w, fun v => hw _⟩

end Form

end GoldmanDenseOrbits.MaximalAlgebra
