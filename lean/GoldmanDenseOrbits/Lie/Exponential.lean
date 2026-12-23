-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import GoldmanDenseOrbits.Lie.ClosedSubgroup
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The exponential map of a closed subgroup of the unitary group

The Lie algebra consists of the matrices whose exponential line lies in `G`. It is stable under the
adjoint action, consists of skew-Hermitian matrices, and its exponentials fill a neighbourhood of `1`.
Derivatives of conjugation along exponential lines are commutators.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The image of the group in the matrices -/

variable (G) in
/-- The elements of `G` as a monoid of matrices. -/
def matMonoid : Submonoid (Mat n) :=
  G.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype

theorem mem_matMonoid {A : Mat n} : A ∈ matMonoid G ↔ ∃ h : G, toMat h = A := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, h.2, rfl⟩

theorem isClosed_unitaryGroup :
    IsClosed ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) := by
  have h : ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) =
      {A : Mat n | A * star A = 1} := by
    ext A
    exact Matrix.mem_unitaryGroup_iff
  rw [h]
  exact isClosed_eq (continuous_id.mul continuous_star) continuous_const

theorem isClosed_matMonoid (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    IsClosed (matMonoid G : Set (Mat n)) :=
  isClosed_unitaryGroup.isClosedEmbedding_subtypeVal.isClosedMap _ hG

private theorem continuous_toMat : Continuous (toMat : G → Mat n) :=
  continuous_subtype_val.comp continuous_subtype_val

/-! ### Exponentials in the group -/

theorem exp_mul_exp_neg (X : Mat n) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, NormedSpace.exp_zero]

/-- The inverse of an exponential in `G` is the exponential of the negative. -/
theorem star_toMat_of_exp {h : G} {X : Mat n} (hX : toMat h = NormedSpace.exp X) :
    star (toMat h) = NormedSpace.exp (-X) := by
  calc star (toMat h) = star (toMat h) * (NormedSpace.exp X * NormedSpace.exp (-X)) := by
        rw [exp_mul_exp_neg, mul_one]
    _ = star (toMat h) * toMat h * NormedSpace.exp (-X) := by rw [hX, mul_assoc]
    _ = _ := by rw [star_mul_toMat, one_mul]

theorem exp_zsmul_mem (X : Mat n) (hX : NormedSpace.exp X ∈ matMonoid G) (m : ℤ) :
    NormedSpace.exp (m • X) ∈ matMonoid G := by
  obtain ⟨h, hh⟩ := mem_matMonoid.mp hX
  have hneg : NormedSpace.exp (-X) ∈ matMonoid G :=
    mem_matMonoid.mpr ⟨h⁻¹, by rw [toMat_inv, star_toMat_of_exp hh]⟩
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [natCast_zsmul, Matrix.exp_nsmul]
    exact pow_mem hX k
  · rw [neg_smul, natCast_zsmul, ← smul_neg, Matrix.exp_nsmul]
    exact pow_mem hneg k

open scoped Matrix.Norms.Operator in
/-- The matrices with exponential line in `G` already form a subspace, stable under commutators. -/
theorem lieAlg_facts (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    (∀ X, X ∈ lieAlg G ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ matMonoid G) ∧
      ∀ X ∈ lieAlg G, ∀ Y ∈ lieAlg G, X * Y - Y * X ∈ lieAlg G := by
  obtain ⟨V, hV, hb⟩ := exponential_lines (matMonoid G) (isClosed_matMonoid hG)
  have h : lieAlg G = V := by
    have h1 : {X : Mat n | ∀ t : ℝ, ∃ h : G, toMat h = NormedSpace.exp (t • X)} = V := by
      ext X
      exact (forall_congr' fun t => mem_matMonoid.symm).trans (hV X).symm
    rw [lieAlg, h1, Submodule.span_eq]
  rw [h]
  exact ⟨hV, hb⟩

theorem mem_lieAlg (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (X : Mat n) :
    X ∈ lieAlg G ↔ ∀ t : ℝ, ∃ h : G, toMat h = NormedSpace.exp (t • X) :=
  ((lieAlg_facts hG).1 X).trans (forall_congr' fun _ => mem_matMonoid)

theorem exp_Ad (h : G) (X : Mat n) :
    NormedSpace.exp (Ad h X) = toMat h * NormedSpace.exp X * star (toMat h) :=
  Matrix.exp_units_conj ⟨toMat h, star (toMat h), toMat_mul_star h, star_mul_toMat h⟩ X

theorem Ad_mem_lieAlg (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (h : G) (X : Mat n)
    (hX : X ∈ lieAlg G) : Ad h X ∈ lieAlg G := by
  rw [mem_lieAlg hG] at hX ⊢
  intro t
  obtain ⟨k, hk⟩ := hX t
  exact ⟨h * k * h⁻¹, by rw [← map_smul, exp_Ad, toMat_mul, toMat_mul, toMat_inv, hk]⟩

open scoped Matrix.Norms.Operator in
/-- Every element of `G` near `1` is the exponential of a small vector of the Lie algebra. -/
theorem exp_nhds (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    ∀ U ∈ 𝓝 (0 : Mat n), ∃ V ∈ 𝓝 (1 : G), ∀ h ∈ V, ∃ X ∈ lieAlg G, X ∈ U ∧
      toMat h = NormedSpace.exp X := by
  intro U hU
  have h1 := eventually_exists_exp (matMonoid G) (isClosed_matMonoid hG) exp_zsmul_mem (lieAlg G)
    (lieAlg_facts hG).1 hU
  have h2 : Tendsto (toMat : G → Mat n) (𝓝 1) (𝓝 1) := continuous_toMat.tendsto 1
  exact ⟨_, h2.eventually h1, fun h hh => hh (mem_matMonoid.mpr ⟨h, rfl⟩)⟩

/-! ### Derivatives along exponential lines -/

open scoped Matrix.Norms.Operator in
theorem hasDerivAt_exp_smul (X : Mat n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
  exact hasDerivAt_exp_line X

open scoped Matrix.Norms.Operator in
/-- The derivative of conjugation along an exponential line is the commutator. -/
theorem hasDerivAt_conj_exp (X Y : Mat n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)))
      (X * Y - Y * X) 0 := by
  exact hasDerivAt_conj_line X Y

theorem Ad_of_exp {h : G} {X : Mat n} (hX : toMat h = NormedSpace.exp X) (Y : Mat n) :
    Ad h Y = NormedSpace.exp X * Y * NormedSpace.exp (-X) := by
  rw [Ad_apply, star_toMat_of_exp hX, hX]

open scoped Matrix.Norms.Operator in
/-- A subspace stable under the adjoint action is stable under commutators with the Lie algebra. -/
theorem bracket_mem (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ Y ∈ W, Ad h Y ∈ W) {X Y : Mat n} (hX : X ∈ lieAlg G)
    (hY : Y ∈ W) : X * Y - Y * X ∈ W := by
  have hd := (hasDerivAt_conj_exp X Y).tendsto_slope_zero
  have hf : ∀ s : ℝ, NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)) ∈ W := fun s => by
    obtain ⟨h, hh⟩ := (mem_lieAlg hG X).mp hX s
    rw [← Ad_of_exp hh]
    exact hW h Y hY
  refine W.closed_of_finiteDimensional.mem_of_tendsto hd ?_
  exact .of_forall fun t => W.smul_mem _ (W.sub_mem (hf _) (hf _))

open scoped Matrix.Norms.Operator in
/-- A linear map that commutes with the adjoint action on `Y` commutes with commutators. -/
theorem map_bracket (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (T : Module.End ℝ (Mat n)) {X Y : Mat n} (hX : X ∈ lieAlg G)
    (hT : ∀ h : G, T (Ad h Y) = Ad h (T Y)) : T (X * Y - Y * X) = X * T Y - T Y * X := by
  have h1 := (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_conj_exp X Y)
  have h2 := hasDerivAt_conj_exp X (T Y)
  refine (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)).unique h2
  obtain ⟨h, hh⟩ := (mem_lieAlg hG X).mp hX s
  change NormedSpace.exp (s • X) * T Y * NormedSpace.exp (-(s • X)) =
    T (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)))
  rw [← Ad_of_exp hh, ← Ad_of_exp hh, hT]

open scoped Matrix.Norms.Operator in
/-- The Lie algebra consists of skew-Hermitian matrices. -/
theorem star_eq_neg (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {X : Mat n}
    (hX : X ∈ lieAlg G) : star X = -X := by
  refine (hasDerivAt_exp_smul (star X)).unique
    ((hasDerivAt_exp_smul (-X)).congr_of_eventuallyEq (.of_forall fun s => ?_))
  obtain ⟨h, hh⟩ := (mem_lieAlg hG X).mp hX s
  change NormedSpace.exp (s • star X) = NormedSpace.exp (s • -X)
  rw [smul_neg, ← star_toMat_of_exp hh, hh, NormedSpace.star_exp, star_smul, star_trivial s]

/-! ### Connected groups -/

/-- If `G` is connected, a matrix that commutes with the Lie algebra is fixed by the adjoint action. -/
theorem Ad_eq_of_commute (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) {X : Mat n} (hX : ∀ Y ∈ lieAlg G, Y * X = X * Y) (h : G) :
    Ad h X = X := by
  let K : Subgroup G :=
    { carrier := {k | Ad k X = X}
      one_mem' := Ad_one X
      mul_mem' := fun {a b} (ha : Ad a X = X) (hb : Ad b X = X) =>
        show Ad (a * b) X = X by rw [Ad_mul, hb, ha]
      inv_mem' := fun {a} (ha : Ad a X = X) =>
        show Ad a⁻¹ X = X by
          conv_lhs => rw [← ha, ← Ad_mul, inv_mul_cancel, Ad_one] }
  obtain ⟨V, hV, hVe⟩ := exp_nhds hG univ univ_mem
  have hVK : V ⊆ (K : Set G) := fun k hk => by
    obtain ⟨Y, hY, -, he⟩ := hVe k hk
    have h1 : Commute (NormedSpace.exp Y) X := Commute.exp_left (hX Y hY)
    change Ad k X = X
    rw [Ad_of_exp he, h1.eq, mul_assoc, exp_mul_exp_neg, mul_one]
  have ho : IsOpen (K : Set G) := K.isOpen_of_mem_nhds (mem_of_superset hV hVK)
  have hu : (K : Set G) = univ := IsClopen.eq_univ ⟨K.isClosed_of_isOpen ho, ho⟩ ⟨1, K.one_mem⟩
  exact (hu.symm ▸ mem_univ h : h ∈ (K : Set G))

end GoldmanDenseOrbits
