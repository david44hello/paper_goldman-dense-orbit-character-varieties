-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import GoldmanDenseOrbits.Chart.Calculus

/-!
# The group near the identity

* `compactSpace_of_isClosed`: a closed subgroup of the unitary group is compact.
* `expG`: the exponential of a vector of the Lie algebra as an element of `G`.
* `exists_log`: an analytic logarithm near the identity matrix.
* `hasDerivAt_mem_lieAlg`: right logarithmic derivatives of curves in `G` lie in the Lie algebra.
* `analyticAt_iff_entries`, `analyticAt_word`: analytic families and words.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Chart

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The matrix of a group element -/

theorem isInducing_toMat : Topology.IsInducing (toMat : G → Mat n) :=
  Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal

theorem continuous_toMat : Continuous (toMat : G → Mat n) := isInducing_toMat.continuous

theorem toMat_injective : Function.Injective (toMat : G → Mat n) :=
  Subtype.val_injective.comp Subtype.val_injective

/-- The unitary group is compact. -/
theorem isCompact_unitaryGroup :
    IsCompact ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h2 : IsClosed ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) := by
    have h3 : ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) =
        {A | A * star A = 1} := Set.ext fun A => Matrix.mem_unitaryGroup_iff
    rw [h3]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  refine h1.of_isClosed_subset h2 fun A hA => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary hA i j

/-- A closed subgroup of the unitary group is compact. -/
theorem compactSpace_of_isClosed (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    CompactSpace G := by
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    isCompact_iff_compactSpace.mp isCompact_unitaryGroup
  exact isCompact_iff_compactSpace.mp hG.isCompact

/-- Taking adjoints, as a continuous linear map. -/
def starL (n : ℕ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r X => by simp }

@[simp] theorem starL_apply (X : Mat n) : starL n X = star X := rfl

/-- An entry, as a continuous linear map. -/
def entryL (j k : Fin n) : Mat n →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X j k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem entryL_apply (j k : Fin n) (X : Mat n) : entryL j k X = X j k := rfl

/-- A matrix-valued map is analytic exactly when its entries are. -/
theorem analyticAt_iff_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat n}
    {x : E} : AnalyticAt ℝ f x ↔ ∀ j k, AnalyticAt ℝ (fun y => f y j k) x := by
  constructor
  · intro h j k
    exact ((entryL j k).analyticAt _).comp h
  · intro h
    let e : (Fin n → Fin n → ℂ) →L[ℝ] Mat n :=
      LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
    have h1 : AnalyticAt ℝ (fun y => fun j k => f y j k) x :=
      analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mpr fun k => h j k
    exact (e.analyticAt _).comp h1

/-! ### Exponential and logarithm -/

theorem analyticAt_expMat (X : Mat n) : AnalyticAt ℝ (NormedSpace.exp : Mat n → Mat n) X :=
  NormedSpace.exp_analytic X

theorem hasFDerivAt_expMat_zero :
    HasFDerivAt (NormedSpace.exp : Mat n → Mat n) (ContinuousLinearMap.id ℝ (Mat n)) 0 :=
  hasFDerivAt_exp_zero

theorem hasDerivAt_exp_smul (X : Mat n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- An analytic logarithm near the identity matrix. -/
theorem exists_log (n : ℕ) : ∃ L : Mat n → Mat n, AnalyticAt ℝ L 1 ∧ L 1 = 0 ∧
    HasFDerivAt L (ContinuousLinearMap.id ℝ (Mat n)) 1 ∧
    (∀ᶠ X in 𝓝 0, L (NormedSpace.exp X) = X) ∧ ∀ᶠ A in 𝓝 1, NormedSpace.exp (L A) = A := by
  obtain ⟨L, hL, hL0, hl, hr⟩ := exists_local_inverse (analyticAt_expMat (0 : Mat n))
    hasFDerivAt_expMat_zero Function.bijective_id
  rw [NormedSpace.exp_zero] at hL hL0 hr
  refine ⟨L, hL, hL0, ?_, hl, hr⟩
  have h2 : HasFDerivAt L (fderiv ℝ L 1) (NormedSpace.exp (0 : Mat n)) := by
    rw [NormedSpace.exp_zero]; exact hL.differentiableAt.hasFDerivAt
  have h3 := h2.comp (0 : Mat n) hasFDerivAt_expMat_zero
  have h4 : HasFDerivAt (L ∘ NormedSpace.exp) (ContinuousLinearMap.id ℝ (Mat n)) 0 :=
    (hasFDerivAt_id (0 : Mat n)).congr_of_eventuallyEq hl
  exact hL.differentiableAt.hasFDerivAt.congr_fderiv
    ((ContinuousLinearMap.comp_id _).symm.trans (h3.unique h4))

open Classical in
/-- The exponential of a matrix as an element of `G`, where it lies in `G`. -/
def expG (X : Mat n) : G := if h : ∃ k : G, toMat k = NormedSpace.exp X then h.choose else 1

theorem toMat_expG (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) :
    toMat (expG X : G) = NormedSpace.exp X := by
  have h : ∃ k : G, toMat k = NormedSpace.exp X := by
    simpa using (hL.mem_iff X).mp hX 1
  rw [expG, dite_eq_left h]
  exact h.choose_spec

theorem expG_zero (hL : LieFacts G) : (expG (0 : Mat n) : G) = 1 :=
  toMat_injective (by rw [toMat_expG hL (Submodule.zero_mem _), NormedSpace.exp_zero, toMat_one])

theorem continuous_expG (hL : LieFacts G) : Continuous fun X : lieAlg G => (expG (X : Mat n) : G) := by
  rw [isInducing_toMat.continuous_iff]
  have h : (toMat ∘ fun X : lieAlg G => (expG (X : Mat n) : G)) =
      fun X : lieAlg G => NormedSpace.exp (X : Mat n) := funext fun X => toMat_expG hL X.2
  rw [h]
  exact (NormedSpace.exp_continuous (𝔸 := Mat n)).comp continuous_subtype_val

/-- Near the identity the logarithm of a group element lies in the Lie algebra. -/
theorem eventually_log_mem (hL : LieFacts G) {L : Mat n → Mat n}
    (h : ∀ᶠ X in 𝓝 0, L (NormedSpace.exp X) = X) :
    ∀ᶠ k : G in 𝓝 1, L (toMat k) ∈ lieAlg G ∧ expG (L (toMat k)) = k := by
  obtain ⟨V, hV, h1⟩ := hL.exp_nhds _ h
  filter_upwards [hV] with k hk
  obtain ⟨X, hX, hXU, hkX⟩ := h1 k hk
  have h2 : L (toMat k) = X := by rw [hkX]; exact hXU
  rw [h2]
  exact ⟨hX, toMat_injective (by rw [toMat_expG hL hX, hkX])⟩

/-- Right logarithmic derivatives of curves in the group lie in the Lie algebra. -/
theorem hasDerivAt_mem_lieAlg (hL : LieFacts G) {c : ℝ → G} {v : Mat n} {t : ℝ}
    (h : HasDerivAt (fun s => toMat (c s)) v t) : v * star (toMat (c t)) ∈ lieAlg G := by
  obtain ⟨L, hLa, hL1, hLd, hl, -⟩ := exists_log n
  have h1 : HasDerivAt (fun s => toMat (c s * (c t)⁻¹)) (v * star (toMat (c t))) t := by
    simp only [toMat_mul, toMat_inv]
    exact h.mul_const _
  have h2 : HasDerivAt (fun s => L (toMat (c s * (c t)⁻¹))) (v * star (toMat (c t))) t := by
    have h3 : HasFDerivAt L (ContinuousLinearMap.id ℝ (Mat n)) (toMat (c t * (c t)⁻¹)) := by
      rw [mul_inv_cancel, toMat_one]; exact hLd
    exact h3.comp_hasDerivAt t h1
  have h4 : ∀ᶠ s in 𝓝 t, L (toMat (c s * (c t)⁻¹)) ∈ lieAlg G := by
    have h5 : Tendsto (fun s => c s * (c t)⁻¹) (𝓝 t) (𝓝 1) := by
      rw [isInducing_toMat.tendsto_nhds_iff, toMat_one]
      have h6 := h1.continuousAt.tendsto
      rwa [mul_inv_cancel, toMat_one] at h6
    exact (h5.eventually (eventually_log_mem hL hl)).mono fun s hs => hs.1
  refine (lieAlg G).closed_of_finiteDimensional.mem_of_tendsto h2.tendsto_slope ?_
  filter_upwards [h4.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module]
  refine (lieAlg G).smul_mem _ ((lieAlg G).sub_mem hs ?_)
  rw [mul_inv_cancel, toMat_one, hL1]
  exact Submodule.zero_mem _

/-- The Lie algebra consists of skew-Hermitian matrices. -/
theorem star_eq_neg (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) : star X = -X := by
  have h1 := hasDerivAt_exp_smul X
  have h2 : HasDerivAt (fun t : ℝ => star (NormedSpace.exp (t • X))) (star X) 0 :=
    (starL n).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 := h1.mul h2
  have h4 : ((fun t : ℝ => NormedSpace.exp (t • X)) * fun t : ℝ => star (NormedSpace.exp (t • X))) =
      fun _ => 1 := by
    funext t
    obtain ⟨k, hk⟩ := (hL.mem_iff X).mp hX t
    rw [Pi.mul_apply, ← hk, toMat_mul_star]
  rw [h4] at h3
  have h5 := h3.unique (hasDerivAt_const (0 : ℝ) (1 : Mat n))
  simp only [zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul] at h5
  exact eq_neg_of_add_eq_zero_right h5

/-! ### Words -/

/-- The value of a word on an analytic family of tuples is analytic. -/
theorem analyticAt_word {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → S → G} {x : E}
    (h : ∀ s, AnalyticAt ℝ (fun y => toMat (f y s)) x) (w : FreeGroup S) :
    AnalyticAt ℝ (fun y => toMat (FreeGroup.lift (f y) w)) x := by
  induction w using FreeGroup.induction_on with
  | one => simpa using analyticAt_const
  | of s => simpa using h s
  | inv_of s hs =>
    simp only [map_inv, toMat_inv]
    exact ((starL n).analyticAt _).comp hs
  | mul a b ha hb =>
    simp only [map_mul, toMat_mul]
    exact ha.mul hb

theorem ev_mk (ρ : Rep g G) (w : FreeGroup (Gen g)) :
    ρ.ev (PresentedGroup.mk {relator g} w) = FreeGroup.lift ρ.val w := ρ.toSurfaceGroupHom_mk w

theorem ev_of (ρ : Rep g G) (s : Gen g) : ρ.ev (PresentedGroup.of s) = ρ.val s := by
  have h := ev_mk ρ (FreeGroup.of s)
  rw [FreeGroup.lift_apply_of] at h
  exact h

theorem ev_mul (ρ : Rep g G) (x y : SurfaceGroup g) : ρ.ev (x * y) = ρ.ev x * ρ.ev y :=
  map_mul _ _ _

theorem ev_inv (ρ : Rep g G) (x : SurfaceGroup g) : ρ.ev x⁻¹ = (ρ.ev x)⁻¹ :=
  map_inv _ _

/-- The value at an element of the surface group is analytic along an analytic family. -/
theorem analyticAt_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → Rep g G} {x : E}
    (h : ∀ s, AnalyticAt ℝ (fun y => toMat ((φ y).val s)) x) (z : SurfaceGroup g) :
    AnalyticAt ℝ (fun y => toMat ((φ y).ev z)) x := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ z
  simp only [ev_mk]
  exact analyticAt_word h w

end GoldmanDenseOrbits.Chart
