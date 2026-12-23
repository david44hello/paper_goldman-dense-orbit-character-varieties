-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.TorusGroup

/-!
# Elements near a generic element are conjugate into its torus

Every `M ∈ G` near a generic element `h` is `k s k⁻¹` with `s` in the torus of `h`, where `k` and `s`
depend analytically on the matrix `M`. This is the inverse function theorem for the map
`X ↦ exp Y · h exp H · exp (-Y)`, where `X = Y + H` is the splitting along the fixed Lie space.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator ContDiff

namespace GoldmanDenseOrbits.Span

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem analyticAt_exp (X : Mat n) : AnalyticAt ℝ (NormedSpace.exp : Mat n → Mat n) X :=
  NormedSpace.exp_analytic X

/-- The map `X ↦ exp Y · h exp H · exp (-Y) · h⁻¹` for `H` the projection of `X` to the fixed Lie space
and `Y = X - H`. -/
def conjMap (h : G) (X : Mat n) : Mat n :=
  NormedSpace.exp (X - orthProj (fixAlg h) X) * (toMat h * NormedSpace.exp (orthProj (fixAlg h) X)) *
    NormedSpace.exp (-(X - orthProj (fixAlg h) X)) * star (toMat h)

theorem conjMap_zero (h : G) : conjMap h 0 = 1 := by
  simp [conjMap, toMat_mul_star]

theorem analyticAt_conjMap (h : G) (X : Mat n) : AnalyticAt ℝ (conjMap h) X := by
  have h1 : AnalyticAt ℝ (fun X : Mat n => orthProj (fixAlg h) X) X :=
    (orthProj (fixAlg h)).toContinuousLinearMap.analyticAt X
  have h2 : AnalyticAt ℝ (fun X : Mat n => X - orthProj (fixAlg h) X) X := analyticAt_id.sub h1
  exact ((((analyticAt_exp _).comp h2).mul (analyticAt_const.mul ((analyticAt_exp _).comp h1))).mul
    ((analyticAt_exp _).comp h2.neg)).mul analyticAt_const

/-- The derivative of the conjugation map at zero. -/
theorem hasDerivAt_conjMap (h : G) (X : Mat n) :
    HasDerivAt (fun s : ℝ => conjMap h (s • X))
      ((X - orthProj (fixAlg h) X) + Ad h (orthProj (fixAlg h) X) -
        Ad h (X - orthProj (fixAlg h) X)) 0 := by
  set H := orthProj (fixAlg h) X with hH
  set Y := X - H with hY
  have h1 := hasDerivAt_exp_smul_zero Y
  have h2 := (hasDerivAt_exp_smul_zero H).const_mul (toMat h)
  have h3 := hasDerivAt_exp_smul_zero (-Y)
  have h4 := ((h1.mul h2).mul h3).mul_const (star (toMat h))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, Ad_apply, Pi.mul_apply]
    rw [add_mul, add_mul, mul_assoc Y, toMat_mul_star, mul_neg, neg_mul, mul_one, sub_eq_add_neg]
  · simp only [conjMap, map_smul, ← hH, ← smul_sub, ← hY, smul_neg, Pi.mul_apply]

/-- The orthogonal projection to a subspace fixes the subspace. -/
theorem orthProj_eq_self {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : orthProj W X = X := by
  have h1 := ip_sub_orthProj W X (W.sub_mem hX (orthProj_mem W X))
  exact (sub_eq_zero.mp (ip_self_eq_zero.mp h1)).symm

/-- The derivative is injective on the Lie algebra. -/
theorem conjMap_deriv_injective {h : G} {X : Mat n} (hX : X ∈ lieAlg G)
    (h0 : (X - orthProj (fixAlg h) X) + Ad h (orthProj (fixAlg h) X) -
        Ad h (X - orthProj (fixAlg h) X) = 0) : X = 0 := by
  set H := orthProj (fixAlg h) X with hH
  have hHm : H ∈ fixAlg h := orthProj_mem _ _
  have hAH : Ad h H = H := (mem_fixAlg.mp hHm).2
  have h1 : ip (Ad h (X - H)) H = ip (X - H) H := by
    have h2 := ip_Ad h (X - H) H
    rwa [hAH] at h2
  have h2 : H = 0 := by
    rw [← ip_self_eq_zero]
    have h3 : H = Ad h (X - H) - (X - H) := by
      rw [hAH] at h0
      rw [← sub_eq_zero, ← h0]
      abel
    calc ip H H = ip (Ad h (X - H) - (X - H)) H := by rw [← h3]
      _ = 0 := by rw [sub_eq_add_neg, ip_add_left, h1, ← neg_one_smul ℝ, ip_smul_left]; ring
  rw [h2, sub_zero, map_zero, add_zero, sub_eq_zero] at h0
  have h3 : X ∈ fixAlg h := mem_fixAlg.mpr ⟨hX, h0.symm⟩
  rw [← orthProj_eq_self h3, ← hH, h2]

/-- The orthogonal projection to the Lie algebra, with values in the Lie algebra. -/
def projLie (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Mat n →L[ℝ] lieAlg G :=
  ((orthProj (lieAlg G)).codRestrict (lieAlg G) fun X => orthProj_mem _ X).toContinuousLinearMap

theorem projLie_coe (X : lieAlg G) : projLie G (X : Mat n) = X :=
  Subtype.ext (orthProj_eq_self X.2)

/-- Near the identity an element of `G` is determined by its projection to the Lie algebra. -/
theorem exists_injOn_projLie (hL : LieFacts G) :
    ∃ V ∈ 𝓝 (1 : G), InjOn (fun k : G => projLie G (toMat k)) V := by
  let q : lieAlg G → lieAlg G := fun Z => projLie G (NormedSpace.exp (Z : Mat n))
  have he : HasStrictFDerivAt (NormedSpace.exp : Mat n → Mat n) (1 : Mat n →L[ℝ] Mat n) 0 :=
    hasStrictFDerivAt_exp_zero
  have hq : HasStrictFDerivAt q (ContinuousLinearEquiv.refl ℝ (lieAlg G) : lieAlg G →L[ℝ] lieAlg G) 0 := by
    have h1 := (projLie G).hasStrictFDerivAt.comp (0 : lieAlg G)
      (HasStrictFDerivAt.comp (0 : lieAlg G) (f := (lieAlg G).subtypeL) (by rw [map_zero]; exact he)
        (lieAlg G).subtypeL.hasStrictFDerivAt)
    refine h1.congr_fderiv ?_
    ext1 X
    exact projLie_coe X
  have hO : (hq.toOpenPartialHomeomorph q).source ∈ 𝓝 (0 : lieAlg G) :=
    (hq.toOpenPartialHomeomorph q).open_source.mem_nhds hq.mem_toOpenPartialHomeomorph_source
  have hinj : InjOn q (hq.toOpenPartialHomeomorph q).source := (hq.toOpenPartialHomeomorph q).injOn
  rw [nhds_subtype_eq_comap, mem_comap] at hO
  obtain ⟨O', hO', hsub⟩ := hO
  obtain ⟨V, hV, hV'⟩ := hL.exp_nhds O' hO'
  refine ⟨V, hV, fun a ha b hb hab => ?_⟩
  obtain ⟨X, hX, hXO, hXe⟩ := hV' a ha
  obtain ⟨Y, hY, hYO, hYe⟩ := hV' b hb
  have h1 : (⟨X, hX⟩ : lieAlg G) = ⟨Y, hY⟩ := by
    refine hinj (hsub hXO) (hsub hYO) ?_
    change projLie G (NormedSpace.exp X) = projLie G (NormedSpace.exp Y)
    rw [← hXe, ← hYe]
    exact hab
  have h2 : X = Y := congrArg Subtype.val h1
  apply toMat_injective
  rw [hXe, hYe, h2]

theorem hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {q : E → F} {A : E →L[ℝ] F} (h : HasFDerivAt q A 0)
    (x : E) : HasDerivAt (fun s : ℝ => q (s • x)) (A x) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => s • x) (by simpa using h) h1

/-- The conjugation map in the coordinates of the Lie algebra is a local diffeomorphism at zero. -/
theorem exists_equiv_hasFDerivAt (hL : LieFacts G) (h : G) :
    ∃ e : lieAlg G ≃L[ℝ] lieAlg G,
      HasFDerivAt (fun X : lieAlg G => projLie G (conjMap h (X : Mat n)))
        (e : lieAlg G →L[ℝ] lieAlg G) 0 := by
  let q : lieAlg G → lieAlg G := fun X => projLie G (conjMap h (X : Mat n))
  have hq : AnalyticAt ℝ q 0 := ((projLie G).analyticAt _).comp
    ((analyticAt_conjMap h _).comp ((lieAlg G).subtypeL.analyticAt 0))
  have hd := hq.differentiableAt.hasFDerivAt
  have hA : ∀ X : lieAlg G, fderiv ℝ q 0 X = 0 → X = 0 := by
    intro X hX
    have h2 : HasDerivAt (fun s : ℝ => q (s • X)) (fderiv ℝ q 0 X) 0 := hasDerivAt_comp_line hd X
    have h3 : HasDerivAt (fun s : ℝ => q (s • X)) _ 0 :=
      (projLie G).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_conjMap h (X : Mat n))
    have h4 := h2.unique h3
    rw [hX] at h4
    have hP : orthProj (fixAlg h) (X : Mat n) ∈ lieAlg G := (mem_fixAlg.mp (orthProj_mem _ _)).1
    have h5 := (lieAlg G).sub_mem ((lieAlg G).add_mem ((lieAlg G).sub_mem X.2 hP) (hL.ad_mem h _ hP))
      (hL.ad_mem h _ ((lieAlg G).sub_mem X.2 hP))
    have h6 := projLie_coe ⟨_, h5⟩
    refine Subtype.ext (conjMap_deriv_injective (h := h) X.2 ?_)
    exact congrArg Subtype.val (h6.symm.trans h4.symm)
  have hinj : Function.Injective ((fderiv ℝ q 0 : lieAlg G →L[ℝ] lieAlg G) : lieAlg G →ₗ[ℝ] lieAlg G) :=
    (injective_iff_map_eq_zero _).mpr hA
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  refine hd.congr_fderiv ?_
  ext1 X
  rfl

/-- **Local conjugation into the torus**, analytic in the matrix. -/
theorem exists_local_conj (hL : LieFacts G) {h : G} (hg : IsGenericElt h) :
    ∃ κ σ : Mat n → Mat n, AnalyticAt ℝ κ (toMat h) ∧ AnalyticAt ℝ σ (toMat h) ∧
      κ (toMat h) = 1 ∧ σ (toMat h) = toMat h ∧
      ∀ᶠ M in 𝓝 h, ∃ k : G, ∃ s ∈ cyc h, toMat k = κ (toMat M) ∧ toMat s = σ (toMat M) ∧
        M = k * s * k⁻¹ := by
  obtain ⟨e, he⟩ := exists_equiv_hasFDerivAt hL h
  set q : lieAlg G → lieAlg G := fun X => projLie G (conjMap h (X : Mat n)) with hqdef
  have hq : ContDiffAt ℝ ω q 0 := AnalyticAt.contDiffAt (((projLie G).analyticAt _).comp
    ((analyticAt_conjMap h _).comp ((lieAlg G).subtypeL.analyticAt 0)))
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hq0 : q 0 = projLie G (toMat h * star (toMat h)) := by
    change projLie G (conjMap h ((0 : lieAlg G) : Mat n)) = _
    rw [Submodule.coe_zero, conjMap_zero, toMat_mul_star]
  let L := hq.localInverse he hω
  have hL0 : L (q 0) = 0 := hq.localInverse_apply_image he hω
  have hLan : AnalyticAt ℝ L (q 0) := (hq.to_localInverse he hω).analyticAt
  have hLinv : ∀ᶠ y in 𝓝 (q 0), q (L y) = y := (hq.hasStrictFDerivAt' he hω).eventually_right_inverse
  let Z : Mat n → Mat n := fun M => (L (projLie G (M * star (toMat h))) : Mat n)
  have hZ0 : Z (toMat h) = 0 := by
    change ((L (projLie G (toMat h * star (toMat h)))) : Mat n) = 0
    rw [← hq0, hL0]; rfl
  have hp : AnalyticAt ℝ (fun M : Mat n => projLie G (M * star (toMat h))) (toMat h) :=
    ((projLie G).analyticAt _).comp (analyticAt_id.mul analyticAt_const)
  have hZan : AnalyticAt ℝ Z (toMat h) := ((lieAlg G).subtypeL.analyticAt _).comp
    (AnalyticAt.comp (g := L) (by rw [← hq0]; exact hLan) hp)
  have hPan : AnalyticAt ℝ (fun M => orthProj (fixAlg h) (Z M)) (toMat h) :=
    ((orthProj (fixAlg h)).toContinuousLinearMap.analyticAt _).comp hZan
  refine ⟨fun M => NormedSpace.exp (Z M - orthProj (fixAlg h) (Z M)),
    fun M => toMat h * NormedSpace.exp (orthProj (fixAlg h) (Z M)),
    (analyticAt_exp _).comp (hZan.sub hPan), analyticAt_const.mul ((analyticAt_exp _).comp hPan),
    by simp [hZ0], by simp [hZ0], ?_⟩
  obtain ⟨V, hV, hinj⟩ := exists_injOn_projLie hL
  obtain ⟨V', hV', hVV'⟩ : ∃ V' ∈ 𝓝 (1 : Mat n), (toMat : G → Mat n) ⁻¹' V' ⊆ V := by
    have h1 := isEmbedding_toMat.nhds_eq_comap (1 : G)
    rw [h1, mem_comap] at hV
    exact hV
  have hc1 : ContinuousAt (fun M : G => conjMap h (Z (toMat M))) h := by
    refine ContinuousAt.comp (f := fun M : G => Z (toMat M)) (analyticAt_conjMap h _).continuousAt ?_
    exact ContinuousAt.comp (g := Z) hZan.continuousAt continuous_toMat.continuousAt
  have h1 : ∀ᶠ M in 𝓝 h, conjMap h (Z (toMat M)) ∈ V' :=
    hc1.eventually_mem (by rw [hZ0, conjMap_zero]; exact hV')
  have h2 : ∀ᶠ M in 𝓝 h, M * h⁻¹ ∈ V :=
    (continuous_id.mul continuous_const).continuousAt.eventually_mem (by simpa using hV)
  have h3 : ∀ᶠ M : G in 𝓝 h, q (L (projLie G (toMat M * star (toMat h)))) =
      projLie G (toMat M * star (toMat h)) := by
    have h4 : ContinuousAt (fun M : G => projLie G (toMat M * star (toMat h))) h :=
      ContinuousAt.comp (f := (toMat : G → Mat n)) hp.continuousAt continuous_toMat.continuousAt
    refine h4.eventually (p := fun y => q (L y) = y) ?_
    change ∀ᶠ y in 𝓝 (projLie G (toMat h * star (toMat h))), q (L y) = y
    rw [← hq0]
    exact hLinv
  filter_upwards [h1, h2, h3] with M hM1 hM2 hM3
  have hZM : Z (toMat M) ∈ lieAlg G := Submodule.coe_mem _
  have hH : orthProj (fixAlg h) (Z (toMat M)) ∈ fixAlg h := orthProj_mem _ _
  have hY : Z (toMat M) - orthProj (fixAlg h) (Z (toMat M)) ∈ lieAlg G :=
    Submodule.sub_mem _ hZM (mem_fixAlg.mp hH).1
  obtain ⟨k, hk⟩ := (hL.mem_iff _).mp hY 1
  rw [one_smul] at hk
  obtain ⟨t, ht, hte⟩ := hg.exists_exp hH
  refine ⟨k, h * t, mul_mem (self_mem_cyc h) ht, hk, by rw [toMat_mul, hte], ?_⟩
  have hkinv : toMat k⁻¹ = NormedSpace.exp (-(Z (toMat M) - orthProj (fixAlg h) (Z (toMat M)))) := by
    set Y := Z (toMat M) - orthProj (fixAlg h) (Z (toMat M))
    have h5 : NormedSpace.exp Y * NormedSpace.exp (-Y) = 1 := by
      rw [← exp_add_of_mul_eq (by simp), add_neg_cancel, NormedSpace.exp_zero]
    calc toMat k⁻¹ = toMat k⁻¹ * (toMat k * NormedSpace.exp (-Y)) := by rw [hk, h5, mul_one]
      _ = _ := by rw [← mul_assoc, ← toMat_mul, inv_mul_cancel, toMat_one, one_mul]
  have hg1 : toMat (k * (h * t) * k⁻¹ * h⁻¹) = conjMap h (Z (toMat M)) := by
    rw [toMat_mul, toMat_mul, toMat_mul, toMat_mul, hkinv, hk, hte, toMat_inv]
    rfl
  have h6 : k * (h * t) * k⁻¹ * h⁻¹ = M * h⁻¹ := by
    refine hinj (hVV' (by rw [mem_preimage, hg1]; exact hM1)) hM2 ?_
    change projLie G (toMat (k * (h * t) * k⁻¹ * h⁻¹)) = projLie G (toMat (M * h⁻¹))
    rw [hg1, toMat_mul M, toMat_inv]
    exact hM3
  exact (mul_right_cancel h6).symm

end GoldmanDenseOrbits.Span
