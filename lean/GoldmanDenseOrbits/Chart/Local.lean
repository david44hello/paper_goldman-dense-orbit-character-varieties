-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Chart.Slice

/-!
# Representations near a point of the top stratum

Inside a slice the relation is a submersion to the complement of the centre. Its zero set is parametrized
by the implicit function theorem. On this set the relation holds exactly: the logarithmic derivative of the
relator is orthogonal to the centre, and its projection vanishes, so the relator is constant.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Chart

variable {n g e d : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The derivative of a word along a family -/

/-- The derivative of a word along a curve of tuples is the cocycle of the logarithmic derivatives. -/
theorem hasDerivAt_word {S : Type*} {c : ℝ → S → G} {v : S → Mat n} {t : ℝ}
    (hv : ∀ s, star (v s) = -v s)
    (h : ∀ s, HasDerivAt (fun r => toMat (c r s)) (v s * toMat (c t s)) t) (w : FreeGroup S) :
    HasDerivAt (fun r => toMat (FreeGroup.lift (c r) w))
      (fc (c t) v w * toMat (FreeGroup.lift (c t) w)) t := by
  induction w using FreeGroup.induction_on with
  | one =>
    simp only [map_one, toMat_one, fc_one, zero_mul]
    exact hasDerivAt_const t (1 : Mat n)
  | of s => simpa using h s
  | inv_of s hs =>
    have h1 : HasDerivAt (fun r => star (toMat (c r s))) (star (v s * toMat (c t s))) t :=
      (starL n).hasFDerivAt.comp_hasDerivAt t (h s)
    simp only [map_inv, toMat_inv, FreeGroup.lift_apply_of]
    refine h1.congr_deriv ?_
    rw [fc_inv, fc_of, FreeGroup.lift_apply_of, star_mul, hv, Ad_apply, toMat_inv, star_star, mul_neg,
      neg_mul, mul_assoc _ (toMat (c t s)), toMat_mul_star, mul_one]
  | mul x y hx hy =>
    simp only [map_mul, toMat_mul]
    refine (hx.mul hy).congr_deriv ?_
    rw [fc_mul, Ad_apply, add_mul]
    congr 1
    · rw [mul_assoc]
    · simp only [mul_assoc]
      rw [← mul_assoc (star _) (toMat _), star_mul_toMat, one_mul]

/-- A differentiable curve of tuples has logarithmic derivatives in the Lie algebra, and the derivative
of the relator is orthogonal to the centre. -/
theorem exists_relator_deriv (hL : LieFacts G) {c : ℝ → Gen g → G} {v : Gen g → Mat n} {t : ℝ}
    (h : ∀ s, HasDerivAt (fun r => toMat (c r s)) (v s) t) :
    ∃ w ∈ ssAlg G, HasDerivAt (fun r => toMat (FreeGroup.lift (c r) (relator g)))
      (w * toMat (FreeGroup.lift (c t) (relator g))) t := by
  have h1 : ∀ s, v s * star (toMat (c t s)) ∈ lieAlg G := fun s =>
    hasDerivAt_mem_lieAlg (c := fun r => c r s) (v := v s) (t := t) hL (h s)
  have h2 : ∀ s, HasDerivAt (fun r => toMat (c r s)) (v s * star (toMat (c t s)) * toMat (c t s)) t := by
    intro s
    rw [mul_assoc, star_mul_toMat, mul_one]
    exact h s
  exact ⟨fc (c t) (fun s => v s * star (toMat (c t s))) (relator g), fc_relator_mem hL (c t) h1,
    hasDerivAt_word (c := c) (v := fun s => v s * star (toMat (c t s))) (t := t)
      (fun s => star_eq_neg hL (h1 s)) h2 (relator g)⟩

/-! ### The relation is constant on the zero set of its projection -/

theorem exists_projL_bound (W : Submodule ℝ (Mat n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X, ‖projL W X‖ ≤ C * ‖X‖ := by
  obtain ⟨C, hC, h⟩ := (projL W).bound
  exact ⟨C, hC, h⟩

/-- A family of matrices near the identity whose logarithmic derivatives lie in `W` and whose projection
to `W` is constant is constant. -/
theorem eq_one_of_proj {W : Submodule ℝ (Mat n)} {f : (Fin d → ℝ) → Mat n} {r C : ℝ} (hr : 0 < r)
    (hC : ∀ X, ‖projL W X‖ ≤ C * ‖X‖) (hC0 : 0 ≤ C)
    (hf : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r, DifferentiableAt ℝ f y) (h0 : f 0 = 1)
    (hW : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r, ∀ z : Fin d → ℝ, ∃ w ∈ W,
      HasDerivAt (fun t : ℝ => f (y + t • z)) (w * f y) 0)
    (hproj : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r, projL W (f y - 1) = 0)
    (hsmall : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r, C * ‖f y - 1‖ ≤ 1 / 2) :
    ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r, f y = 1 := by
  have hderiv : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) r,
      HasFDerivAt f (0 : (Fin d → ℝ) →L[ℝ] Mat n) y := by
    intro y hy
    have h1 := (hf y hy).hasFDerivAt
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    obtain ⟨w, hw, h2⟩ := hW y hy z
    have h3 : HasDerivAt (fun t : ℝ => y + t • z) z 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add y
      rw [one_smul] at h
      exact h
    have h4 : HasDerivAt (fun t : ℝ => f (y + t • z)) (fderiv ℝ f y z) 0 := by
      have h5 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • z) := by rwa [zero_smul, add_zero]
      exact h5.comp_hasDerivAt (0 : ℝ) h3
    -- the projection of the derivative vanishes
    have h6 : projL W (w * f y) = 0 := by
      have h7 : HasDerivAt (fun t : ℝ => projL W (f (y + t • z) - 1)) (projL W (w * f y)) 0 :=
        (projL W).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.sub_const 1)
      have h8 : (fun t : ℝ => projL W (f (y + t • z) - 1)) =ᶠ[𝓝 0] fun _ => 0 := by
        have h9 : Tendsto (fun t : ℝ => y + t • z) (𝓝 0) (𝓝 y) := by
          simpa using h3.continuousAt.tendsto
        filter_upwards [h9.eventually (Metric.isOpen_ball.mem_nhds hy)] with t ht using hproj _ ht
      exact (h7.congr_of_eventuallyEq h8.symm).unique (hasDerivAt_const _ _)
    have h10 : ‖w‖ ≤ 1 / 2 * ‖w‖ := by
      have h11 : projL W (w * (f y - 1)) = -⟨w, hw⟩ := by
        rw [mul_sub, mul_one, map_sub, h6, projL_of_mem hw, zero_sub]
      calc ‖w‖ = ‖(⟨w, hw⟩ : W)‖ := rfl
        _ = ‖projL W (w * (f y - 1))‖ := by rw [h11, norm_neg]
        _ ≤ C * ‖w * (f y - 1)‖ := hC _
        _ ≤ C * (‖w‖ * ‖f y - 1‖) := by gcongr; exact norm_mul_le _ _
        _ = C * ‖f y - 1‖ * ‖w‖ := by ring
        _ ≤ 1 / 2 * ‖w‖ := by gcongr; exact hsmall y hy
    have h12 : w = 0 := norm_eq_zero.mp (by linarith [norm_nonneg w])
    rw [h12, zero_mul] at h2
    exact h4.unique h2
  intro y hy
  rw [← h0]
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hderiv z hz).fderiv) hy (Metric.mem_ball_self hr)

/-! ### The relation in a slice -/

section Relation

variable (b : Gen g → G) (ι : (Fin e → ℝ) →L[ℝ] (Gen g → lieAlg G))

theorem analyticAt_tup (hL : LieFacts G) (s : Gen g) (y : Fin e → ℝ) :
    AnalyticAt ℝ (fun y => toMat (tup b (ι y) s)) y := by
  have h1 : (fun y => toMat (tup b (ι y) s)) =
      fun y => NormedSpace.exp (ι y s : Mat n) * toMat (b s) := funext fun y => by
    rw [tup, toMat_mul, toMat_expG hL (ι y s).2]
  rw [h1]
  exact (analyticAt_coord ι s y).mul analyticAt_const

/-- The value of the relator in the slice. -/
def relVal (y : Fin e → ℝ) : Mat n := toMat (FreeGroup.lift (tup b (ι y)) (relator g))

theorem analyticAt_relVal (hL : LieFacts G) (y : Fin e → ℝ) : AnalyticAt ℝ (relVal b ι) y :=
  analyticAt_word (fun s => analyticAt_tup b ι hL s y) _

theorem relVal_zero (hL : LieFacts G) (hb : FreeGroup.lift b (relator g) = 1) : relVal b ι 0 = 1 := by
  rw [relVal, map_zero, tup_zero hL, hb, toMat_one]

/-- The derivative of the projected relation at the centre of the slice. -/
theorem hasFDerivAt_relVal (hL : LieFacts G) (hb : FreeGroup.lift b (relator g) = 1) :
    HasFDerivAt (fun y => projL (ssAlg G) (relVal b ι y - 1))
      ((LinearMap.toContinuousLinearMap (relD hL b)).comp ι) 0 := by
  have h1 := (analyticAt_relVal b ι hL 0).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y => projL (ssAlg G) (relVal b ι y - 1))
      ((projL (ssAlg G)).comp (fderiv ℝ (relVal b ι) 0)) 0 :=
    (projL (ssAlg G)).hasFDerivAt.comp 0 (h1.sub_const 1)
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  have h3 : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const z
    rw [one_smul] at h
    exact h
  have h4 : HasDerivAt (fun t : ℝ => relVal b ι (t • z)) (fderiv ℝ (relVal b ι) 0 z) 0 := by
    have h5 : HasFDerivAt (relVal b ι) (fderiv ℝ (relVal b ι) 0) ((0 : ℝ) • z) := by rwa [zero_smul]
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  have hc0 : tup b (ι ((0 : ℝ) • z)) = b := by rw [zero_smul, map_zero, tup_zero hL]
  have h6 : ∀ s, HasDerivAt (fun t : ℝ => toMat (tup b (ι (t • z)) s))
      ((ι z s : Mat n) * toMat (tup b (ι ((0 : ℝ) • z)) s)) 0 := by
    intro s
    rw [hc0]
    have h7 := (hasDerivAt_exp_smul (ι z s : Mat n)).mul_const (toMat (b s))
    refine h7.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change toMat (expG (ι (t • z) s : Mat n) * b s) = _
    rw [toMat_mul, toMat_expG hL (ι (t • z) s).2, map_smul]
    rfl
  have h8 := hasDerivAt_word (c := fun t : ℝ => tup b (ι (t • z)))
    (fun s => star_eq_neg hL (ι z s).2) h6 (relator g)
  have h9 := h4.unique h8
  beta_reduce at h9
  rw [hc0, hb, toMat_one, mul_one] at h9
  change projL (ssAlg G) (fderiv ℝ (relVal b ι) 0 z) = relD hL b (ι z)
  rw [h9]
  exact projL_of_mem (relD hL b (ι z)).2

/-- The relation in a slice at a representation with small centralizer: its solutions near the centre are
parametrized analytically by a coordinate space. -/
theorem exists_solutions (hL : LieFacts G) (hb : FreeGroup.lift b (relator g) = 1) (hinf : IsInfTop b)
    (hdec : ∀ Z, ∃ y, ∃ Y, Z = ι y - cobD hL b Y) (hd : e = Module.finrank ℝ (ssAlg G) + d) :
    ∃ (θ : (Fin d → ℝ) → (Fin e → ℝ)) (π : (Fin e → ℝ) →L[ℝ] (Fin d → ℝ)), AnalyticAt ℝ θ 0 ∧
      θ 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, FreeGroup.lift (tup b (ι (θ t))) (relator g) = 1 ∧ π (θ t) = t) ∧
      ∀ᶠ y in 𝓝 0, FreeGroup.lift (tup b (ι y)) (relator g) = 1 → θ (π y) = y := by
  let f : (Fin e → ℝ) → ssAlg G := fun y => projL (ssAlg G) (relVal b ι y - 1)
  have hf : AnalyticAt ℝ f 0 := ((projL (ssAlg G)).analyticAt _).comp
    ((analyticAt_relVal b ι hL 0).sub analyticAt_const)
  have hf0 : f 0 = 0 := by
    change projL (ssAlg G) (relVal b ι 0 - 1) = 0
    rw [relVal_zero b ι hL hb, sub_self, map_zero]
  have hsurj : Function.Surjective ((LinearMap.toContinuousLinearMap (relD hL b)).comp ι) := by
    intro Y
    obtain ⟨Z, rfl⟩ := relD_surjective hL hinf Y
    obtain ⟨y, Y', rfl⟩ := hdec Z
    refine ⟨y, ?_⟩
    change relD hL b (ι y) = _
    rw [map_sub, relD_cobD hL hb, sub_zero]
  obtain ⟨θ, π, hθ, hθ0, h1, h2⟩ := exists_implicit hf hf0 (hasFDerivAt_relVal b ι hL hb) hsurj
    (by rw [Module.finrank_fin_fun]; exact hd)
  refine ⟨θ, π, hθ, hθ0, ?_, ?_⟩
  · -- the relation holds on a ball
    obtain ⟨C, hC0, hC⟩ := exists_projL_bound (ssAlg G)
    have h3 : ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), AnalyticAt ℝ θ t := hθ.eventually_analyticAt
    have h4 : ∀ᶠ t in 𝓝 (0 : Fin d → ℝ), C * ‖relVal b ι (θ t) - 1‖ ≤ 1 / 2 := by
      have h5 : ContinuousAt (fun t => C * ‖relVal b ι (θ t) - 1‖) 0 := by
        have h6 : ContinuousAt (relVal b ι) (θ 0) := (analyticAt_relVal b ι hL _).continuousAt
        exact continuousAt_const.mul (((h6.comp hθ.continuousAt).sub continuousAt_const).norm)
      have h7 := h5.tendsto
      beta_reduce at h7
      rw [hθ0, relVal_zero b ι hL hb, sub_self, norm_zero, mul_zero] at h7
      exact (h7.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono fun t ht => ht.le
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h3.and h4))
    have h8 : ∀ t ∈ Metric.ball (0 : Fin d → ℝ) r, relVal b ι (θ t) = 1 := by
      refine eq_one_of_proj (W := ssAlg G) (f := fun t => relVal b ι (θ t)) hr hC hC0.le
        (fun t ht => ?_) ?_
        (fun t ht z => ?_) (fun t ht => (hball t ht).1.1) (fun t ht => (hball t ht).2.2)
      · exact ((analyticAt_relVal b ι hL _).comp (hball t ht).2.1).differentiableAt
      · rw [hθ0, relVal_zero b ι hL hb]
      · have h9 : HasDerivAt (fun u : ℝ => t + u • z) z 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add t
          rw [one_smul] at h
          exact h
        have h0 : t + (0 : ℝ) • z = t := by rw [zero_smul, add_zero]
        have h10 : ∀ s, DifferentiableAt ℝ (fun t => toMat (tup b (ι (θ t)) s)) (t + (0 : ℝ) • z) := by
          intro s
          rw [h0]
          exact ((analyticAt_tup b ι hL s _).comp (hball t ht).2.1).differentiableAt
        have h11 : ∀ s, HasDerivAt (fun u : ℝ => toMat (tup b (ι (θ (t + u • z))) s)) _ 0 := fun s =>
          HasFDerivAt.comp_hasDerivAt (l := fun t => toMat (tup b (ι (θ t)) s))
            (f := fun u : ℝ => t + u • z) (0 : ℝ) (h10 s).hasFDerivAt h9
        obtain ⟨w, hw, h12⟩ := exists_relator_deriv hL (c := fun u : ℝ => tup b (ι (θ (t + u • z)))) h11
        refine ⟨w, hw, ?_⟩
        rw [h0] at h12
        exact h12
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    exact ⟨toMat_injective (h8 t ht), (hball t ht).1.2⟩
  · filter_upwards [h2] with y hy h3
    refine hy ?_
    change projL (ssAlg G) (relVal b ι y - 1) = 0
    rw [relVal, h3, toMat_one, sub_self, map_zero]

end Relation

end GoldmanDenseOrbits.Chart
