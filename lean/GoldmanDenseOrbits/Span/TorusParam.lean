-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.TorusLattice

/-!
# Rational parameters on the torus of a generic element, continued

The vectors with integral weights span the fixed Lie space, because the torus is compact. The circle
`exp (i θ)` is `zeta u = (1 + i u) / (1 - i u)` for `u = tan (θ / 2)`. So the torus has a parametrization by
rational functions with dense image.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Compactness -/

theorem compactSpace_of_isClosed (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    CompactSpace G := by
  have h1 : IsClosedEmbedding (toMat : G → Mat n) := by
    refine IsClosedEmbedding.comp (g := (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → Mat n)) ?_
      hG.isClosedEmbedding_subtypeVal
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    have h2 : {A : Mat n | A ∈ Matrix.unitaryGroup (Fin n) ℂ} = {A : Mat n | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    change IsClosed {A : Mat n | A ∈ Matrix.unitaryGroup (Fin n) ℂ}
    rw [h2]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have h3 : IsCompact (Set.pi univ fun _ : Fin n => Set.pi univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine ⟨h1.isEmbedding.isCompact_iff.mpr ?_⟩
  refine h3.of_isClosed_subset (h1.isClosedMap _ isClosed_univ) ?_
  rintro _ ⟨k, -, rfl⟩ i _ j _
  exact mem_closedBall_zero_iff.mpr
    (entry_norm_bound_of_unitary (k : Matrix.unitaryGroup (Fin n) ℂ).2 i j)

/-! ### Integral vectors -/

/-- A linear function that is bounded on a subspace vanishes on it. -/
theorem linearMap_eq_zero_of_bounded {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E →ₗ[ℝ] ℝ)
    (V : Submodule ℝ E) (C : ℝ) (h : ∀ x ∈ V, |f x| ≤ C) {x : E} (hx : x ∈ V) : f x = 0 := by
  by_contra hne
  have h1 := h (((C + 1) / f x) • x) (V.smul_mem _ hx)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
  have h2 := le_abs_self (C + 1)
  linarith

theorem exists_bound_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) : ∃ C : ℝ, ∀ Z, ‖Z‖ ≤ 1 → |f Z| ≤ C := by
  refine ⟨‖f.toContinuousLinearMap‖, fun Z hZ => ?_⟩
  have h1 := f.toContinuousLinearMap.le_opNorm Z
  calc |f Z| = ‖f.toContinuousLinearMap Z‖ := rfl
    _ ≤ ‖f.toContinuousLinearMap‖ * ‖Z‖ := h1
    _ ≤ ‖f.toContinuousLinearMap‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- The fixed vectors `X` with `exp (2 π X) = 1` span the fixed Lie space. -/
theorem _root_.GoldmanDenseOrbits.IsGenericElt.fixAlg_le_span (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {h : G} (hg : IsGenericElt h) :
    fixAlg h ≤ Submodule.span ℝ {X | X ∈ fixAlg h ∧ NormedSpace.exp ((2 * Real.pi) • X) = 1} := by
  have := compactSpace_of_isClosed hG
  have : CompactSpace (cyc h) := isCompact_iff_compactSpace.mp (isClosed_cyc h).isCompact
  intro X₀ hX₀
  by_contra hnot
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  apply hf
  obtain ⟨V, hV, hV'⟩ := exists_log_near_one hL h (Metric.ball_mem_nhds (0 : Mat n) one_pos)
  have hVT : ((↑) : cyc h → G) ⁻¹' V ∈ 𝓝 (1 : cyc h) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates (isCompact_univ (X := cyc h))
    (V := ((↑) : cyc h → G) ⁻¹' V) ⟨1, mem_interior_iff_mem_nhds.mpr hVT⟩
  choose Y hY hYe using fun a : cyc h => hg.exists_log hL a.2
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ Z : Mat n, ‖Z‖ ≤ 1 → |f Z| ≤ C := exists_bound_unitBall f
  refine linearMap_eq_zero_of_bounded f (fixAlg h) ((2 * Real.pi)⁻¹ * (∑ a ∈ t, |f (Y a)| + C)) ?_ hX₀
  intro X hX
  obtain ⟨k, hk, hke⟩ := hg.exists_exp ((fixAlg h).smul_mem (2 * Real.pi) hX)
  obtain ⟨a, ha, hak⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨k, hk⟩ : cyc h)))
  obtain ⟨Z, hZ, hZ1, hZe⟩ := hV' _ hak (cyc_comm (self_mem_cyc h) (a * ⟨k, hk⟩ : cyc h).2)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • X + Y a - Z) ∈
      {X | X ∈ fixAlg h ∧ NormedSpace.exp ((2 * Real.pi) • X) = 1} := by
    refine ⟨(fixAlg h).smul_mem _ ((fixAlg h).sub_mem ((fixAlg h).add_mem
      ((fixAlg h).smul_mem _ hX) (hY a)) hZ), ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hpi, one_smul, sub_eq_add_neg,
      exp_add_of_mul_eq (hg.fixAlg_comm ((fixAlg h).add_mem ((fixAlg h).smul_mem _ hX) (hY a))
        ((fixAlg h).neg_mem hZ)),
      exp_add_of_mul_eq (hg.fixAlg_comm ((fixAlg h).smul_mem _ hX) (hY a)), ← hke, ← hYe a]
    have h2 : toMat k * toMat (a : G) = NormedSpace.exp Z := by
      rw [toMat_comm (cyc_comm hk a.2), ← toMat_mul]
      exact hZe
    rw [h2, ← exp_add_of_mul_eq (by simp), add_neg_cancel, NormedSpace.exp_zero]
  have h2 : f ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • X + Y a - Z)) = 0 :=
    hker (Submodule.subset_span h1)
  rw [map_smul, smul_eq_mul, map_sub, map_add, map_smul, smul_eq_mul] at h2
  have h3 : f X = (2 * Real.pi)⁻¹ * (f Z - f (Y a)) := by
    have h4 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hpi)
    field_simp
    linarith
  have h5 : |f Z| ≤ C := hC Z (by simpa using (Metric.mem_ball.mp hZ1).le)
  have h6 : |f (Y a)| ≤ ∑ a ∈ t, |f (Y a)| :=
    Finset.single_le_sum (f := fun a => |f (Y a)|) (fun _ _ => abs_nonneg _) ha
  rw [h3, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  have h7 := abs_sub (f Z) (f (Y a))
  gcongr
  linarith

/-- The element with weights `m j w` on the projector `Pr w`. -/
def SpecDec.weight {W J : Type} [Fintype W] [DecidableEq W] {A : Mat n} (S : SpecDec A W)
    (m : J → W → ℤ) (j : J) : Mat n := S.comb fun w => (m j w : ℂ) * Complex.I

/-- Finitely many vectors with integral weights span the fixed Lie space. -/
theorem _root_.GoldmanDenseOrbits.IsGenericElt.exists_weights (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {h : G} (hg : IsGenericElt h)
    {W : Type} [Fintype W] [DecidableEq W] (S : SpecDec (toMat h) W) :
    ∃ (J : Type) (_ : Fintype J) (m : J → W → ℤ),
      Submodule.span ℝ (Set.range (S.weight m)) = fixAlg h := by
  set Λ : Set (Mat n) := {X | X ∈ fixAlg h ∧ NormedSpace.exp ((2 * Real.pi) • X) = 1} with hΛ
  have hspan : Submodule.span ℝ Λ = fixAlg h :=
    le_antisymm (Submodule.span_le.mpr fun X hX => hX.1) (hg.fixAlg_le_span hL hG)
  have hw : ∀ X ∈ Λ, ∃ m : W → ℤ, S.comb (fun w => (m w : ℂ) * Complex.I) = X := by
    rintro X ⟨hX, hXe⟩
    have h1 : X ∈ S.range := mem_of_exp_mem fun s => by
      obtain ⟨k, hk, hke⟩ := hg.exists_exp ((fixAlg h).smul_mem s hX)
      rw [← hke]
      exact S.mem_range_of_mem_cyc hk
    obtain ⟨x, hx⟩ := S.mem_range.mp h1
    have h2 : (2 * Real.pi) • X = S.comb fun w => (2 * Real.pi : ℝ) • x w := by
      rw [← hx]
      exact (LinearMap.map_smul (S.comb.toLinearMap.restrictScalars ℝ) (2 * Real.pi) x).symm
    rw [h2, S.exp_comb, ← map_one S.comb] at hXe
    have h3 := S.comb_injective hXe
    have h4 : ∀ w, ∃ m : ℤ, x w = (m : ℂ) * Complex.I := by
      intro w
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (congrFun h3 w)
      refine ⟨m, ?_⟩
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
      rw [Complex.real_smul] at hm
      push_cast at hm
      refine mul_left_cancel₀ hpi (hm.trans ?_)
      ring
    choose m hm using h4
    exact ⟨m, by rw [← hx]; congr 1; funext w; exact (hm w).symm⟩
  obtain ⟨b, hb, hbs, hbi⟩ := exists_linearIndependent ℝ Λ
  have hfin : Fintype b := hbi.setFinite.fintype
  choose! m hm using hw
  let e := Fintype.equivFin b
  refine ⟨Fin (Fintype.card b), inferInstance, fun j => m (e.symm j), ?_⟩
  have h1 : Set.range (S.weight fun j => m (e.symm j)) = b := by
    ext X
    constructor
    · rintro ⟨j, rfl⟩
      change S.comb _ ∈ b
      rw [hm _ (hb (e.symm j).2)]
      exact (e.symm j).2
    · intro hX
      refine ⟨e ⟨X, hX⟩, ?_⟩
      change S.comb (fun w => (m (e.symm (e ⟨X, hX⟩)) w : ℂ) * Complex.I) = X
      rw [Equiv.symm_apply_apply]
      exact hm X (hb hX)
  rw [h1, hbs, hspan]

/-! ### The circle -/

/-- The rational parametrization of the circle without `-1`. -/
def zeta (u : ℝ) : ℂ := (1 + u * Complex.I) * (1 - u * Complex.I)⁻¹

theorem one_sub_ne_zero (u : ℝ) : (1 - u * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem one_add_ne_zero' (u : ℝ) : (1 + u * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem zeta_ne_zero (u : ℝ) : zeta u ≠ 0 :=
  mul_ne_zero (one_add_ne_zero' u) (inv_ne_zero (one_sub_ne_zero u))

theorem zeta_tan {θ : ℝ} (h : Real.cos (θ / 2) ≠ 0) :
    zeta (Real.tan (θ / 2)) = Complex.exp (θ * Complex.I) := by
  have hc : (Real.cos (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast h
  have h1 : Complex.exp (θ * Complex.I) =
      Complex.exp ((θ / 2 : ℝ) * Complex.I) * (Complex.exp (-((θ / 2 : ℝ) * Complex.I)))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp ((θ / 2 : ℝ) * Complex.I) =
      Real.cos (θ / 2) * (1 + Real.tan (θ / 2) * Complex.I) := by
    rw [Complex.exp_mul_I, Real.tan_eq_sin_div_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_div]
    field_simp
  have h3 : Complex.exp (-((θ / 2 : ℝ) * Complex.I)) =
      Real.cos (θ / 2) * (1 - Real.tan (θ / 2) * Complex.I) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Real.tan_eq_sin_div_cos,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div]
    field_simp
    ring
  rw [h1, h2, h3, zeta, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

theorem zeta_eq_exp (u : ℝ) : zeta u = Complex.exp ((2 * Real.arctan u : ℝ) * Complex.I) := by
  have h : 2 * Real.arctan u / 2 = Real.arctan u := by ring
  rw [← zeta_tan (by rw [h]; exact (Real.cos_arctan_pos u).ne'), h, Real.tan_arctan]

end GoldmanDenseOrbits.Span
