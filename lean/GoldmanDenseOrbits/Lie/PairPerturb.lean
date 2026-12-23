-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairSquares

/-!
# The compressed projection to second order

Let `t = exp x` with `x ∈ 𝔱` off the walls, and `h_ε = t exp (ε Z)`. Then
`ε⁻² P (1 - P_{h_ε}) P` tends to `∑_α ‖Z_α‖² |1 - χ_α t|⁻² α ⊗ α`, where `P` is the projection to `𝔱`.
For `X ∈ 𝔱` the vector `ε⁻¹ (1 - P_{h_ε}) X` tends to `[Z₁, X]`, where `(Ad t - 1) Z₁ = Ad t Z` off `𝔱`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} {T : Submodule ℝ (Mat n)} {U : Mat n}

theorem ip_eq_sum_coord (X Y : Mat n) : ip X Y = ∑ c, ip X (matBasis n c) * matCoord n c Y := by
  conv_lhs => rw [← sum_matCoord Y]
  rw [ip_sum_right]
  exact Finset.sum_congr rfl fun c _ => by rw [ip_smul_right, mul_comm]

theorem tendsto_ip_const {β : Type*} {l : Filter β} {X : β → Mat n} {X₀ : Mat n} (hX : Tendsto X l (𝓝 X₀))
    (Y : Mat n) : Tendsto (fun s => ip (X s) Y) l (𝓝 (ip X₀ Y)) :=
  ((continuous_functional ((ipForm n).flip Y)).tendsto X₀).comp hX

theorem tendsto_ip {β : Type*} {l : Filter β} {X Y : β → Mat n} {X₀ Y₀ : Mat n} (hX : Tendsto X l (𝓝 X₀))
    (hY : Tendsto Y l (𝓝 Y₀)) : Tendsto (fun s => ip (X s) (Y s)) l (𝓝 (ip X₀ Y₀)) := by
  rw [ip_eq_sum_coord X₀ Y₀]
  simp_rw [ip_eq_sum_coord (X _) (Y _)]
  exact tendsto_finsetSum _ fun c _ =>
    (tendsto_ip_const hX _).mul (((continuous_functional (matCoord n c)).tendsto Y₀).comp hY)

/-- Weak convergence of matrices is convergence. -/
theorem tendsto_of_ip {β : Type*} {l : Filter β} {X : β → Mat n} {X₀ : Mat n}
    (h : ∀ Y, Tendsto (fun s => ip (X s) Y) l (𝓝 (ip X₀ Y))) : Tendsto X l (𝓝 X₀) := by
  obtain ⟨m, f, -, hf⟩ := exists_onb (⊤ : Submodule ℝ (Mat n))
  rw [hf X₀ Submodule.mem_top]
  refine (tendsto_finsetSum _ fun i _ => (h (f i)).smul_const (f i)).congr fun s => ?_
  exact (hf (X s) Submodule.mem_top).symm

namespace Frame

variable (hF : Frame G T U) (hL : LieFacts G)
include hF hL

theorem isRegularElt_gexp (hT : Module.finrank ℝ T = rk G) {x : Mat n} (hx : x ∈ T) (hw : OffWalls T U x) :
    IsRegularElt (gexp G x) := by
  rw [isRegularElt_iff, hF.fixAlg_gexp hL hx hw, hT]

/-- The first order term of the fixed algebra. -/
theorem exists_first_order (hT : Module.finrank ℝ T = rk G) {x Z : Mat n} (hx : x ∈ T) (hw : OffWalls T U x)
    (hZ : Z ∈ lieAlg G) : ∃ Z₁ ∈ lieAlg G,
      (∀ j k, wt T U j k ≠ 0 → ‖ent U Z₁ j k‖ ^ 2 =
        ‖ent U Z j k‖ ^ 2 / ‖1 - Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ))‖ ^ 2) ∧
      ∀ X ∈ T, (dlt (gexp G x))⁻¹ • grn (gexp G x) (Ad (gexp G x) ⁅Z, X⁆) = ⁅Z₁, X⁆ := by
  set t := gexp G x with ht
  have hreg : IsRegularElt t := hF.isRegularElt_gexp hL hT hx hw
  have hfix : fixAlg t = T := hF.fixAlg_gexp hL hx hw
  have hd := dlt_ne_zero hL hreg
  set Z₁ := (dlt t)⁻¹ • grn t (Ad t Z) with hZ₁
  have hAZ : Ad t Z ∈ lieAlg G := hL.ad_mem _ _ hZ
  have hZ₁G : Z₁ ∈ lieAlg G := Submodule.smul_mem _ _ (grn_mem hL t hAZ)
  have h1 : Ad t Z₁ - Z₁ = Ad t Z - prF t (Ad t Z) := by
    rw [hZ₁, map_smul, ← smul_sub, grn_apply' hL hreg hAZ, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hPT : prF t (Ad t Z) ∈ T := hfix ▸ orthProj_mem (fixAlg t) _
  refine ⟨Z₁, hZ₁G, fun j k hjk => ?_, fun X hX => ?_⟩
  · have h2 : ent U (prF t (Ad t Z)) j k = 0 := by
      by_contra h3
      exact hjk (hF.wt_of_mem hPT h3)
    have h3 := congrArg (fun M => ent U M j k) h1
    simp only [ent_sub, h2, sub_zero] at h3
    rw [ht, hF.ent_Ad_exp hL hx, hF.ent_Ad_exp hL hx] at h3
    set e := Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ)) with he
    have h4 : ‖e‖ = 1 := by rw [he, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h5 : ‖1 - e‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm (hw j k hjk)))
    have h6 : ‖1 - e‖ * ‖ent U Z₁ j k‖ = ‖ent U Z j k‖ := by
      have h7 : (1 - e) * ent U Z₁ j k = -(e * ent U Z j k) := by rw [← h3]; ring
      rw [← norm_mul, h7, norm_neg, norm_mul, h4, one_mul]
    rw [← h6, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 h5)]
  · have hXG := hF.le hX
    have hAX : Ad t X = X := (mem_fixAlg.mp (hfix.symm ▸ hX : X ∈ fixAlg t)).2
    have hAl : ∀ A B : Mat n, Ad t ⁅A, B⁆ = ⁅Ad t A, Ad t B⁆ := by
      intro A B
      have h2 : ∀ A B : Mat n, Ad t (A * B) = Ad t A * Ad t B := fun A B => by
        simp only [Ad_apply]
        calc _ = toMat t * A * 1 * B * star (toMat t) := by noncomm_ring
          _ = toMat t * A * (star (toMat t) * toMat t) * B * star (toMat t) := by rw [star_mul_toMat]
          _ = _ := by noncomm_ring
      rw [Ring.lie_def, Ring.lie_def, map_sub, h2, h2]
    have h2 : Ad t ⁅Z₁, X⁆ - ⁅Z₁, X⁆ = Ad t ⁅Z, X⁆ := by
      rw [hAl, hAl, hAX, ← sub_lie, h1, sub_lie, hF.lie_eq_zero hL hPT hX, sub_zero]
    have h3 := grn_apply hL hreg (lie_mem_lieAlg hL hZ₁G hXG)
    rw [h2] at h3
    have h4 : prF t ⁅Z₁, X⁆ = 0 := by
      refine orthProj_of_orth fun y hy => ?_
      rw [hfix] at hy
      rw [lie_mid hL hXG, hF.lie_eq_zero hL hX hy, ip_zero_right]
    rw [h3, h4, sub_zero, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Regularity is open along `t exp (ε Z)`, and the compressed projections have a second order term. -/
theorem second_order (hT : Module.finrank ℝ T = rk G) {x Z : Mat n} (hx : x ∈ T) (hw : OffWalls T U x)
    (hZ : Z ∈ lieAlg G) :
    (∀ᶠ s : ℝ in 𝓝 0, IsRegularElt (gexp G x * gexp G (s • Z))) ∧
      TendstoOp (fun s : ℝ => (s ^ 2)⁻¹ • (orthProj T * (1 - prF (gexp G x * gexp G (s • Z))) * orthProj T))
        (𝓝[≠] 0) (qOp T U Z x) := by
  set t := gexp G x with ht
  have hreg : IsRegularElt t := hF.isRegularElt_gexp hL hT hx hw
  have hfix : fixAlg t = T := hF.fixAlg_gexp hL hx hw
  have hd := dlt_ne_zero hL hreg
  have hlim : Tendsto (fun s : ℝ => t * gexp G (s • Z)) (𝓝 0) (𝓝 t) := by
    have h9 : Continuous fun s : ℝ => t * gexp G (s • Z) := continuous_const.mul (continuous_gexp_line hL hZ)
    have h10 := h9.tendsto 0
    rwa [zero_smul, gexp_zero hL, mul_one] at h10
  have hdl := PolyFun.tendsto (f := dlt) (PolyFun.dlt PolyG.fst) hlim
  have hlim' : Tendsto (fun s : ℝ => t * gexp G (s • Z)) (𝓝[≠] 0) (𝓝 t) := hlim.mono_left nhdsWithin_le_nhds
  have hdl' := PolyFun.tendsto (f := dlt) (PolyFun.dlt PolyG.fst) hlim'
  have hev : ∀ᶠ s : ℝ in 𝓝 0, IsRegularElt (t * gexp G (s • Z)) :=
    (hdl.eventually_ne hd).mono fun s hs => isRegularElt_of_dlt hL hs
  refine ⟨hev, ?_⟩
  obtain ⟨Z₁, hZ₁, h1, h2⟩ := hF.exists_first_order hL hT hx hw hZ
  -- the first order term
  have hfirst : ∀ X ∈ T, Tendsto (fun s : ℝ => s⁻¹ • (X - prF (t * gexp G (s • Z)) X)) (𝓝[≠] 0)
      (𝓝 ⁅Z₁, X⁆) := by
    intro X hX
    have hXG := hF.le hX
    have hAX : Ad t X = X := (mem_fixAlg.mp (hfix.symm ▸ hX : X ∈ fixAlg t)).2
    have h3 : Tendsto (fun s : ℝ => Ad t (s⁻¹ • (Ad (gexp G (s • Z)) X - X))) (𝓝[≠] 0) (𝓝 (Ad t ⁅Z, X⁆)) :=
      ((continuous_op (Ad t)).tendsto _).comp (tendsto_Ad_line hL hZ X)
    have h4 := PolyOp.tendsto (F := grn) (PolyOp.grn PolyG.fst) hlim'
    have h5 := (hdl'.inv₀ hd).smul (h4.apply h3)
    rw [h2 X hX] at h5
    refine h5.congr' ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with s hs
    have h6 : Ad t (s⁻¹ • (Ad (gexp G (s • Z)) X - X)) = s⁻¹ • (Ad (t * gexp G (s • Z)) X - X) := by
      rw [map_smul, map_sub, hAX, Ad_mul]
    rw [h6, map_smul, grn_apply hL hs hXG, smul_comm s⁻¹, smul_smul, inv_mul_cancel₀ (dlt_ne_zero hL hs),
      one_smul]
  intro X
  refine tendsto_of_ip fun Y => ?_
  have h3 := tendsto_ip (hfirst _ (orthProj_mem T X)) (hfirst _ (orthProj_mem T Y))
  have h4 : ip ⁅Z₁, orthProj T X⁆ ⁅Z₁, orthProj T Y⁆ = ip (qOp T U Z x X) Y := by
    rw [hF.ip_ent, qOp, LinearMap.sum_apply, ip_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.sum_apply, ip_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.smul_apply, rkOp_apply, ip_smul_left, ip_smul_left]
    have h5 : ∀ X ∈ T, ent U ⁅Z₁, X⁆ j k = -(Complex.I * (ip (wt T U j k) X : ℝ) * ent U Z₁ j k) :=
      fun X hX => by rw [← lie_skew, ent_neg, hF.ent_lie hL hX]
    have h6 : ∀ X, ip (wt T U j k) (orthProj T X) = ip (wt T U j k) X := fun X => by
      rw [← isSymOp_orthProj T, orthProj_of_mem (wt_mem T U j k)]
    rw [h5 _ (orthProj_mem T X), h5 _ (orthProj_mem T Y), h6, h6]
    by_cases hjk : wt T U j k = 0
    · rw [hjk]; simp
    · rw [← h1 j k hjk]
      have h7 : -(Complex.I * (ip (wt T U j k) X : ℝ) * ent U Z₁ j k) *
          star (-(Complex.I * (ip (wt T U j k) Y : ℝ) * ent U Z₁ j k)) =
          ((ip (wt T U j k) X * ip (wt T U j k) Y * ‖ent U Z₁ j k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [star_neg, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        rw [← Complex.mul_conj']
        linear_combination (-(ip (wt T U j k) X : ℂ) * (ip (wt T U j k) Y : ℂ) * (ent U Z₁ j k *
          (starRingEnd ℂ) (ent U Z₁ j k))) * Complex.I_sq
      rw [h7, Complex.ofReal_re]
      ring
  rw [h4] at h3
  refine h3.congr fun s => ?_
  set P := prF (t * gexp G (s • Z)) with hP
  have h5 : ip (orthProj T X - P (orthProj T X)) (orthProj T Y - P (orthProj T Y)) =
      ip (orthProj T X - P (orthProj T X)) (orthProj T Y) := by
    rw [ip_sub_right, hP, prF, ip_sub_orthProj _ _ (orthProj_mem _ _), sub_zero]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
  rw [ip_smul_left, ip_smul_right, ip_smul_left, h5, isSymOp_orthProj T]
  rw [← mul_assoc, ← mul_inv, ← pow_two]

end Frame

end GoldmanDenseOrbits.PairPos
