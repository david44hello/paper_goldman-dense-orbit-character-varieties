-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.ExpBasics
public import GoldmanDenseOrbits.Span.Cocycle

/-!
# Tangent cocycles of curves of representations

`IsTangent γ σ v`: the curve `γ` of representations passes through `σ` at time zero, and `v` is its right
logarithmic derivative. The main result: twisting a curve `y s` along a simple closed curve by elements
`z s`, where `z 0` is a power of the holonomy, keeps the tangent cocycle inside `twistDist`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Derivatives in `G` -/

theorem hasDerivAt_star {F : ℝ → Mat n} {F' : Mat n} {t : ℝ} (h : HasDerivAt F F' t) :
    HasDerivAt (fun s => star (F s)) (star F') t := by
  rw [hasDerivAt_matrix_iff] at h ⊢
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h j i)

theorem hasDerivAt_mul {F K : ℝ → Mat n} {F' K' : Mat n} {t : ℝ} (hF : HasDerivAt F F' t)
    (hK : HasDerivAt K K' t) : HasDerivAt (fun s => F s * K s) (F' * K t + F t * K') t := hF.mul hK

/-- The derivative at the identity of a curve in `G` lies in the Lie algebra. -/
theorem deriv_mem_lieAlg (hL : LieFacts G) {γ : ℝ → G} (h1 : γ 0 = 1) {X : Mat n}
    (h : HasDerivAt (fun s => toMat (γ s)) X 0) : X ∈ lieAlg G := by
  have he : HasStrictFDerivAt (NormedSpace.exp : Mat n → Mat n)
      (ContinuousLinearEquiv.refl ℝ (Mat n) : Mat n →L[ℝ] Mat n) 0 := hasStrictFDerivAt_exp_zero
  let L : Mat n → Mat n := he.localInverse (NormedSpace.exp : Mat n → Mat n) _ _
  have hγ0 : toMat (γ 0) = NormedSpace.exp (0 : Mat n) := by rw [h1, toMat_one, NormedSpace.exp_zero]
  have hLd : HasFDerivAt L (1 : Mat n →L[ℝ] Mat n) (toMat (γ 0)) := by
    rw [hγ0]
    exact he.to_localInverse.hasFDerivAt
  have hL0 : L (toMat (γ 0)) = 0 := by
    rw [hγ0]
    exact he.localInverse_apply_image
  have hd : HasDerivAt (fun s => L (toMat (γ s))) X 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := L) (f := fun s => toMat (γ s)) hLd h
  have hcont : ContinuousAt γ 0 := isEmbedding_toMat.continuousAt_iff.mpr h.continuousAt
  have hleft : ∀ᶠ Y in 𝓝 (0 : Mat n), L (NormedSpace.exp Y) = Y := he.eventually_left_inverse
  obtain ⟨V, hV, hV'⟩ := hL.exp_nhds _ hleft
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), L (toMat (γ s)) ∈ lieAlg G := by
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ V := hcont.eventually_mem (by rwa [h1])
    filter_upwards [h2] with s hs
    obtain ⟨Y, hY, hYL, hYe⟩ := hV' _ hs
    rw [hYe, show L (NormedSpace.exp Y) = Y from hYL]
    exact hY
  refine (lieAlg G).closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope_zero ?_
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), L (toMat (γ s)) ∈ lieAlg G := hmem.filter_mono nhdsWithin_le_nhds
  filter_upwards [h3] with s hs
  rw [zero_add, hL0, sub_zero]
  exact (lieAlg G).smul_mem _ hs

/-! ### Tangent cocycles -/

/-- `v` is the right logarithmic derivative at time zero of the curve `γ` through `σ`. -/
def IsTangent (γ : ℝ → Rep g G) (σ : Rep g G) (v : Z1 σ) : Prop :=
  γ 0 = σ ∧ ∀ x, HasDerivAt (fun s => toMat ((γ s).ev x)) (v.1 x * toMat (σ.ev x)) 0

theorem mul_toMat_cancel {A B : Mat n} (h : G) (hAB : A * toMat h = B * toMat h) : A = B := by
  calc A = A * toMat h * star (toMat h) := by rw [mul_assoc, toMat_mul_star, mul_one]
    _ = B := by rw [hAB, mul_assoc, toMat_mul_star, mul_one]

theorem analyticAt_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Mat n} {x : E}
    (hA : AnalyticAt ℝ A x) : AnalyticAt ℝ (fun y => star (A y)) x := by
  rw [analyticAt_matrix_iff] at hA ⊢
  intro i j
  exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (hA j i)

/-- Values on words are analytic when the values on the generators are. -/
theorem analyticAt_hom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → Rep g G} {t : E}
    (h : ∀ s, AnalyticAt ℝ (fun y => toMat ((φ y).val s)) t) (w : FreeGroup (Gen g)) :
    AnalyticAt ℝ (fun y => toMat ((φ y).hom w)) t := by
  induction w using FreeGroup.induction_on with
  | one => simpa using analyticAt_const
  | of s => simpa using h s
  | inv_of s hs =>
    simp only [map_inv, toMat_inv]
    exact analyticAt_star hs
  | mul x y hx hy =>
    simp only [map_mul, toMat_mul]
    exact hx.mul hy

theorem analyticAt_ev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → Rep g G} {t : E}
    (h : ∀ s, AnalyticAt ℝ (fun y => toMat ((φ y).val s)) t) (x : SurfaceGroup g) :
    AnalyticAt ℝ (fun y => toMat ((φ y).ev x)) t := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  simp only [ev_mk]
  exact analyticAt_hom h w

/-- An analytic curve of representations has a tangent cocycle. -/
theorem exists_isTangent (hC : ChartFacts g G) {γ : ℝ → Rep g G}
    (h : ∀ s, AnalyticAt ℝ (fun y => toMat ((γ y).val s)) 0) : ∃ v, IsTangent γ (γ 0) v := by
  let π : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let φ : (Fin 1 → ℝ) → Rep g G := fun t => γ (π t)
  have hφ : ∀ s, AnalyticAt ℝ (fun y => toMat ((φ y).val s)) 0 := fun s =>
    AnalyticAt.comp (g := fun y => toMat ((γ y).val s)) (by rw [map_zero]; exact h s) (π.analyticAt 0)
  have h1 : ∀ᶠ t in 𝓝 (0 : Fin 1 → ℝ), ∀ s, AnalyticAt ℝ (fun y => toMat ((φ y).val s)) t :=
    eventually_all.mpr fun s => (hφ s).eventually_analyticAt
  obtain ⟨U, hU, hUo, h0⟩ := _root_.mem_nhds_iff.mp h1
  have hfam : IsAnalyticFamily φ U := ⟨hUo, fun s j k t ht => analyticAt_matrix_iff.mp (hU ht s) j k⟩
  have h2 := hC.tangent_mem φ U hfam 0 h0 0
  have hφ0 : φ 0 = γ 0 := by simp only [φ, map_zero]
  refine ⟨⟨tangentCocycle φ 0 0, hφ0 ▸ h2⟩, rfl, fun x => ?_⟩
  rw [hasDerivAt_matrix_iff]
  intro j k
  have h3 : tangentCocycle φ 0 0 x * toMat ((γ 0).ev x) = Matrix.of fun j k =>
      fderiv ℝ (fun s => toMat ((φ s).ev x) j k) 0 (Pi.single 0 1) := by
    rw [tangentCocycle, hφ0, mul_assoc, star_mul_toMat, mul_one]
  have h4 : DifferentiableAt ℝ (fun s => toMat ((φ s).ev x) j k) 0 :=
    (analyticAt_matrix_iff.mp (analyticAt_ev hφ x) j k).differentiableAt
  have h5 : HasDerivAt (fun s : ℝ => (s • (Pi.single 0 1 : Fin 1 → ℝ))) (Pi.single 0 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 1 → ℝ)
  have h6 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (l := fun s => toMat ((φ s).ev x) j k) (f := fun s : ℝ => (s • (Pi.single 0 1 : Fin 1 → ℝ)))
    (by rw [zero_smul]; exact h4.hasFDerivAt) h5
  have h7 : ((fun s => toMat ((φ s).ev x) j k) ∘ fun s : ℝ => (s • (Pi.single 0 1 : Fin 1 → ℝ))) =
      fun s => toMat ((γ s).ev x) j k := by
    funext s
    simp [φ, π]
  rw [h7] at h6
  change HasDerivAt _ ((tangentCocycle φ 0 0 x * toMat ((γ 0).ev x)) j k) 0
  rw [h3]
  exact h6

/-! ### The effect of a twist -/

section Twist

variable [NeZero g]

/-- The values of the twisted representation on the images of the generators. -/
theorem twistBy_ev (ψ : mcg g) (ρ : Rep g G) (z : Subgroup.centralizer {ρ.ev (curve ψ)}) (s : Gen g) :
    (twistBy ψ ρ z).ev (mcgAct ψ (PresentedGroup.of s)) =
      if s = (0, true) then ρ.ev (mcgAct ψ (PresentedGroup.of s)) * z
      else ρ.ev (mcgAct ψ (PresentedGroup.of s)) := by
  have h1 : ∀ σ : Rep g G, (ψ⁻¹ • σ).val s = σ.ev (mcgAct ψ (PresentedGroup.of s)) := by
    intro σ
    rw [← ev_inv_smul, ← Rep.hom_of]
    exact (ev_mk _ _).symm
  rw [← ev_inv_smul, twistBy, inv_smul_smul]
  have h2 : ∀ σ : Rep g G, σ.ev (PresentedGroup.of s) = σ.val s := by
    intro σ
    rw [← Rep.hom_of]
    exact ev_mk _ _
  rw [h2, insertB]
  simp only [Function.update_apply]
  split_ifs with hs
  · subst hs
    rw [h1]
  · exact h1 ρ

theorem mcgAct_of_zero (ψ : mcg g) :
    mcgAct ψ (PresentedGroup.of ((0 : Fin g), false)) = curve ψ := mcgAct_mk ψ _

theorem twistBy_ev_curve (ψ : mcg g) (ρ : Rep g G) (z : Subgroup.centralizer {ρ.ev (curve ψ)}) :
    (twistBy ψ ρ z).ev (curve ψ) = ρ.ev (curve ψ) := by
  rw [← mcgAct_of_zero, twistBy_ev]
  simp

omit [NeZero g] in
/-- Representations that agree on the images of the generators are equal. -/
theorem rep_ext (ψ : mcg g) {ρ σ : Rep g G}
    (h : ∀ s, ρ.ev (mcgAct ψ (PresentedGroup.of s)) = σ.ev (mcgAct ψ (PresentedGroup.of s))) : ρ = σ := by
  have h1 : ψ⁻¹ • ρ = ψ⁻¹ • σ := by
    refine Rep.ext fun s => ?_
    have h2 : ∀ σ : Rep g G, (ψ⁻¹ • σ).val s = σ.ev (mcgAct ψ (PresentedGroup.of s)) := by
      intro σ
      rw [← ev_inv_smul, ← Rep.hom_of]
      exact (ev_mk _ _).symm
    rw [h2, h2, h]
  exact smul_left_cancel _ h1

/-- The holonomy as an element of its centralizer. -/
def holoC (ψ : mcg g) (ρ : Rep g G) : Subgroup.centralizer {ρ.ev (curve ψ)} :=
  ⟨ρ.ev (curve ψ), Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

/-- The twist about `a_1` multiplies `b_1` by the inverse holonomy. -/
theorem twistA_smul (ρ : Rep g G) : (twistA (0 : Fin g)) • ρ =
    insertB ρ (ρ.val (0, false))⁻¹ (Commute.refl _).inv_left := by
  refine Rep.ext fun s => ?_
  rw [← Rep.hom_of, Rep.hom_mcg, insertB]
  change ρ.hom (FreeGroup.lift (Function.update FreeGroup.of ((0 : Fin g), true)
    (genB 0 * (genA 0)⁻¹)) (FreeGroup.of s)) = _
  rw [FreeGroup.lift_apply_of]
  simp only [Function.update_apply]
  split_ifs with hs
  · simp [genA, genB]
  · simp

theorem twist_smul (ψ : mcg g) (ρ : Rep g G) : twist ψ • ρ = twistBy ψ ρ (holoC ψ ρ)⁻¹ := by
  rw [twist, mul_smul, mul_smul, twistA_smul, twistBy]
  congr 2

theorem twistBy_mul (ψ : mcg g) (ρ : Rep g G) (z z' : Subgroup.centralizer {ρ.ev (curve ψ)})
    (z'' : Subgroup.centralizer {(twistBy ψ ρ z).ev (curve ψ)}) (h : (z'' : G) = z') :
    twistBy ψ (twistBy ψ ρ z) z'' = twistBy ψ ρ (z * z') := by
  refine rep_ext ψ fun s => ?_
  rw [twistBy_ev, twistBy_ev, twistBy_ev]
  split_ifs
  · rw [h, Subgroup.coe_mul, mul_assoc]
  · rfl

theorem twistBy_one (ψ : mcg g) (ρ : Rep g G) : twistBy ψ ρ 1 = ρ := by
  refine rep_ext ψ fun s => ?_
  rw [twistBy_ev]
  simp

theorem twist_inv_smul (ψ : mcg g) (ρ : Rep g G) : (twist ψ)⁻¹ • ρ = twistBy ψ ρ (holoC ψ ρ) := by
  rw [inv_smul_eq_iff, twist_smul, twistBy_mul ψ ρ _ (holoC ψ ρ)⁻¹ _
    (congrArg Inv.inv (twistBy_ev_curve ψ ρ _)), mul_inv_cancel, twistBy_one]

/-- Powers of the holonomy give powers of the twist. -/
theorem twist_zpow_smul (ψ : mcg g) (ρ : Rep g G) (q : ℤ) :
    twist ψ ^ (-q) • ρ = twistBy ψ ρ (holoC ψ ρ ^ q) := by
  have hstep : ∀ (q : ℤ), twist ψ ^ (-q) • ρ = twistBy ψ ρ (holoC ψ ρ ^ q) →
      twist ψ ^ (-(q - 1)) • ρ = twistBy ψ ρ (holoC ψ ρ ^ (q - 1)) := by
    intro q hq
    have h1 : -(q - 1) = 1 + -q := by ring
    rw [h1, zpow_one_add, mul_smul, hq, twist_smul,
      twistBy_mul ψ ρ _ (holoC ψ ρ)⁻¹ _ (congrArg Inv.inv (twistBy_ev_curve ψ ρ _)), zpow_sub_one]
  have hstep' : ∀ (q : ℤ), twist ψ ^ (-q) • ρ = twistBy ψ ρ (holoC ψ ρ ^ q) →
      twist ψ ^ (-(q + 1)) • ρ = twistBy ψ ρ (holoC ψ ρ ^ (q + 1)) := by
    intro q hq
    have h1 : -(q + 1) = -1 + -q := by ring
    rw [h1, zpow_add, zpow_neg_one, mul_smul, hq, twist_inv_smul,
      twistBy_mul ψ ρ _ (holoC ψ ρ) _ (twistBy_ev_curve ψ ρ _), zpow_add_one]
  induction q using Int.induction_on with
  | zero => rw [neg_zero, zpow_zero, zpow_zero, one_smul, twistBy_one]
  | succ q hq => exact hstep' _ hq
  | pred q hq => exact hstep _ hq

/-- The vector `X = z₀⁻¹ (z' - w')` measuring the difference of two families of twisting elements with
the same value at zero is fixed by the holonomy. -/
theorem diff_mem_fixAlg (hL : LieFacts G) {a z w : ℝ → G} {A' z' w' : Mat n}
    (ha : HasDerivAt (fun s => toMat (a s)) A' 0) (hz : HasDerivAt (fun s => toMat (z s)) z' 0)
    (hw : HasDerivAt (fun s => toMat (w s)) w' 0) (h0 : w 0 = z 0)
    (hza : ∀ᶠ s in 𝓝 (0 : ℝ), z s * a s = a s * z s) (hwa : ∀ s, w s * a s = a s * w s) :
    star (toMat (z 0)) * (z' - w') ∈ fixAlg (a 0) := by
  have h1 : HasDerivAt (fun s => star (toMat (w s)) * toMat (w s))
      (star w' * toMat (w 0) + star (toMat (w 0)) * w') 0 := hasDerivAt_mul (hasDerivAt_star hw) hw
  have h2 : star w' * toMat (w 0) + star (toMat (w 0)) * w' = 0 := by
    have h3 : (fun s => star (toMat (w s)) * toMat (w s)) = fun _ => 1 :=
      funext fun s => star_mul_toMat _
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const (0 : ℝ) (1 : Mat n))
  have h3 : HasDerivAt (fun s => toMat ((w s)⁻¹ * z s)) (star (toMat (z 0)) * (z' - w')) 0 := by
    have h4 := hasDerivAt_mul (hasDerivAt_star hw) hz
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by
      simp only [toMat_mul, toMat_inv])
    rw [h0] at h2 ⊢
    rw [mul_sub, eq_neg_of_add_eq_zero_left h2]
    abel
  have hg0 : (w 0)⁻¹ * z 0 = 1 := by rw [h0, inv_mul_cancel]
  refine mem_fixAlg.mpr ⟨deriv_mem_lieAlg hL hg0 h3, Ad_eq_iff.mpr ?_⟩
  have h5 := hasDerivAt_mul ha h3
  have h6 := hasDerivAt_mul h3 ha
  have h7 : (fun s => toMat (a s) * toMat ((w s)⁻¹ * z s)) =ᶠ[𝓝 0]
      fun s => toMat ((w s)⁻¹ * z s) * toMat (a s) := by
    filter_upwards [hza] with s hs
    refine toMat_comm ?_
    have h8 : a s * (w s)⁻¹ = (w s)⁻¹ * a s := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hwa, mul_inv_cancel_right]
    rw [← mul_assoc, h8, mul_assoc, ← hs, mul_assoc]
  have h8 := h5.unique (h6.congr_of_eventuallyEq h7)
  simp only [hg0, toMat_one, mul_one, one_mul] at h8
  rw [add_comm] at h8
  exact add_right_cancel h8

/-- The cocycle of the twist direction `X`, on the images of the generators. -/
theorem exists_twist_cocycle (hL : LieFacts G) (hO : OmegaStmt g G) (ψ : mcg g) (σ : Rep g G) {X : Mat n}
    (hX : X ∈ fixAlg (σ.ev (curve ψ))) : ∃ τ ∈ twistDist σ, ∀ e,
      τ.1 (mcgAct ψ (PresentedGroup.of e)) = if e = (0, true) then
        toMat (σ.ev (mcgAct ψ (PresentedGroup.of e))) * X *
          star (toMat (σ.ev (mcgAct ψ (PresentedGroup.of e)))) else 0 := by
  obtain ⟨τ, hτ, hτω⟩ := (hO σ).twist ψ X hX
  refine ⟨τ, fun u hu => by rw [hτω, ip_comm, hu ψ X hX, neg_zero], fun e => ?_⟩
  choose k hk using fun t => (hL.mem_iff X).mp (mem_fixAlg.mp hX).1 t
  have hkc : ∀ t, k t ∈ Subgroup.centralizer {σ.ev (curve ψ)} := by
    intro t
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply toMat_injective
    have h1 : toMat (σ.ev (curve ψ)) * X = X * toMat (σ.ev (curve ψ)) :=
      Ad_eq_iff.mp (mem_fixAlg.mp hX).2
    rw [toMat_mul, toMat_mul, hk]
    have h2 : Commute (t • X) (toMat (σ.ev (curve ψ))) := by
      change t • X * _ = _ * t • X
      rw [smul_mul_assoc, mul_smul_comm, h1]
    exact (h2.exp_left).eq
  have h3 : HasDerivAt (fun t => toMat ((twistBy ψ σ ⟨k t, hkc t⟩).ev (mcgAct ψ (PresentedGroup.of e))) *
      star (toMat (σ.ev (mcgAct ψ (PresentedGroup.of e))))) (τ.1 (mcgAct ψ (PresentedGroup.of e))) 0 :=
    hasDerivAt_matrix_iff.mpr fun i j => hτ (fun t => ⟨k t, hkc t⟩) hk _ i j
  have hkd : HasDerivAt (fun t => toMat (k t)) X 0 := by
    simpa only [hk] using hasDerivAt_exp_smul_zero X
  simp only [twistBy_ev] at h3
  split_ifs at h3 ⊢ with he
  · simp only [toMat_mul] at h3
    exact h3.unique ((hkd.const_mul _).mul_const _)
  · simp only [toMat_mul_star] at h3
    exact h3.unique (hasDerivAt_const (0 : ℝ) (1 : Mat n))

/-- Comparison of the logarithmic derivatives of two products with the same value at zero. -/
theorem sub_eq_of_products {b z w : ℝ → G} {B' z' w' V V' : Mat n} {s₀ : G}
    (hb : HasDerivAt (fun s => toMat (b s)) B' 0) (hz : HasDerivAt (fun s => toMat (z s)) z' 0)
    (hw : HasDerivAt (fun s => toMat (w s)) w' 0) (h0 : w 0 = z 0) (hs₀ : s₀ = b 0 * z 0)
    (h1 : HasDerivAt (fun s => toMat (b s * z s)) (V * toMat s₀) 0)
    (h2 : HasDerivAt (fun s => toMat (b s * w s)) (V' * toMat s₀) 0) :
    V - V' = toMat s₀ * (star (toMat (z 0)) * (z' - w')) * star (toMat s₀) := by
  simp only [toMat_mul] at h1 h2
  have h4 := h1.unique (hasDerivAt_mul hb hz)
  have h5 := h2.unique (hasDerivAt_mul hb hw)
  refine mul_toMat_cancel s₀ ?_
  rw [sub_mul, h4, h5, mul_assoc _ (star (toMat s₀)), star_mul_toMat, mul_one, h0, hs₀, toMat_mul,
    mul_assoc, ← mul_assoc (toMat (z 0)), toMat_mul_star, one_mul, mul_sub]
  abel

omit [NeZero g] in
/-- The tangent cocycle of the image of a curve under a mapping class. -/
theorem IsTangent.smul (T : mcg g) {y : ℝ → Rep g G} {ρ σ : Rep g G} {v : Z1 ρ} (hv : IsTangent y ρ v)
    (hσ : σ = T⁻¹⁻¹ • ρ) (x : SurfaceGroup g) :
    HasDerivAt (fun s => toMat ((T • y s).ev x)) ((pull T⁻¹ hσ v).1 x * toMat (σ.ev x)) 0 := by
  have h1 := hv.2 (mcgAct T⁻¹ x)
  have h2 : ∀ s, (T • y s).ev x = (y s).ev (mcgAct T⁻¹ x) := fun s => by
    rw [← ev_inv_smul, inv_inv]
  simp only [h2]
  have h3 : σ.ev x = ρ.ev (mcgAct T⁻¹ x) := by rw [← ev_inv_smul, ← hσ]
  rw [h3]
  exact h1

/-- **Twisting by powers of the holonomy keeps the tangent cocycle in `twistDist`.** Here `γ s` is the
representation `y s` twisted along the curve of `ψ` by `z s`, and `z 0` is a power of the holonomy. -/
theorem tangent_twist_mem (hL : LieFacts G) (hO : OmegaStmt g G) (ψ : mcg g) {y γ : ℝ → Rep g G}
    {ρ σ : Rep g G} {z : ℝ → G} {z' : Mat n} (hz : HasDerivAt (fun s => toMat (z s)) z' 0)
    (hzc : ∀ᶠ s in 𝓝 (0 : ℝ), z s * (y s).ev (curve ψ) = (y s).ev (curve ψ) * z s)
    (hγ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e, (γ s).ev (mcgAct ψ (PresentedGroup.of e)) =
      if e = (0, true) then (y s).ev (mcgAct ψ (PresentedGroup.of e)) * z s
      else (y s).ev (mcgAct ψ (PresentedGroup.of e)))
    {q : ℤ} (hq : z 0 = ρ.ev (curve ψ) ^ q) {v : Z1 ρ} (hv : IsTangent y ρ v)
    (hvD : v ∈ twistDist ρ) {v' : Z1 σ} (hv' : IsTangent γ σ v') : v' ∈ twistDist σ := by
  have hTy : ∀ ρ e, (twist ψ ^ (-q) • ρ : Rep g G).ev (mcgAct ψ (PresentedGroup.of e)) =
      if e = (0, true) then ρ.ev (mcgAct ψ (PresentedGroup.of e)) * ρ.ev (curve ψ) ^ q
      else ρ.ev (mcgAct ψ (PresentedGroup.of e)) := by
    intro ρ e
    rw [twist_zpow_smul, twistBy_ev]
    rfl
  have hγ0 : ∀ e, σ.ev (mcgAct ψ (PresentedGroup.of e)) =
      if e = (0, true) then ρ.ev (mcgAct ψ (PresentedGroup.of e)) * z 0
      else ρ.ev (mcgAct ψ (PresentedGroup.of e)) := by
    have h1 := hγ.self_of_nhds
    rwa [hv'.1, hv.1] at h1
  generalize twist ψ ^ (-q) = T at hTy
  have hσ : σ = T⁻¹⁻¹ • ρ := by
    rw [inv_inv]
    refine rep_ext ψ fun e => ?_
    rw [hγ0, hTy, hq]
  have hw : HasDerivAt (fun s => toMat ((y s).ev (curve ψ) ^ q))
      (v.1 (curve ψ ^ q) * toMat (ρ.ev (curve ψ ^ q))) 0 := by
    have h1 := hv.2 (curve ψ ^ q)
    have h2 : ∀ s, (y s).ev (curve ψ ^ q) = (y s).ev (curve ψ) ^ q := fun s => map_zpow _ _ _
    simpa only [h2] using! h1
  have hw0 : (y 0).ev (curve ψ) ^ q = z 0 := by rw [hv.1, hq]
  have hX := diff_mem_fixAlg hL (hv.2 (curve ψ)) hz hw hw0 hzc
    fun s => ((Commute.refl ((y s).ev (curve ψ))).zpow_left q).eq
  have hσc : σ.ev (curve ψ) = (y 0).ev (curve ψ) := by
    rw [← mcgAct_of_zero, hγ0, hv.1]
    simp
  rw [← hσc] at hX
  obtain ⟨τ, hτD, hτ⟩ := exists_twist_cocycle hL hO ψ σ hX
  have hδ : v' - pull T⁻¹ hσ v = τ := by
    refine cocycle_ext ψ fun e => ?_
    have h1 := hv'.2 (mcgAct ψ (PresentedGroup.of e))
    have h2 := hv.smul T hσ (mcgAct ψ (PresentedGroup.of e))
    have hγe : (fun s => toMat ((γ s).ev (mcgAct ψ (PresentedGroup.of e)))) =ᶠ[𝓝 0] fun s =>
        toMat (if e = (0, true) then (y s).ev (mcgAct ψ (PresentedGroup.of e)) * z s
          else (y s).ev (mcgAct ψ (PresentedGroup.of e))) := by
      filter_upwards [hγ] with s hs
      rw [hs]
    have h1' := h1.congr_of_eventuallyEq hγe.symm
    simp only [hTy] at h2
    rw [hτ]
    have hγe0 := hγ0 e
    change v'.1 _ - (pull T⁻¹ hσ v).1 _ = _
    split_ifs at h1' h2 hγe0 ⊢ with he
    · exact sub_eq_of_products (hv.2 _) hz hw hw0 (by rw [hγe0, hv.1]) h1' h2
    · rw [mul_toMat_cancel _ (h1'.unique h2), sub_self]
  have hsum : v' = pull T⁻¹ hσ v + τ := by rw [← hδ]; abel
  rw [hsum]
  exact (twistDist σ).add_mem (pull_mem_twistDist hO _ hσ hvD) hτD

end Twist

end GoldmanDenseOrbits.Span
