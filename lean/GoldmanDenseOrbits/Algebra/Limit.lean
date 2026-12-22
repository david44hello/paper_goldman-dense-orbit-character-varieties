-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Algebra.Twist

/-!
# Limits along the curves `a ^ k b`

For a pair of curves `a, b` meeting once the curves `a ^ k b` are again nonseparating, and
`k⁻¹ u (a ^ k b)` converges to the projection of `u(a)` to the fixed Lie space of `ρ(a)`. So the algebra of
the infinitesimal twists contains the limits (12) of `k⁻² N` along these curves, and in general position it
contains the rank-one operators (13) of the twist vectors in the simple blocks.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} {ρ : Rep g G}

/-- The values of a cocycle on powers. -/
theorem Z1.map_pow (u : Z1 ρ) (x : SurfaceGroup g) {A Z : Mat n} (hA : Ad (ρ.ev x) A = A)
    (h : u.1 x = A + (Ad (ρ.ev x) Z - Z)) (k : ℕ) :
    u.1 (x ^ k) = (k : ℝ) • A + (Ad (ρ.ev x ^ k) Z - Z) := by
  induction k with
  | zero => simp [Z1.map_one]
  | succ k ih =>
    rw [_root_.pow_succ', Z1.map_mul, ih, h, map_add, map_smul, hA, map_sub, ← Ad_mul, ← _root_.pow_succ',
      Nat.cast_succ, add_smul, one_smul]
    abel

/-- The normalized values along `x ^ k y` converge to the projection of `u(x)`. -/
theorem tendsto_slide (hK : ∀ h : G, ∀ X ∈ lieAlg G, Ad h X ∈ lieAlg G) (u : Z1 ρ) (x y : SurfaceGroup g)
    {l : Filter ℕ} (hl : l ≤ atTop) {t : G} (ht : Tendsto (fun k => ρ.ev x ^ k) l (𝓝 t)) :
    Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • u.1 (x ^ k * y)) l (𝓝 (orthProj (fixAlg (ρ.ev x)) (u.1 x))) := by
  obtain ⟨Z, hZ⟩ := exists_mean hK (ρ.ev x) (u.2.1 x)
  set A := orthProj (fixAlg (ρ.ev x)) (u.1 x) with hA
  have hAf : Ad (ρ.ev x) A = A := (mem_fixAlg.mp (orthProj_mem _ _)).2
  have h1 : ∀ k : ℕ, u.1 (x ^ k * y) = (k : ℝ) • A + (Ad (ρ.ev x ^ k) (Z + u.1 y) - Z) := by
    intro k
    rw [Z1.map_mul, Z1.map_pow u x hAf hZ, ev_pow, map_add]
    abel
  have h2 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have h3 : Tendsto (fun k => Ad (ρ.ev x ^ k) (Z + u.1 y) - Z) l (𝓝 (Ad t (Z + u.1 y) - Z)) :=
    (((continuous_Ad_apply (Z + u.1 y)).tendsto t).comp ht).sub tendsto_const_nhds
  have h4 := (h2.smul h3).const_add A
  rw [zero_smul, add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hl (eventually_ne_atTop 0)] with k hk
  rw [h1, smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul]

variable [NeZero g] (hS : SymplecticFacts ρ)

include hS

/-- The limits (12) lie in the algebra. -/
theorem exists_limitOp [CompactSpace G] (hgood : IsGoodRep ρ) (ψ : mcg g) {t : G}
    (ht : t ∈ closure (Subgroup.zpowers (ρ.ev (curve ψ)) : Set G))
    (hreg : IsRegularElt (t * ρ.ev (curveB ψ))) : ∃ L ∈ twistAlg ρ, ∀ u v : Z1 ρ,
      omegaH ρ (L (cls ρ u)) (cls ρ v) =
        ip (orthProj (fixAlg (t * ρ.ev (curveB ψ))) (orthProj (fixAlg (ρ.ev (curve ψ))) (u.1 (curve ψ))))
          (orthProj (fixAlg (ρ.ev (curve ψ))) (v.1 (curve ψ))) := by
  have := hS.finite
  obtain ⟨L, hL⟩ := exists_twistOp hS (curve ψ) (orthProj (fixAlg (t * ρ.ev (curveB ψ))))
  obtain ⟨l, hl, hlt⟩ := mapClusterPt_iff_ultrafilter.mp
    (mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr ht)
  choose N hN using fun k => exists_isInfTwist hS (curve (ψ * slideClass g k))
  have hregk : ∀ k, IsRegularElt (ρ.ev (curve (ψ * slideClass g k))) := fun k =>
    (hgood.pair (ψ * slideClass g k)).left.regular
  have hev : Tendsto (fun k => ρ.ev (curve (ψ * slideClass g k))) l (𝓝 (t * ρ.ev (curveB ψ))) := by
    simp_rw [curve_slide, ev_mul, ev_pow]
    exact hlt.mul tendsto_const_nhds
  refine ⟨L, mem_of_tendsto_form hS.nd (Subalgebra.toSubmodule (twistAlg ρ)) (l := (l : Filter ℕ))
    (N := fun k => ((k : ℝ)⁻¹ * (k : ℝ)⁻¹) • N k) (fun k => ?_) fun a b => ?_, hL⟩
  · exact Submodule.smul_mem _ _ (Algebra.subset_adjoin ⟨_, hregk k, hN k⟩)
  · obtain ⟨u, rfl⟩ := cls_surjective ρ a
    obtain ⟨v, rfl⟩ := cls_surjective ρ b
    rw [hL]
    refine (tendsto_orthProj_fixAlg l hev hregk hreg (tendsto_slide hS.lie.ad_mem u _ (curveB ψ) hl hlt)
      (tendsto_slide hS.lie.ad_mem v _ (curveB ψ) hl hlt)).congr fun k => ?_
    have h1 : omegaH ρ ((((k : ℝ)⁻¹ * (k : ℝ)⁻¹) • N k) (cls ρ u)) (cls ρ v) =
        (k : ℝ)⁻¹ * (k : ℝ)⁻¹ * omegaH ρ (N k (cls ρ u)) (cls ρ v) := by
      rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h1, (hN k).form hS.omega, map_smul, ip_smul_left, ip_smul_right, curve_slide, mul_assoc]

/-- The rank-one operators (13) of the twist vectors in a simple block lie in the algebra. -/
theorem rankOne_mem_twistAlg [CompactSpace G] (hgood : IsGoodRep ρ) (ψ : mcg g)
    {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) {e : Mat n}
    (he : e ∈ W ⊓ fixAlg (ρ.ev (curve ψ))) {w : H1 ρ} (hw : IsTw ρ (curve ψ) e w) :
    rankOneOp (omegaH ρ) w ∈ twistAlg ρ := by
  obtain ⟨m, c, t, ht, hreg, hsum⟩ := (hgood.pair ψ).spans W hW e he
  choose L hLA hL using fun j => exists_limitOp hS hgood ψ (ht j) (hreg j)
  have h : rankOneOp (omegaH ρ) w = ∑ j, c j • L j := by
    refine hS.op_ext fun u v => ?_
    have h1 := hsum _ (orthProj_mem (fixAlg (ρ.ev (curve ψ))) (u.1 (curve ψ))) _
      (orthProj_mem (fixAlg (ρ.ev (curve ψ))) (v.1 (curve ψ)))
    rw [ip_orthProj_right _ he.2, ip_orthProj_right _ he.2] at h1
    have h2 : omegaH ρ (rankOneOp (omegaH ρ) w (cls ρ u)) (cls ρ v) =
        ip e (u.1 (curve ψ)) * ip e (v.1 (curve ψ)) := by
      rw [rankOneOp, LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply, hw, hw, smul_eq_mul,
        neg_mul_neg]
    rw [h2, h1, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hL, smul_eq_mul]
  rw [h]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hLA j) _

end GoldmanDenseOrbits.MaximalAlgebra
