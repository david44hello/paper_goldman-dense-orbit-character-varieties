-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairSquares

/-!
# Squares of roots of a simple ideal

A functional that vanishes on the squares of all roots vanishes on `e ⊗ e` for `e ∈ 𝔱 ∩ W`, where `W` is a
simple ideal. With an orthonormal family `e_i` of `𝔱 ∩ W` and `Λ_ij` the values of the functional, the operator
`C = ∑ Λ_ij ad e_i ad e_j` is zero on `W`. As `C` is of second order, this gives
`∑ Λ_ij [[e_i, Z], [e_j, V]] = 0` on `W`. For a root vector `Z` this reads `[Z', [Y, V]] = 0`, so `Y = 0`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} {T : Submodule ℝ (Mat n)} {U : Mat n}

/-- The symmetrized values of a functional on operators of rank one. -/
def symForm (φ : Op n →ₗ[ℝ] ℝ) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ :=
  (rkB n).compr₂ φ + ((rkB n).compr₂ φ).flip

theorem symForm_apply (φ : Op n →ₗ[ℝ] ℝ) (x y : Mat n) :
    symForm φ x y = φ (rkOp x y) + φ (rkOp y x) := rfl

theorem symForm_comm (φ : Op n →ₗ[ℝ] ℝ) (x y : Mat n) : symForm φ x y = symForm φ y x := by
  rw [symForm_apply, symForm_apply, add_comm]

theorem symForm_self (φ : Op n →ₗ[ℝ] ℝ) (x : Mat n) : symForm φ x x = 2 * φ (rkOp x x) := by
  rw [symForm_apply, two_mul]

/-- The projection to a stable subspace commutes with brackets. -/
theorem orthProj_lie (hL : LieFacts G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {X : Mat n}
    (hX : X ∈ lieAlg G) (Y : Mat n) : orthProj W ⁅X, Y⁆ = ⁅X, orthProj W Y⁆ :=
  orthProj_unique (lie_mem hL hW hX (orthProj_mem W Y)) fun Z hZ => by
    rw [← lie_sub, lie_left hL hX, ip_sub_orthProj W Y (lie_mem hL hW hX hZ), neg_zero]

namespace Frame

variable (hF : Frame G T U) (hL : LieFacts G)
include hF hL

/-- The projection to a stable subspace maps `𝔱` to itself. -/
theorem orthProj_mem_T {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {x : Mat n} (hx : x ∈ T) :
    orthProj W x ∈ T :=
  hF.self _ (hW.1 (orthProj_mem W x)) fun y hy => by
    rw [← orthProj_lie hL hW (hF.le hy), hF.lie_eq_zero hL hy hx, map_zero]

/-- The weights of the entries of a stable subspace lie in it. -/
theorem wt_mem_of_ent {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {V : Mat n} (hV : V ∈ W) {j k : Fin n}
    (h : ent U V j k ≠ 0) : wt T U j k ∈ W := by
  set w := wt T U j k with hw
  have hwT : w ∈ T := wt_mem _ _ _ _
  set u := w - orthProj W w with hu
  have huT : u ∈ T := T.sub_mem hwT (hF.orthProj_mem_T hL hW hwT)
  have h1 : ⁅u, V⁆ = 0 := by
    have h2 : ⁅u, V⁆ ∈ W := lie_mem hL hW (hF.le huT) hV
    rw [← ip_self_eq_zero, lie_mid hL (hW.1 hV)]
    exact ip_sub_orthProj W w (lie_mem hL hW (hW.1 hV) h2)
  have h3 := hF.ent_lie hL huT V j k
  rw [h1, ent_zero] at h3
  have h4 : ip w u = 0 := by
    have h5 := (mul_eq_zero.mp h3.symm).resolve_right h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left Complex.I_ne_zero)
  have h5 : ip u u = 0 := by
    conv_lhs => rw [hu, ip_sub_left, ip_comm (orthProj W w), ← hu, h4]
    rw [ip_sub_orthProj W w (orthProj_mem W w), sub_zero]
  have h6 : w = orthProj W w := sub_eq_zero.mp (ip_self_eq_zero.mp h5)
  rw [h6]
  exact orthProj_mem W w

/-- A functional that kills the squares of all roots kills the squares of all vectors of `𝔱 ∩ W`. -/
theorem square_eq_zero [ConnectedSpace G] {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    (φ : Op n →ₗ[ℝ] ℝ) (h : ∀ V ∈ lieAlg G, ∀ j k, ent U V j k ≠ 0 → φ (rkOp (wt T U j k) (wt T U j k)) = 0)
    {e : Mat n} (he : e ∈ W ⊓ T) : φ (rkOp e e) = 0 := by
  obtain ⟨m, f, hf, hexp⟩ := exists_onb (W ⊓ T)
  have hfT : ∀ i, f i ∈ T := fun i => (hf i).2
  have hfG : ∀ i, f i ∈ lieAlg G := fun i => hF.le (hfT i)
  have hWG := hW.1.1
  set Λ : Fin m → Fin m → ℝ := fun i j => symForm φ (f i) (f j) with hΛ
  have hΛs : ∀ i j, Λ i j = Λ j i := fun i j => symForm_comm φ _ _
  have hroot : ∀ V ∈ W, ∀ j k, ent U V j k ≠ 0 → wt T U j k ∈ W ⊓ T := fun V hV j k h1 =>
    ⟨hF.wt_mem_of_ent hL hW.1 hV h1, wt_mem _ _ _ _⟩
  -- the values of the form in the family
  have hform : ∀ x ∈ W ⊓ T, ∀ y ∈ W ⊓ T,
      symForm φ x y = ∑ i, ∑ j, ip x (f i) * ip y (f j) * Λ i j := by
    intro x hx y hy
    conv_lhs => rw [hexp x hx, hexp y hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hΛ,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- the contraction vanishes on `W`
  set C : Mat n → Mat n := fun V => ∑ i, ∑ j, Λ i j • ⁅f i, ⁅f j, V⁆⁆ with hC
  have hC0 : ∀ V ∈ W, C V = 0 := by
    intro V hV
    refine hF.eq_zero_of_ent fun a b => ?_
    by_cases h1 : ent U V a b = 0
    · have h2 : ∀ X : Mat n, ent U X a b = entL U a b X := fun X => rfl
      rw [h2, hC, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, ← h2, hF.ent_lie hL (hfT i), hF.ent_lie hL (hfT j), h1, mul_zero, mul_zero, smul_zero]
    · have h2 : ∀ X : Mat n, ent U X a b = entL U a b X := fun X => rfl
      have hw := hroot V hV a b h1
      have h3 : ((∑ i, ∑ j, ip (wt T U a b) (f i) * ip (wt T U a b) (f j) * Λ i j : ℝ) : ℂ) = 0 := by
        rw [← hform _ hw _ hw, symForm_self, h V (hWG hV) a b h1, mul_zero, Complex.ofReal_zero]
      have h4 : ent U (C V) a b =
          -(((∑ i, ∑ j, ip (wt T U a b) (f i) * ip (wt T U a b) (f j) * Λ i j : ℝ) : ℂ) * ent U V a b) := by
        rw [h2, hC, map_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← h2, hF.ent_lie hL (hfT i), hF.ent_lie hL (hfT j), Complex.real_smul]
        push_cast
        linear_combination ((Λ i j : ℂ) * (ip (wt T U a b) (f i) : ℂ) * (ip (wt T U a b) (f j) : ℂ) *
          ent U V a b) * Complex.I_sq
      rw [h4, h3, zero_mul, neg_zero]
  -- the second order part
  have hS : ∀ Z ∈ W, ∀ V ∈ W, ∑ i, ∑ j, Λ i j • ⁅⁅f i, Z⁆, ⁅f j, V⁆⁆ = 0 := by
    intro Z hZ V hV
    have h1 : C ⁅Z, V⁆ = ⁅C Z, V⁆ + ⁅Z, C V⁆ + ∑ i, ∑ j, Λ i j • ⁅⁅f j, Z⁆, ⁅f i, V⁆⁆ +
        ∑ i, ∑ j, Λ i j • ⁅⁅f i, Z⁆, ⁅f j, V⁆⁆ := by
      have h2 : ⁅C Z, V⁆ = ∑ i, ∑ j, Λ i j • ⁅⁅f i, ⁅f j, Z⁆⁆, V⁆ := by
        rw [← lie_skew, hC]
        simp only [lie_sum, ← Finset.sum_neg_distrib, lie_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_neg, lie_skew]
      have h3 : ⁅Z, C V⁆ = ∑ i, ∑ j, Λ i j • ⁅Z, ⁅f i, ⁅f j, V⁆⁆⁆ := by
        rw [hC]
        simp only [lie_sum, lie_smul]
      rw [h2, h3]
      simp only [hC, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [leibniz_lie (f j) Z V, lie_add, leibniz_lie (f i) ⁅f j, Z⁆ V, leibniz_lie (f i) Z ⁅f j, V⁆]
      simp only [smul_add]
      abel
    rw [hC0 _ (lie_mem hL hW.1 (hWG hZ) hV), hC0 Z hZ, hC0 V hV, zero_lie, lie_zero, add_zero, zero_add] at h1
    have h2 : ∑ i, ∑ j, Λ i j • ⁅⁅f j, Z⁆, ⁅f i, V⁆⁆ = ∑ i, ∑ j, Λ i j • ⁅⁅f i, Z⁆, ⁅f j, V⁆⁆ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hΛs]
    rw [h2, ← two_smul ℝ] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  -- the form vanishes on pairs with a root
  have hpair : ∀ V ∈ W, ∀ a b, ent U V a b ≠ 0 → ∀ x ∈ W ⊓ T, symForm φ (wt T U a b) x = 0 := by
    intro V₀ hV₀ a b h1 x hx
    have hw := hroot V₀ hV₀ a b h1
    by_cases hw0 : wt T U a b = 0
    · rw [hw0, map_zero, LinearMap.zero_apply]
    obtain ⟨Z, hZ, Z', hZ', -, hZ'0, h2, -⟩ :=
      hF.exists_root hL (fun x hx M hM => lie_mem hL hW.1 (hF.le hx) hM) hV₀ h1 hw0
    set Y := ∑ i, ∑ j, (Λ i j * ip (wt T U a b) (f i)) • f j with hY
    have hYm : Y ∈ W ⊓ T := Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hf j)
    have h3 : ∀ V ∈ W, ⁅Z', ⁅Y, V⁆⁆ = 0 := by
      intro V hV
      rw [← hS Z hZ V hV, ← lie_skew Y V, hY]
      simp only [lie_sum, lie_neg, ← Finset.sum_neg_distrib, lie_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [h2 _ (hfT i), smul_lie, smul_smul, ← smul_neg, ← lie_neg, lie_skew]
    have h4 := (eq_zero_or_eq_zero hL hW hZ' hYm.1 h3).resolve_left hZ'0
    have h5 : symForm φ (wt T U a b) x = ip Y x := by
      rw [hform _ hw _ hx, hY, ip_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ip_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ip_smul_left, ip_comm (f j)]
      ring
    rw [h5, h4, ip_zero_left]
  -- the form vanishes
  set Y := ∑ j, symForm φ e (f j) • f j with hY
  have hYm : Y ∈ W ⊓ T := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j)
  have hYx : ∀ x ∈ W ⊓ T, ip Y x = symForm φ e x := by
    intro x hx
    conv_rhs => rw [hexp x hx]
    rw [hY, ip_sum_left, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ip_smul_left, map_smul, smul_eq_mul, ip_comm (f j), mul_comm]
  have hY0 : Y = 0 := by
    refine eq_zero_of_centre hL hW hYm.1 fun V hV => hF.eq_zero_of_ent fun a b => ?_
    rw [hF.ent_lie hL hYm.2]
    by_cases h1 : ent U V a b = 0
    · rw [h1, mul_zero]
    · rw [ip_comm, hYx _ (hroot V hV a b h1), symForm_comm, hpair V hV a b h1 e he]
      simp
  have h1 := hYx e he
  rw [hY0, ip_zero_left, symForm_self] at h1
  linarith

end Frame

end GoldmanDenseOrbits.PairPos
