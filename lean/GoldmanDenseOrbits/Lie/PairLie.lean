-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairExp

/-!
# Two facts on brackets

* If `X, Y` lie in a simple ideal `W` and `[X, [Y, V]] = 0` for all `V ∈ W`, then `X = 0` or `Y = 0`.
* Root planes for the same root are not orthogonal: a root has multiplicity one.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} (hL : LieFacts G)
include hL

/-- A simple ideal has no central vectors. -/
theorem eq_zero_of_centre [ConnectedSpace G] {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) {Y : Mat n}
    (hY : Y ∈ W) (h : ∀ V ∈ W, ⁅Y, V⁆ = 0) : Y = 0 := by
  have hYG := hW.1.1 hY
  have h1 : ∀ X ∈ lieAlg G, ⁅X, Y⁆ = 0 := fun X hX => by
    have h2 : ⁅X, Y⁆ ∈ W := lie_mem hL hW.1 hX hY
    rw [← ip_self_eq_zero, lie_mid hL hYG, h _ h2, ip_zero_right]
  have h2 : Y ∈ centreAlg G := mem_centreAlg_of_lie hL hYG h1
  rw [← ip_self_eq_zero]
  exact hL.orth_centre W hW Y hY Y h2

/-- A simple ideal is prime. -/
theorem eq_zero_or_eq_zero [ConnectedSpace G] {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    {X Y : Mat n} (hX : X ∈ W) (hY : Y ∈ W) (h : ∀ V ∈ W, ⁅X, ⁅Y, V⁆⁆ = 0) : X = 0 ∨ Y = 0 := by
  have hWG := hW.1.1
  have hYG := hWG hY
  let J : Submodule ℝ (Mat n) :=
    { carrier := {X | X ∈ W ∧ ∀ V ∈ W, ⁅X, ⁅Y, V⁆⁆ = 0}
      zero_mem' := ⟨W.zero_mem, fun V _ => zero_lie _⟩
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun V hV => by
        rw [add_lie, ha.2 V hV, hb.2 V hV, add_zero]⟩
      smul_mem' := fun r a ha => ⟨W.smul_mem r ha.1, fun V hV => by rw [smul_lie, ha.2 V hV, smul_zero]⟩ }
  have hJ : IsAdStable G J := by
    refine isAdStable_of_lie hL (fun X hX => hWG hX.1) fun U hU X hX => ?_
    have hXG := hWG hX.1
    refine ⟨lie_mem hL hW.1 hU hX.1, fun V hV => ?_⟩
    have hYV : ⁅Y, V⁆ ∈ W := lie_mem hL hW.1 hYG hV
    set X' := ⁅X, U⁆ with hX'
    have hX'W : X' ∈ W := by rw [hX', ← lie_skew]; exact W.neg_mem (lie_mem hL hW.1 hU hX.1)
    have h1 : ⁅Y, X'⁆ = 0 := by
      have h2 : ⁅Y, X'⁆ ∈ W := lie_mem hL hW.1 hYG hX'W
      rw [← ip_self_eq_zero, lie_left hL hYG, hX', lie_left hL hXG, hX.2 _ h2, ip_zero_right]
      ring
    have h3 : ⁅X', ⁅Y, V⁆⁆ = ⁅X, ⁅U, ⁅Y, V⁆⁆⁆ := by
      rw [leibniz_lie X U, hX.2 V hV, lie_zero, add_zero]
    have h4 : ⁅X', ⁅Y, V⁆⁆ = ⁅Y, ⁅X', V⁆⁆ := by
      rw [leibniz_lie X' Y V, ← lie_skew X' Y, h1, neg_zero, zero_lie, zero_add]
    have h5 : ⁅X', ⁅Y, V⁆⁆ = 0 := by
      rw [← ip_self_eq_zero]
      nth_rewrite 1 [h3]
      rw [h4, lie_left hL hXG, hX.2 _ (lie_mem hL hW.1 (hWG hX'W) hV), ip_zero_right, neg_zero]
    rw [← lie_skew U X, neg_lie, ← hX', h5, neg_zero]
  have hXJ : X ∈ J := ⟨hX, h⟩
  rcases hW.2.2 J (fun Z hZ => hZ.1) hJ with h1 | h1
  · left
    rw [h1] at hXJ
    exact (Submodule.mem_bot ℝ).mp hXJ
  · right
    have hYJ : Y ∈ J := by rw [h1]; exact hY
    refine eq_zero_of_centre hL hW hY fun V hV => ?_
    rw [← ip_self_eq_zero, lie_left hL hYG, hYJ.2 V hV, ip_zero_right, neg_zero]

/-- Two vectors in root planes for the same root, one orthogonal to the plane of the other: one is zero. -/
theorem multiplicity_one {T : Submodule ℝ (Mat n)} (hT : T ≤ lieAlg G)
    (hself : ∀ V ∈ lieAlg G, (∀ x ∈ T, ⁅x, V⁆ = 0) → V ∈ T) {a : Mat n → ℝ} {x₁ : Mat n} (hx₁ : x₁ ∈ T)
    (ha : a x₁ ≠ 0) {Z Z' Y Y' : Mat n} (hZ : Z ∈ lieAlg G) (hZ' : Z' ∈ lieAlg G) (hY : Y ∈ lieAlg G)
    (hY' : Y' ∈ lieAlg G) (h1 : ∀ x ∈ T, ⁅x, Z⁆ = a x • Z') (h2 : ∀ x ∈ T, ⁅x, Z'⁆ = -(a x • Z))
    (h3 : ∀ x ∈ T, ⁅x, Y⁆ = a x • Y') (h4 : ∀ x ∈ T, ⁅x, Y'⁆ = -(a x • Y)) (o1 : ip Z Y = 0)
    (o2 : ip Z' Y = 0) (hne : Z ≠ 0) : Y = 0 := by
  have o3 : ip Z Y' = 0 := by
    have h5 := lie_left hL (hT hx₁) Y Z
    rw [h3 _ hx₁, h1 _ hx₁, ip_smul_left, ip_smul_right, ip_comm Y, o2, mul_zero, neg_zero] at h5
    rw [ip_comm]
    exact (mul_eq_zero.mp h5).resolve_left ha
  have o4 : ip Z' Y' = 0 := by
    have h5 := lie_left hL (hT hx₁) Y Z'
    rw [h3 _ hx₁, h2 _ hx₁, ip_smul_left, ip_neg_right, ip_smul_right, ip_comm Y, o1, mul_zero, neg_zero,
      neg_zero] at h5
    rw [ip_comm]
    exact (mul_eq_zero.mp h5).resolve_left ha
  have hzero : ∀ P ∈ lieAlg G, (∀ x ∈ T, ⁅x, P⁆ = 0) → (∀ x ∈ T, ip P x = 0) → P = 0 := fun P hP h5 h6 =>
    ip_self_eq_zero.mp (h6 P (hself P hP h5))
  have r1 : ∀ x ∈ T, ⁅Z, x⁆ = -(a x • Z') := fun x hx => by rw [← lie_skew, h1 x hx]
  have r2 : ∀ x ∈ T, ⁅Z', x⁆ = a x • Z := fun x hx => by rw [← lie_skew, h2 x hx, neg_neg]
  have r3 : ∀ x ∈ T, ⁅Y, x⁆ = -(a x • Y') := fun x hx => by rw [← lie_skew, h3 x hx]
  have r4 : ∀ x ∈ T, ⁅Y', x⁆ = a x • Y := fun x hx => by rw [← lie_skew, h4 x hx, neg_neg]
  have p1 : ⁅Z, Y⁆ + ⁅Z', Y'⁆ = 0 := by
    refine hzero _ (Submodule.add_mem _ (lie_mem_lieAlg hL hZ hY) (lie_mem_lieAlg hL hZ' hY')) ?_ ?_
    · intro x hx
      rw [lie_add, leibniz_lie x Z Y, leibniz_lie x Z' Y', h1 x hx, h2 x hx, h3 x hx, h4 x hx]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · intro x hx
      rw [ip_add_left, lie_mid hL hY, lie_mid hL hY', r3 x hx, r4 x hx, ip_neg_right, ip_smul_right,
        ip_smul_right, o3, o2]
      ring
  have p2 : ⁅Z, Y'⁆ - ⁅Z', Y⁆ = 0 := by
    refine hzero _ (Submodule.sub_mem _ (lie_mem_lieAlg hL hZ hY') (lie_mem_lieAlg hL hZ' hY)) ?_ ?_
    · intro x hx
      rw [lie_sub, leibniz_lie x Z Y', leibniz_lie x Z' Y, h1 x hx, h2 x hx, h3 x hx, h4 x hx]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      abel
    · intro x hx
      rw [ip_sub_left, lie_mid hL hY, lie_mid hL hY', r3 x hx, r4 x hx, ip_neg_right, ip_smul_right,
        ip_smul_right, o1, o4]
      ring
  set H := ⁅Z, Z'⁆ with hH
  have hHT : H ∈ T := by
    refine hself _ (lie_mem_lieAlg hL hZ hZ') fun x hx => ?_
    rw [hH, leibniz_lie, h1 x hx, h2 x hx]
    simp
  have hZZ : 0 < ip Z Z := lt_of_le_of_ne (ip_self_nonneg Z) fun h => hne (ip_self_eq_zero.mp h.symm)
  have q1 : ip H x₁ ≠ 0 := by
    rw [hH, lie_mid hL hZ', r2 _ hx₁, ip_smul_right]
    exact mul_ne_zero ha hZZ.ne'
  have q2 : ip H H = a H * ip Z Z := by
    conv_lhs => rw [hH, lie_mid hL hZ', ← hH, r2 _ hHT, ip_smul_right]
  have q3 : 0 < a H := by
    have h5 : 0 < ip H H := lt_of_le_of_ne (ip_self_nonneg H) fun h => q1 (by
      rw [ip_self_eq_zero.mp h.symm, ip_zero_left])
    rw [q2] at h5
    exact (pos_iff_pos_of_mul_pos h5).mpr hZZ
  have s1 : ip ⁅Z, Y⁆ ⁅Z, Y⁆ = ip Y' ⁅Z', ⁅Z, Y⁆⁆ := by
    conv_lhs => rw [show ⁅Z, Y⁆ = -⁅Z', Y'⁆ from eq_neg_of_add_eq_zero_left p1]
    rw [ip_neg_left, ip_neg_right, ← ip_neg_right, ← show ⁅Z, Y⁆ = -⁅Z', Y'⁆ from eq_neg_of_add_eq_zero_left p1,
      lie_left hL hZ', neg_neg]
  have s2 : ip ⁅Z, Y'⁆ ⁅Z, Y'⁆ = - ip Y' ⁅Z, ⁅Z', Y⁆⁆ := by
    rw [lie_left hL hZ, show ⁅Z, Y'⁆ = ⁅Z', Y⁆ from sub_eq_zero.mp p2]
  have s3 : ip ⁅Z, Y⁆ ⁅Z, Y⁆ + ip ⁅Z, Y'⁆ ⁅Z, Y'⁆ = -(a H * ip Y' Y') := by
    have h5 : ⁅Z', ⁅Z, Y⁆⁆ - ⁅Z, ⁅Z', Y⁆⁆ = -⁅H, Y⁆ := by
      rw [leibniz_lie Z' Z Y, add_sub_cancel_right, ← lie_skew Z' Z, neg_lie]
    rw [s1, s2, ← sub_eq_add_neg, ← ip_sub_right, h5, h3 _ hHT, ip_neg_right, ip_smul_right]
  have s4 : ip Y' Y' = 0 := by
    have h5 := ip_self_nonneg ⁅Z, Y⁆
    have h6 := ip_self_nonneg ⁅Z, Y'⁆
    have h7 := ip_self_nonneg Y'
    have h8 : a H * ip Y' Y' ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h8 q3) h7
  have s5 : a x₁ • Y = 0 := by
    have h5 := h4 _ hx₁
    rw [ip_self_eq_zero.mp s4, lie_zero] at h5
    exact neg_eq_zero.mp h5.symm
  exact (smul_eq_zero.mp s5).resolve_left ha

end GoldmanDenseOrbits.PairPos
