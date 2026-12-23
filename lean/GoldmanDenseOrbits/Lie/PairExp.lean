-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairProj

/-!
# Exponentials and elements in general position

Exponentials of the Lie algebra as group elements, derivatives of the adjoint action along them, and
stability of subspaces. For a generic element `A` the fixed algebra `𝔱` is commutative and equal to its own
centralizer in the Lie algebra, and one unitary matrix diagonalizes it.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Topology of the group -/

theorem continuous_toMat : Continuous (toMat : G → Mat n) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem toMat_injective : Function.Injective (toMat : G → Mat n) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem tendsto_iff_toMat {β : Type*} {l : Filter β} {h : β → G} {h₀ : G} :
    Tendsto h l (𝓝 h₀) ↔ Tendsto (fun s => toMat (h s)) l (𝓝 (toMat h₀)) := by
  rw [tendsto_subtype_rng, tendsto_subtype_rng]; rfl

theorem continuous_Ad (X : Mat n) : Continuous fun h : G => Ad h X :=
  (continuous_toMat.mul continuous_const).mul continuous_toMat.star

/-! ### Exponential lines -/

theorem exp_mul_neg (X : Mat n) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg_mul (X : Mat n) : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  simpa using exp_mul_neg (-X)

theorem exp_Ad (h : G) (X : Mat n) :
    NormedSpace.exp (Ad h X) = toMat h * NormedSpace.exp X * star (toMat h) :=
  Matrix.exp_units_conj ⟨toMat h, star (toMat h), toMat_mul_star h, star_mul_toMat h⟩ X

section
open scoped Matrix.Norms.Operator

theorem hasDerivAt_exp_line (X : Mat n) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- The derivative of a conjugation line, as a limit of quotients. -/
theorem tendsto_conj_line (X Y : Mat n) :
    Tendsto (fun s : ℝ => s⁻¹ • (NormedSpace.exp (s • X) * Y * NormedSpace.exp (-(s • X)) - Y)) (𝓝[≠] 0)
      (𝓝 ⁅X, Y⁆) := by
  have h1 := hasDerivAt_exp_line X
  have h2 := hasDerivAt_exp_line (-X)
  have h3 := (h1.mul_const Y).mul h2
  have h4 := h3.tendsto_slope_zero
  have h5 : X * Y * NormedSpace.exp ((0 : ℝ) • -X) + NormedSpace.exp ((0 : ℝ) • X) * Y * -X = ⁅X, Y⁆ := by
    simp [Ring.lie_def, sub_eq_add_neg]
  rw [h5] at h4
  refine h4.congr fun s => ?_
  simp

theorem tendsto_exp_line (X : Mat n) :
    Tendsto (fun s : ℝ => s⁻¹ • (NormedSpace.exp (s • X) - 1)) (𝓝[≠] 0) (𝓝 X) := by
  have h4 := (hasDerivAt_exp_line X).tendsto_slope_zero
  refine h4.congr fun s => ?_
  simp

theorem continuous_exp : Continuous (NormedSpace.exp : Mat n → Mat n) := NormedSpace.exp_continuous

/-- The exponential map is injective near `0`. -/
theorem exists_injOn_exp : ∃ U ∈ 𝓝 (0 : Mat n), InjOn (NormedSpace.exp : Mat n → Mat n) U := by
  have h : HasStrictFDerivAt (NormedSpace.exp : Mat n → Mat n)
      ((ContinuousLinearEquiv.refl ℝ (Mat n) : Mat n ≃L[ℝ] Mat n) : Mat n →L[ℝ] Mat n) 0 :=
    hasStrictFDerivAt_exp_zero
  refine ⟨(h.toOpenPartialHomeomorph _).source, ?_, ?_⟩
  · exact (h.toOpenPartialHomeomorph _).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source
  · exact (h.toOpenPartialHomeomorph _).injOn

end

theorem star_exp (X : Mat n) : star (NormedSpace.exp X) = NormedSpace.exp (star X) :=
  (Matrix.exp_conjTranspose X).symm

section Facts

variable (hL : LieFacts G)
include hL

/-- Elements of the Lie algebra are skew-Hermitian. -/
theorem star_of_mem {X : Mat n} (hX : X ∈ lieAlg G) : star X = -X := by
  have h1 : ∀ s : ℝ, NormedSpace.exp (s • star X) = NormedSpace.exp (s • (-X)) := fun s => by
    obtain ⟨h, hh⟩ := (hL.mem_iff X).mp hX s
    have h2 : star (toMat h) = NormedSpace.exp (s • star X) := by
      rw [hh, star_exp, star_smul, star_trivial]
    rw [← h2, smul_neg]
    calc star (toMat h) = star (toMat h) * (NormedSpace.exp (s • X) * NormedSpace.exp (-(s • X))) := by
          rw [exp_mul_neg, mul_one]
      _ = (star (toMat h) * toMat h) * NormedSpace.exp (-(s • X)) := by rw [hh, mul_assoc]
      _ = _ := by rw [star_mul_toMat, one_mul]
  have h3 := tendsto_exp_line (star X)
  simp_rw [h1] at h3
  exact tendsto_nhds_unique h3 (tendsto_exp_line (-X))

omit hL in
/-- The exponential as an element of `G`, for vectors of the Lie algebra. -/
def gexp (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (X : Mat n) : G :=
  open Classical in if h : ∃ g : G, toMat g = NormedSpace.exp X then h.choose else 1

omit hL in
theorem toMat_gexp_of_exists {X : Mat n} (h : ∃ g : G, toMat g = NormedSpace.exp X) :
    toMat (gexp G X) = NormedSpace.exp X := by
  rw [gexp, dite_eq_left h]; exact h.choose_spec

theorem toMat_gexp {X : Mat n} (hX : X ∈ lieAlg G) : toMat (gexp G X) = NormedSpace.exp X :=
  toMat_gexp_of_exists (by simpa using (hL.mem_iff X).mp hX 1)

theorem gexp_zero : gexp G (0 : Mat n) = 1 := toMat_injective (by
  rw [toMat_gexp hL (Submodule.zero_mem _), NormedSpace.exp_zero, toMat_one])

theorem gexp_neg {X : Mat n} (hX : X ∈ lieAlg G) : gexp G (-X) = (gexp G X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply toMat_injective
  rw [toMat_mul, toMat_gexp hL hX, toMat_gexp hL (Submodule.neg_mem _ hX), exp_neg_mul, toMat_one]

theorem Ad_gexp {X : Mat n} (hX : X ∈ lieAlg G) (Y : Mat n) :
    Ad (gexp G X) Y = NormedSpace.exp X * Y * NormedSpace.exp (-X) := by
  rw [Ad_apply, ← toMat_inv, ← gexp_neg hL hX, toMat_gexp hL hX, toMat_gexp hL (Submodule.neg_mem _ hX)]

/-- The derivative of the adjoint action is the bracket. -/
theorem tendsto_Ad_line {X : Mat n} (hX : X ∈ lieAlg G) (Y : Mat n) :
    Tendsto (fun s : ℝ => s⁻¹ • (Ad (gexp G (s • X)) Y - Y)) (𝓝[≠] 0) (𝓝 ⁅X, Y⁆) := by
  refine (tendsto_conj_line X Y).congr fun s => ?_
  rw [Ad_gexp hL (Submodule.smul_mem _ s hX)]

theorem continuous_gexp_line {X : Mat n} (hX : X ∈ lieAlg G) : Continuous fun s : ℝ => gexp G (s • X) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_toMat.mpr ?_
  simp_rw [toMat_gexp hL (Submodule.smul_mem _ _ hX)]
  exact ((continuous_exp.comp (continuous_id.smul continuous_const)).tendsto s)

theorem Ad_gexp_of_lie {X Y : Mat n} (hX : X ∈ lieAlg G) (h : ⁅X, Y⁆ = 0) : Ad (gexp G X) Y = Y := by
  have h1 : Commute X Y := by rwa [Ring.lie_def, sub_eq_zero] at h
  rw [Ad_gexp hL hX, (Commute.exp_left h1).eq, mul_assoc, exp_mul_neg, mul_one]

/-- A closed condition on a line passes to the bracket. -/
theorem lie_mem_of_line {V : Submodule ℝ (Mat n)} {X Y : Mat n} (hX : X ∈ lieAlg G) (hY : Y ∈ V)
    (h : ∀ s : ℝ, Ad (gexp G (s • X)) Y ∈ V) : ⁅X, Y⁆ ∈ V :=
  (Submodule.closed_of_finiteDimensional V).mem_of_tendsto (tendsto_Ad_line hL hX Y)
    (Eventually.of_forall fun s => V.smul_mem _ (V.sub_mem (h s) hY))

theorem lie_mem {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {X Y : Mat n} (hX : X ∈ lieAlg G)
    (hY : Y ∈ W) : ⁅X, Y⁆ ∈ W := lie_mem_of_line hL hX hY fun _ => hW.2 _ _ hY

theorem isAdStable_lieAlg : IsAdStable G (lieAlg G) := ⟨le_rfl, hL.ad_mem⟩

theorem lie_mem_lieAlg {X Y : Mat n} (hX : X ∈ lieAlg G) (hY : Y ∈ lieAlg G) : ⁅X, Y⁆ ∈ lieAlg G :=
  lie_mem hL (isAdStable_lieAlg hL) hX hY

/-! ### The inner product and brackets -/

omit hL in
theorem ip_lie_mid {Y : Mat n} (hY : star Y = -Y) (X Z : Mat n) : ip ⁅X, Y⁆ Z = ip X ⁅Y, Z⁆ := by
  have h1 : star ⁅Y, Z⁆ = Y * star Z - star Z * Y := by
    rw [Ring.lie_def, star_sub, star_mul, star_mul, hY]; noncomm_ring
  rw [ip, ip, h1, Ring.lie_def, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
    mul_assoc Y X, Matrix.trace_mul_comm Y, mul_assoc X (star Z)]

omit hL in
theorem ip_lie_left {X : Mat n} (hX : star X = -X) (Y Z : Mat n) : ip ⁅X, Y⁆ Z = - ip Y ⁅X, Z⁆ := by
  rw [← ip_lie_mid hX, ← lie_skew, ip_neg_left]

theorem lie_left {X : Mat n} (hX : X ∈ lieAlg G) (Y Z : Mat n) : ip ⁅X, Y⁆ Z = - ip Y ⁅X, Z⁆ :=
  ip_lie_left (star_of_mem hL hX) Y Z

theorem lie_mid {Y : Mat n} (hY : Y ∈ lieAlg G) (X Z : Mat n) : ip ⁅X, Y⁆ Z = ip X ⁅Y, Z⁆ :=
  ip_lie_mid (star_of_mem hL hY) X Z

/-! ### Exponentials generate -/

theorem eq_top_of_gexp [ConnectedSpace G] (S : Subgroup G) (h : ∀ X ∈ lieAlg G, gexp G X ∈ S) : S = ⊤ := by
  obtain ⟨V, hV, h1⟩ := hL.exp_nhds univ univ_mem
  have h2 : (S : Set G) ∈ 𝓝 (1 : G) := mem_of_superset hV fun k hk => by
    obtain ⟨X, hX, -, hk⟩ := h1 k hk
    have h3 : k = gexp G X := toMat_injective (by rw [hk, toMat_gexp hL hX])
    exact h3 ▸ h X hX
  have h3 : IsOpen (S : Set G) := S.isOpen_of_mem_nhds h2
  have h4 : IsClopen (S : Set G) := ⟨S.isClosed_of_isOpen h3, h3⟩
  exact SetLike.coe_injective (h4.eq_univ ⟨1, S.one_mem⟩)

/-- Subspaces stable under brackets are stable along exponential lines. -/
theorem Ad_gexp_mem {V : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ lieAlg G)
    (hV : ∀ Y ∈ V, ⁅X, Y⁆ ∈ V) {Y : Mat n} (hY : Y ∈ V) : Ad (gexp G X) Y ∈ V := by
  set F : ℝ → Mat n := fun s => Ad (gexp G (s • X)) Y with hF
  have hadd : ∀ s u : ℝ, F (s + u) = Ad (gexp G (s • X)) (F u) := fun s u => by
    have h1 : gexp G ((s + u) • X) = gexp G (s • X) * gexp G (u • X) := toMat_injective (by
      rw [toMat_mul, toMat_gexp hL (Submodule.smul_mem _ _ hX), toMat_gexp hL (Submodule.smul_mem _ _ hX),
        toMat_gexp hL (Submodule.smul_mem _ _ hX), add_smul, Matrix.exp_add_of_commute]
      exact ((Commute.refl X).smul_left s).smul_right u)
    simp only [hF, h1, Ad_mul]
  have hder : ∀ s Z, HasDerivAt (fun u => ip (F u) Z) (ip ⁅X, F s⁆ Z) s := fun s Z => by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 := ((continuous_functional ((ipForm n).flip Z)).tendsto _).comp (tendsto_Ad_line hL hX (F s))
    refine h1.congr fun u => ?_
    simp only [Function.comp_apply, map_smul, map_sub, ← hadd]
    rw [add_comm u s]
    rfl
  have hVp : ∀ Z, (∀ Y ∈ V, ip Z Y = 0) → ∀ Y ∈ V, ip ⁅X, Z⁆ Y = 0 := fun Z hZ Y hY => by
    rw [lie_left hL hX, hZ _ (hV Y hY), neg_zero]
  have hcom : ∀ Z, orthProj V ⁅X, Z⁆ = ⁅X, orthProj V Z⁆ := fun Z => by
    refine orthProj_unique (hV _ (orthProj_mem V Z)) fun Y hY => ?_
    rw [← lie_sub]
    exact hVp _ (fun Y hY => ip_sub_orthProj V Z hY) Y hY
  set q : ℝ → ℝ := fun s => ip (orthProj V (F s)) (orthProj V (F s)) with hq
  have hzero : ∀ s, HasDerivAt q 0 s := fun s => by
    have h1 : ∀ a b : Mat n, ip a b = ∑ c, ip a (matBasis n c) * matCoord n c b := fun a b => by
      conv_lhs => rw [← sum_matCoord b]
      rw [ip_sum_right]
      exact Finset.sum_congr rfl fun c _ => by rw [ip_smul_right, mul_comm]
    have h3 : ∀ Z, HasDerivAt (fun u => ip (orthProj V (F u)) Z) (ip ⁅X, orthProj V (F s)⁆ Z) s := fun Z => by
      have h4 := hder s (orthProj V Z)
      rw [← isSymOp_orthProj V, hcom] at h4
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      exact isSymOp_orthProj V _ _
    have h5 : ∀ φ : Mat n →ₗ[ℝ] ℝ, HasDerivAt (fun u => φ (orthProj V (F u))) (φ ⁅X, orthProj V (F s)⁆) s := by
      intro φ
      have h6 : Tendsto (fun u : ℝ => u⁻¹ • (orthProj V (F (s + u)) - orthProj V (F s))) (𝓝[≠] 0)
          (𝓝 ⁅X, orthProj V (F s)⁆) := by
        have h7 := ((continuous_op (orthProj V)).tendsto _).comp (tendsto_Ad_line hL hX (F s))
        rw [hcom] at h7
        refine h7.congr fun u => ?_
        simp only [Function.comp_apply, map_smul, map_sub, ← hadd]
        rw [add_comm u s]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      refine (((continuous_functional φ).tendsto _).comp h6).congr fun u => ?_
      simp only [Function.comp_apply, map_smul, map_sub]
    have h8 : HasDerivAt q (∑ c, (ip ⁅X, orthProj V (F s)⁆ (matBasis n c) * matCoord n c (orthProj V (F s)) +
        ip (orthProj V (F s)) (matBasis n c) * matCoord n c ⁅X, orthProj V (F s)⁆)) s := by
      have h9 : q = fun u => ∑ c, ip (orthProj V (F u)) (matBasis n c) * matCoord n c (orthProj V (F u)) := by
        funext u; exact h1 _ _
      rw [h9]
      exact HasDerivAt.fun_sum fun c _ => (h3 _).mul (h5 _)
    have h10 : ∑ c, (ip ⁅X, orthProj V (F s)⁆ (matBasis n c) * matCoord n c (orthProj V (F s)) +
        ip (orthProj V (F s)) (matBasis n c) * matCoord n c ⁅X, orthProj V (F s)⁆) = 0 := by
      rw [Finset.sum_add_distrib, ← h1, ← h1, lie_left hL hX]
      ring
    rwa [h10] at h8
  have hconst : q 1 = q 0 := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) 1 0
  have h0 : F 0 = Y := by simp only [hF, zero_smul, gexp_zero hL, Ad_one]
  have h1 : F 1 = Ad (gexp G X) Y := by simp only [hF, one_smul]
  have h2 : ip (F 1) (F 1) = ip Y Y := by rw [h1, ip_Ad]
  have h3 : q 0 = ip Y Y := by simp only [hq, h0, orthProj_of_mem hY]
  have h4 : ip (F 1 - orthProj V (F 1)) (F 1 - orthProj V (F 1)) = 0 := by
    have h5 := ip_sub_orthProj V (F 1) (orthProj_mem V (F 1))
    rw [ip_sub_left] at h5
    have h6 : ip (orthProj V (F 1)) (orthProj V (F 1)) = ip Y Y := by rw [← h3, ← hconst]
    rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_comm (orthProj V (F 1)) (F 1)]
    linarith
  rw [ip_self_eq_zero, sub_eq_zero] at h4
  rw [← h1, h4]
  exact orthProj_mem V _

/-- A subspace of the Lie algebra stable under brackets is stable under the adjoint action. -/
theorem isAdStable_of_lie [ConnectedSpace G] {V : Submodule ℝ (Mat n)} (hle : V ≤ lieAlg G)
    (hV : ∀ X ∈ lieAlg G, ∀ Y ∈ V, ⁅X, Y⁆ ∈ V) : IsAdStable G V := by
  let S : Subgroup G :=
    { carrier := {h | (∀ Y ∈ V, Ad h Y ∈ V) ∧ ∀ Y ∈ V, Ad h⁻¹ Y ∈ V}
      one_mem' := ⟨fun Y hY => by simpa using hY, fun Y hY => by simpa using hY⟩
      mul_mem' := fun {a b} ha hb => ⟨fun Y hY => by rw [Ad_mul]; exact ha.1 _ (hb.1 Y hY),
        fun Y hY => by rw [mul_inv_rev, Ad_mul]; exact hb.2 _ (ha.2 Y hY)⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  have h1 : S = ⊤ := eq_top_of_gexp hL S fun X hX =>
    ⟨fun Y hY => Ad_gexp_mem hL hX (hV X hX) hY, fun Y hY => by
      rw [← gexp_neg hL hX]
      exact Ad_gexp_mem hL (Submodule.neg_mem _ hX) (hV _ (Submodule.neg_mem _ hX)) hY⟩
  exact ⟨hle, fun h => (h1 ▸ Subgroup.mem_top h : h ∈ S).1⟩

/-- A vector commuting with the Lie algebra is fixed by the group. -/
theorem mem_centreAlg_of_lie [ConnectedSpace G] {Y : Mat n} (hY : Y ∈ lieAlg G)
    (h : ∀ X ∈ lieAlg G, ⁅X, Y⁆ = 0) : Y ∈ centreAlg G := by
  let S : Subgroup G :=
    { carrier := {h | Ad h Y = Y}
      one_mem' := Ad_one Y
      mul_mem' := fun {a b} ha hb => by
        change Ad (a * b) Y = Y
        rw [Ad_mul, show Ad b Y = Y from hb, show Ad a Y = Y from ha]
      inv_mem' := fun {a} ha => by
        change Ad a⁻¹ Y = Y
        conv_lhs => rw [← show Ad a Y = Y from ha, Ad_inv_Ad] }
  have h1 : S = ⊤ := eq_top_of_gexp hL S fun X hX => Ad_gexp_of_lie hL hX (h X hX)
  refine Submodule.mem_inf.mpr ⟨hY, (Submodule.mem_iInf _).mpr fun k => ?_⟩
  have h2 : Ad k Y = Y := (h1 ▸ Subgroup.mem_top k : k ∈ S)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, h2]
  exact sub_self _

end Facts

end GoldmanDenseOrbits.PairPos
