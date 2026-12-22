-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Chart.Exp
public import GoldmanDenseOrbits.Chart.Cocycle

/-!
# A slice for the conjugation action on tuples

Let `b` be a tuple in `G` with which only central elements commute. In logarithmic coordinates at `b`
there is a linear complement of the coboundaries, the image of an injective linear map `ι`, such that
every tuple near `b` is conjugate to one with coordinates in it, and two such tuples near `b` are
conjugate only if they are equal, by central elements only.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Chart

variable {n g e : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Central vectors and elements -/

/-- A matrix that commutes with a one-parameter group commutes with its generator. -/
theorem comm_of_comm_exp {A X : Mat n}
    (h : ∀ t : ℝ, A * NormedSpace.exp (t • X) = NormedSpace.exp (t • X) * A) : A * X = X * A := by
  have h1 := (hasDerivAt_exp_smul X).const_mul A
  have h2 := (hasDerivAt_exp_smul X).mul_const A
  simp only [h] at h1
  exact h1.unique h2

theorem Ad_eq_self_iff (h : G) (X : Mat n) : Ad h X = X ↔ toMat h * X = X * toMat h := by
  rw [Ad_apply]
  constructor
  · intro h1
    conv_rhs => rw [← h1]
    rw [mul_assoc, star_mul_toMat, mul_one]
  · intro h1
    rw [h1, mul_assoc, toMat_mul_star, mul_one]

/-- A tuple with small centralizer fixes only the centre of the Lie algebra. -/
theorem IsTop.isInfTop (hL : LieFacts G) {S : Type*} {b : S → G} (hb : IsTop b) : IsInfTop b := by
  intro X hX hfix
  refine mem_centreAlg.mpr ⟨hX, fun h => (Ad_eq_self_iff h X).mpr (comm_of_comm_exp fun t => ?_)⟩
  have hk := toMat_expG hL ((lieAlg G).smul_mem t hX)
  have h1 : (expG (t • X) : G) ∈ Subgroup.center G := by
    refine hb _ fun s => toMat_injective ?_
    rw [toMat_mul, toMat_mul, hk]
    have h2 : Commute (toMat (b s)) X := (Ad_eq_self_iff _ _).mp (hfix s)
    exact ((h2.smul_right t).exp_right).eq.symm
  rw [← hk, ← toMat_mul, ← toMat_mul, Subgroup.mem_center_iff.mp h1 h]

/-- Exponentials of central vectors are central. -/
theorem expG_mem_center (hL : LieFacts G) {Z : Mat n} (hZ : Z ∈ centreAlg G) :
    (expG Z : G) ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro h
  apply toMat_injective
  rw [toMat_mul, toMat_mul, toMat_expG hL (centreAlg_le hZ)]
  have h2 : Commute (toMat h) Z := (Ad_eq_self_iff _ _).mp ((mem_centreAlg.mp hZ).2 h)
  exact h2.exp_right.eq

/-- Central vectors commute with the Lie algebra. -/
theorem commute_central (hL : LieFacts G) {Y Z : Mat n} (hY : Y ∈ lieAlg G) (hZ : Z ∈ centreAlg G) :
    Commute Y Z := by
  refine (comm_of_comm_exp (A := Z) (X := Y) fun t => ?_).symm
  obtain ⟨h, hh⟩ := (hL.mem_iff Y).mp hY t
  rw [← hh]
  exact ((Ad_eq_self_iff _ _).mp ((mem_centreAlg.mp hZ).2 h)).symm

/-! ### Projections -/

/-- The orthogonal projection to a subspace, as a continuous linear map. -/
def projL (W : Submodule ℝ (Mat n)) : Mat n →L[ℝ] W :=
  LinearMap.toContinuousLinearMap ((orthProj W).codRestrict W (orthProj_mem W))

theorem projL_coe (W : Submodule ℝ (Mat n)) (X : Mat n) : (projL W X : Mat n) = orthProj W X := rfl

theorem orthProj_of_mem {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : orthProj W X = X :=
  (sub_eq_zero.mp (ip_self_eq_zero.mp
    (ip_sub_orthProj W X (W.sub_mem hX (orthProj_mem W X))))).symm

theorem projL_of_mem {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : projL W X = ⟨X, hX⟩ :=
  Subtype.ext (orthProj_of_mem hX)

theorem orthProj_central {Z : Mat n} (hZ : Z ∈ centreAlg G) : orthProj (ssAlg G) Z = 0 := by
  have h1 := ip_sub_orthProj (ssAlg G) Z (orthProj_mem (ssAlg G) Z)
  have h2 := (orthProj_mem (ssAlg G) Z).2 Z hZ
  rw [ip_sub_left, ip_comm, h2, zero_sub, neg_eq_zero] at h1
  exact ip_self_eq_zero.mp h1

/-- Every element near a central one is the exponential of a small vector orthogonal to the centre,
times a central element. -/
theorem eventually_exp_mul_center (hL : LieFacts G) {O : Set (ssAlg G)} (hO : O ∈ 𝓝 0) {z : G}
    (hz : z ∈ Subgroup.center G) :
    ∀ᶠ h in 𝓝 z, ∃ Y ∈ O, ∃ w ∈ Subgroup.center G, h = expG (Y : Mat n) * w := by
  have h1 : (projL (ssAlg G)) ⁻¹' O ∈ 𝓝 (0 : Mat n) := by
    refine (projL (ssAlg G)).continuous.continuousAt.preimage_mem_nhds ?_
    rwa [map_zero]
  obtain ⟨V, hV, hVU⟩ := hL.exp_nhds _ h1
  have h2 : Tendsto (fun h : G => h * z⁻¹) (𝓝 z) (𝓝 1) := by
    have h3 : Continuous fun h : G => h * z⁻¹ := continuous_id.mul continuous_const
    simpa using h3.tendsto z
  filter_upwards [h2 hV] with h hh
  obtain ⟨X, hX, hXO, hhX⟩ := hVU _ hh
  obtain ⟨Z, hZ, Y, hY, rfl⟩ := exists_decomp hX
  have h4 : projL (ssAlg G) (Y + Z) = ⟨Y, hY⟩ := by
    apply Subtype.ext
    rw [projL_coe, map_add, orthProj_central hZ, orthProj_of_mem hY, add_zero]
  rw [mem_preimage, h4] at hXO
  refine ⟨⟨Y, hY⟩, hXO, expG Z * z, mul_mem (expG_mem_center hL hZ) hz, ?_⟩
  have h5 : h * z⁻¹ = expG Y * expG Z := by
    apply toMat_injective
    rw [hhX, toMat_mul, toMat_expG hL (ssAlg_le hY), toMat_expG hL (centreAlg_le hZ)]
    exact NormedSpace.exp_add_of_commute (commute_central hL (ssAlg_le hY) hZ)
  rw [← mul_assoc, ← h5, inv_mul_cancel_right]

/-! ### Coordinates on tuples -/

/-- The tuple with logarithmic coordinates `X` at `b`. -/
def tup (b : Gen g → G) (X : Gen g → lieAlg G) : Gen g → G := fun s => expG (X s : Mat n) * b s

/-- The matrices of a tuple. -/
def matTup (c : Gen g → G) : Gen g → Mat n := fun s => toMat (c s)

/-- Conjugation of a tuple. -/
def conjT (h : G) (c : Gen g → G) : Gen g → G := fun s => h * c s * h⁻¹

/-- Logarithmic coordinates at `b`, for a given logarithm `L`. -/
def logTup (L : Mat n → Mat n) (b : Gen g → G) (m : Gen g → Mat n) : Gen g → lieAlg G := fun s =>
  projL (lieAlg G) (L (m s * star (toMat (b s))))

theorem continuous_matTup : Continuous (matTup : (Gen g → G) → Gen g → Mat n) :=
  continuous_pi fun s => continuous_toMat.comp (continuous_apply s)

theorem matTup_injective : Function.Injective (matTup : (Gen g → G) → Gen g → Mat n) :=
  fun _ _ h => funext fun s => toMat_injective (congrFun h s)

theorem continuous_tup (hL : LieFacts G) (b : Gen g → G) : Continuous (tup b) :=
  continuous_pi fun s => ((continuous_expG hL).comp (continuous_apply s)).mul continuous_const

theorem tup_zero (hL : LieFacts G) (b : Gen g → G) : tup b 0 = b := by
  funext s
  change expG (0 : Mat n) * b s = b s
  rw [expG_zero hL, one_mul]

theorem conjT_one (c : Gen g → G) : conjT 1 c = c := by funext s; simp [conjT]

/-- Central factors act trivially. -/
theorem conjT_mul_center (h : G) {z : G} (hz : z ∈ Subgroup.center G) (c : Gen g → G) :
    conjT (h * z) c = conjT h c := by
  funext s
  have h1 := Subgroup.mem_center_iff.mp hz (c s)
  simp only [conjT, mul_inv_rev]
  calc h * z * c s * (z⁻¹ * h⁻¹) = h * (z * c s) * z⁻¹ * h⁻¹ := by group
    _ = _ := by rw [← h1]; group

section Log

variable {L : Mat n → Mat n} (b : Gen g → G)

theorem analyticAt_logTup (hLa : AnalyticAt ℝ L 1) : AnalyticAt ℝ (logTup L b) (matTup b) := by
  refine analyticAt_pi_iff.mpr fun s => ?_
  have h1 : AnalyticAt ℝ (fun m : Gen g → Mat n => m s * star (toMat (b s))) (matTup b) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Gen g => Mat n) s).analyticAt _).mul
      analyticAt_const
  have h2 : AnalyticAt ℝ L (matTup b s * star (toMat (b s))) := by
    rw [matTup, toMat_mul_star]; exact hLa
  exact ((projL (lieAlg G)).analyticAt _).comp
    (AnalyticAt.comp (g := L) (f := fun m : Gen g → Mat n => m s * star (toMat (b s))) h2 h1)

theorem logTup_self (hL1 : L 1 = 0) : logTup L b (matTup b) = 0 := by
  funext s
  rw [logTup, matTup, toMat_mul_star, hL1, map_zero]; rfl

theorem eventually_logTup_tup (hL : LieFacts G)
    (hl : ∀ᶠ X in 𝓝 0, L (NormedSpace.exp X) = X) :
    ∀ᶠ X in 𝓝 0, logTup L b (matTup (tup b X)) = X := by
  have h1 : ∀ s : Gen g, ∀ᶠ X : Gen g → lieAlg G in 𝓝 0, L (NormedSpace.exp (X s : Mat n)) = X s := by
    intro s
    have h2 : Continuous fun X : Gen g → lieAlg G => (X s : Mat n) :=
      continuous_subtype_val.comp (continuous_apply s)
    exact (h2.tendsto' 0 0 rfl).eventually hl
  filter_upwards [eventually_all.mpr h1] with X hX
  funext s
  rw [logTup, matTup, tup, toMat_mul, mul_assoc, toMat_mul_star, mul_one, toMat_expG hL (X s).2, hX s]
  exact projL_of_mem (X s).2

theorem eventually_tup_logTup (hL : LieFacts G)
    (hl : ∀ᶠ X in 𝓝 0, L (NormedSpace.exp X) = X) :
    ∀ᶠ c in 𝓝 b, tup b (logTup L b (matTup c)) = c := by
  have h1 : ∀ s : Gen g, ∀ᶠ c : Gen g → G in 𝓝 b,
      L (toMat (c s * (b s)⁻¹)) ∈ lieAlg G ∧ expG (L (toMat (c s * (b s)⁻¹))) = c s * (b s)⁻¹ := by
    intro s
    have h2 : Continuous fun c : Gen g → G => c s * (b s)⁻¹ :=
      (continuous_apply s).mul continuous_const
    exact (h2.tendsto' b 1 (mul_inv_cancel _)).eventually (eventually_log_mem hL hl)
  filter_upwards [eventually_all.mpr h1] with c hc
  funext s
  obtain ⟨h2, h3⟩ := hc s
  rw [toMat_mul, toMat_inv] at h2 h3
  change expG (projL (lieAlg G) (L (toMat (c s) * star (toMat (b s)))) : Mat n) * b s = c s
  rw [projL_of_mem h2, h3, inv_mul_cancel_right]

end Log

/-! ### The slice map -/

/-- The derivative of conjugating and moving a group element at once. -/
theorem hasDerivAt_conj_curve (X Y : Mat n) (h : G) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y) * (NormedSpace.exp (t • X) * toMat h) *
      star (NormedSpace.exp (t • Y)) * star (toMat h))
        (Y + X + toMat h * star Y * star (toMat h)) 0 := by
  have h1 := hasDerivAt_exp_smul Y
  have h2 := (hasDerivAt_exp_smul X).mul_const (toMat h)
  have h3 : HasDerivAt (fun t : ℝ => star (NormedSpace.exp (t • Y))) (star Y) 0 :=
    (starL n).hasFDerivAt.comp_hasDerivAt 0 h1
  have h4 := ((h1.mul h2).mul h3).mul_const (star (toMat h))
  refine h4.congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul, add_mul,
    mul_assoc, toMat_mul_star]

section SliceMap

variable (b : Gen g → G) (ι : (Fin e → ℝ) →L[ℝ] (Gen g → lieAlg G))

/-- The matrices of the conjugate of a tuple in logarithmic coordinates. -/
def sliceMat (p : ssAlg G × (Fin e → ℝ)) : Gen g → Mat n := fun s =>
  NormedSpace.exp (p.1 : Mat n) * (NormedSpace.exp (ι p.2 s : Mat n) * toMat (b s)) *
    star (NormedSpace.exp (p.1 : Mat n))

theorem sliceMat_eq (hL : LieFacts G) (p : ssAlg G × (Fin e → ℝ)) :
    sliceMat b ι p = matTup (conjT (expG (p.1 : Mat n)) (tup b (ι p.2))) := by
  funext s
  simp only [sliceMat, matTup, conjT, tup, toMat_mul, toMat_inv, toMat_expG hL (ssAlg_le p.1.2),
    toMat_expG hL (ι p.2 s).2]

theorem analyticAt_coord (s : Gen g) (y : Fin e → ℝ) :
    AnalyticAt ℝ (fun y => NormedSpace.exp (ι y s : Mat n)) y := by
  let c : (Fin e → ℝ) →L[ℝ] Mat n := (lieAlg G).subtypeL.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Gen g => lieAlg G) s).comp ι)
  exact (analyticAt_expMat _).comp (c.analyticAt y)

theorem analyticAt_sliceMat (p : ssAlg G × (Fin e → ℝ)) : AnalyticAt ℝ (sliceMat b ι) p := by
  refine analyticAt_pi_iff.mpr fun s => ?_
  have h0 : AnalyticAt ℝ (fun p : ssAlg G × (Fin e → ℝ) => (p.1 : Mat n)) p :=
    ((ssAlg G).subtypeL.comp (ContinuousLinearMap.fst ℝ (ssAlg G) (Fin e → ℝ))).analyticAt p
  have h1 : AnalyticAt ℝ (fun p : ssAlg G × (Fin e → ℝ) => NormedSpace.exp (p.1 : Mat n)) p :=
    (analyticAt_expMat _).comp h0
  have h2 : AnalyticAt ℝ (fun p : ssAlg G × (Fin e → ℝ) => NormedSpace.exp (ι p.2 s : Mat n)) p :=
    (analyticAt_coord ι s p.2).comp
      ((ContinuousLinearMap.snd ℝ (ssAlg G) (Fin e → ℝ)).analyticAt p)
  exact (h1.mul (h2.mul analyticAt_const)).mul (((starL n).analyticAt _).comp h1)

/-- The derivative of the slice map in logarithmic coordinates. -/
def sliceD (hL : LieFacts G) : ssAlg G × (Fin e → ℝ) →L[ℝ] (Gen g → lieAlg G) :=
  ι.comp (ContinuousLinearMap.snd ℝ (ssAlg G) (Fin e → ℝ)) -
    (LinearMap.toContinuousLinearMap (cobD hL b)).comp
      (ContinuousLinearMap.fst ℝ (ssAlg G) (Fin e → ℝ))

theorem sliceD_apply (hL : LieFacts G) (p : ssAlg G × (Fin e → ℝ)) :
    sliceD b ι hL p = ι p.2 - cobD hL b p.1 := rfl

theorem sliceMat_zero : sliceMat b ι 0 = matTup b := by
  funext s
  simp [sliceMat, matTup]

theorem analyticAt_slice {L : Mat n → Mat n} (hLa : AnalyticAt ℝ L 1) :
    AnalyticAt ℝ (fun p => logTup L b (sliceMat b ι p)) 0 := by
  have h1 : AnalyticAt ℝ (logTup L b) (sliceMat b ι 0) := by
    rw [sliceMat_zero]; exact analyticAt_logTup b hLa
  exact h1.comp (analyticAt_sliceMat b ι 0)

theorem hasFDerivAt_slice (hL : LieFacts G) {L : Mat n → Mat n} (hLa : AnalyticAt ℝ L 1)
    (hLd : HasFDerivAt L (ContinuousLinearMap.id ℝ (Mat n)) 1) :
    HasFDerivAt (fun p => logTup L b (sliceMat b ι p)) (sliceD b ι hL) 0 := by
  have h1 := (analyticAt_slice b ι hLa).differentiableAt.hasFDerivAt
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  have h2 : HasDerivAt (fun t : ℝ => t • p) p 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const p
    rw [one_smul] at h
    exact h
  rw [← zero_smul ℝ p] at h1
  have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
  rw [zero_smul] at h3
  refine h3.unique (hasDerivAt_pi.mpr fun s => ?_)
  have h4 := hasDerivAt_conj_curve (ι p.2 s : Mat n) (p.1 : Mat n) (b s)
  have h5 : HasFDerivAt L (ContinuousLinearMap.id ℝ (Mat n))
      (NormedSpace.exp ((0 : ℝ) • (p.1 : Mat n)) * (NormedSpace.exp ((0 : ℝ) • (ι p.2 s : Mat n)) *
        toMat (b s)) * star (NormedSpace.exp ((0 : ℝ) • (p.1 : Mat n))) * star (toMat (b s))) := by
    simp only [zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul, toMat_mul_star]
    exact hLd
  have h6 := (projL (lieAlg G)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h5.comp_hasDerivAt (0 : ℝ) h4)
  have h7 : ((p.1 : Mat n) + (ι p.2 s : Mat n) + toMat (b s) * star (p.1 : Mat n) * star (toMat (b s))) =
      ((ι p.2 - cobD hL b p.1) s : lieAlg G) := by
    rw [star_eq_neg hL (ssAlg_le p.1.2), Pi.sub_apply, Submodule.coe_sub, cobD_apply, Ad_apply,
      mul_neg, neg_mul]
    abel
  have h8 : HasDerivAt (fun t : ℝ => logTup L b (sliceMat b ι (t • p)) s)
      (projL (lieAlg G) ((p.1 : Mat n) + (ι p.2 s : Mat n) +
        toMat (b s) * star (p.1 : Mat n) * star (toMat (b s)))) 0 := by
    refine h6.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [logTup, sliceMat, Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply,
      Submodule.coe_smul, Function.comp_apply]
  refine h8.congr_deriv (Subtype.ext ?_)
  exact (orthProj_of_mem (by rw [h7]; exact Submodule.coe_mem _)).trans h7

end SliceMap

/-- Linear coordinates on the kernel of a projection to the complement of the centre. -/
theorem exists_coords (S : (Gen g → lieAlg G) →ₗ[ℝ] ssAlg G) (hS : Function.Surjective S) :
    ∃ (e : ℕ) (ι : (Fin e → ℝ) →L[ℝ] (Gen g → lieAlg G)),
      Module.finrank ℝ (Gen g → lieAlg G) = Module.finrank ℝ (ssAlg G) + e ∧
      (∀ y, ι y = 0 → y = 0) ∧ (∀ y, S (ι y) = 0) ∧ ∀ Z, S Z = 0 → ∃ y, ι y = Z := by
  obtain ⟨e, ι, h1, h2, h3, h4⟩ := exists_ker_param S hS
  exact ⟨e, ι, h1, h2, h3, h4⟩

/-- **Slices.** Tuples near `b` are conjugate to tuples with coordinates in a linear complement of the
coboundaries, and those are conjugate only when they are equal. -/
theorem exists_slice (hL : LieFacts G) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    {b : Gen g → G} (hb : IsTop b) :
    ∃ (e : ℕ) (ι : (Fin e → ℝ) →L[ℝ] (Gen g → lieAlg G)) (x : (Gen g → Mat n) → (Fin e → ℝ)),
      Module.finrank ℝ (Gen g → lieAlg G) = Module.finrank ℝ (ssAlg G) + e ∧
      (∀ Z, ∃ y, ∃ Y, Z = ι y - cobD hL b Y) ∧
      AnalyticAt ℝ x (matTup b) ∧ x (matTup b) = 0 ∧
      (∀ᶠ y in 𝓝 0, x (matTup (tup b (ι y))) = y) ∧
      (∀ᶠ c in 𝓝 b, ∃ h : G, c = conjT h (tup b (ι (x (matTup c))))) ∧
      ∀ᶠ p : (Fin e → ℝ) × (Fin e → ℝ) in 𝓝 0, ∀ h : G, conjT h (tup b (ι p.1)) = tup b (ι p.2) →
        h ∈ Subgroup.center G ∧ p.1 = p.2 := by
  have : CompactSpace G := compactSpace_of_isClosed hG
  obtain ⟨L, hLa, hL1, hLd, hl, -⟩ := exists_log n
  have hinf := hb.isInfTop hL
  -- the complement of the coboundaries
  obtain ⟨S, hS⟩ := (cobD hL b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (cobD_injective hL hinf))
  have hS' : ∀ Y, S (cobD hL b Y) = Y := fun Y => LinearMap.congr_fun hS Y
  obtain ⟨e, ι, hdim, hι0, hSι, hιS⟩ := exists_coords S fun Y => ⟨_, hS' Y⟩
  have hdec : ∀ Z, ∃ y, ∃ Y, Z = ι y - cobD hL b Y := by
    intro Z
    obtain ⟨y, hy⟩ := hιS (Z - cobD hL b (S Z)) (by rw [map_sub, hS', sub_self])
    refine ⟨y, -S Z, ?_⟩
    rw [hy, map_neg]; abel
  have hbij : Function.Bijective (sliceD b ι hL) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro p hp
      rw [sliceD_apply, sub_eq_zero] at hp
      have h1 : p.1 = 0 := by
        rw [← hS' p.1, ← hp]; exact hSι p.2
      have h2 : p.2 = 0 := hι0 _ (by rw [hp, h1, map_zero])
      exact Prod.ext h1 h2
    · intro Z
      obtain ⟨y, Y, rfl⟩ := hdec Z
      exact ⟨(Y, y), rfl⟩
  -- the local inverse
  obtain ⟨k, hk, hk0, hkl, hkr⟩ := exists_local_inverse (analyticAt_slice b ι hLa)
    (hasFDerivAt_slice b ι hL hLa hLd) hbij
  rw [sliceMat_zero, logTup_self b hL1] at hk hk0 hkr
  have hlog0 : Tendsto (fun c => logTup L b (matTup c)) (𝓝 b) (𝓝 0) := by
    have h1 := (analyticAt_logTup b hLa).continuousAt.tendsto.comp (continuous_matTup.tendsto b)
    rwa [logTup_self b hL1] at h1
  have hslice : ∀ y, logTup L b (sliceMat b ι (0, y)) = logTup L b (matTup (tup b (ι y))) := by
    intro y
    rw [sliceMat_eq b ι hL]
    change logTup L b (matTup (conjT (expG (0 : Mat n)) _)) = _
    rw [expG_zero hL, conjT_one]
  have hin : Tendsto (fun y : Fin e → ℝ => ((0 : ssAlg G), y)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk continuous_const continuous_id).tendsto' 0 0 rfl
  have hct : Continuous fun y : Fin e → ℝ => tup b (ι y) := (continuous_tup hL b).comp ι.continuous
  have hct0 : tup b (ι 0) = b := by rw [map_zero, tup_zero hL]
  refine ⟨e, ι, fun m => (k (logTup L b m)).2, hdim, hdec, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℝ k (logTup L b (matTup b)) := by rw [logTup_self b hL1]; exact hk
    exact ((ContinuousLinearMap.snd ℝ (ssAlg G) (Fin e → ℝ)).analyticAt _).comp
      (AnalyticAt.comp (g := k) (f := logTup L b) h1 (analyticAt_logTup b hLa))
  · change (k (logTup L b (matTup b))).2 = 0
    rw [logTup_self b hL1, hk0]; rfl
  · filter_upwards [hin.eventually hkl] with y hy
    rw [hslice] at hy
    rw [hy]
  · -- nearby tuples are conjugate into the slice
    let q : (Gen g → G) → ssAlg G × (Fin e → ℝ) := fun c => k (logTup L b (matTup c))
    have hq : Tendsto q (𝓝 b) (𝓝 0) := by
      have h1 := hk.continuousAt.tendsto
      rw [hk0] at h1
      exact h1.comp hlog0
    let r : ssAlg G × (Fin e → ℝ) → Gen g → G := fun p => conjT (expG (p.1 : Mat n)) (tup b (ι p.2))
    have hr : Tendsto r (𝓝 0) (𝓝 b) := by
      have h1 : Continuous fun p : ssAlg G × (Fin e → ℝ) => (expG (p.1 : Mat n) : G) :=
        (continuous_expG hL).comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
            fun p : ssAlg G × (Fin e → ℝ) => ssAlg_le p.1.2)
      have h2 : Continuous r := continuous_pi fun s =>
        (h1.mul ((continuous_apply s).comp (hct.comp continuous_snd))).mul h1.inv
      refine h2.tendsto' 0 b ?_
      change conjT (expG (0 : Mat n)) (tup b (ι 0)) = b
      rw [expG_zero hL, conjT_one, hct0]
    filter_upwards [hlog0.eventually hkr, eventually_tup_logTup b hL hl,
      (hr.comp hq).eventually (eventually_tup_logTup b hL hl)] with c h1 h2 h3
    refine ⟨expG ((q c).1 : Mat n), ?_⟩
    rw [sliceMat_eq b ι hL] at h1
    change c = r (q c)
    change logTup L b (matTup (r (q c))) = _ at h1
    change tup b (logTup L b (matTup (r (q c)))) = r (q c) at h3
    rw [← h3, h1, h2]
  · -- conjugate points of the slice are equal
    obtain ⟨O, hO, O₂, hO₂, hOO⟩ := mem_nhds_prod_iff.mp
      (show _ ∈ 𝓝 ((0 : ssAlg G), (0 : Fin e → ℝ)) from hkl)
    have hsmall : ∀ᶠ p : (Fin e → ℝ) × (Fin e → ℝ) in 𝓝 0, ∀ h ∈ (univ : Set G),
        conjT h (tup b (ι p.1)) = tup b (ι p.2) →
          ∃ Y ∈ O, ∃ w ∈ Subgroup.center G, h = expG (Y : Mat n) * w := by
      refine isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun (p : (Fin e → ℝ) × (Fin e → ℝ)) (h : G) =>
          conjT h (tup b (ι p.1)) = tup b (ι p.2) →
            ∃ Y ∈ O, ∃ w ∈ Subgroup.center G, h = expG (Y : Mat n) * w) fun h₀ _ => ?_
      by_cases hh : h₀ ∈ Subgroup.center G
      · exact ((continuous_snd.tendsto ((0 : (Fin e → ℝ) × (Fin e → ℝ)), h₀)).eventually
          (eventually_exp_mul_center hL hO hh)).mono fun z hz _ => hz
      · have h1 : conjT h₀ b ≠ b := fun h2 => hh (hb h₀ fun s => by
          have h3 := congrFun h2 s
          change h₀ * b s * h₀⁻¹ = b s at h3
          conv_rhs => rw [← h3]
          group)
        have h2 : Continuous fun z : ((Fin e → ℝ) × (Fin e → ℝ)) × G => conjT z.2 (tup b (ι z.1.1)) :=
          continuous_pi fun s => (continuous_snd.mul ((continuous_apply s).comp
            (hct.comp (continuous_fst.comp continuous_fst)))).mul continuous_snd.inv
        have h3 : Continuous fun z : ((Fin e → ℝ) × (Fin e → ℝ)) × G => tup b (ι z.1.2) :=
          hct.comp (continuous_snd.comp continuous_fst)
        have h4 : IsOpen {z : ((Fin e → ℝ) × (Fin e → ℝ)) × G |
            conjT z.2 (tup b (ι z.1.1)) ≠ tup b (ι z.1.2)} := isOpen_ne_fun h2 h3
        have h5 : ((0 : (Fin e → ℝ) × (Fin e → ℝ)), h₀) ∈ {z : ((Fin e → ℝ) × (Fin e → ℝ)) × G |
            conjT z.2 (tup b (ι z.1.1)) ≠ tup b (ι z.1.2)} := by
          change conjT h₀ (tup b (ι 0)) ≠ tup b (ι 0)
          rw [hct0]; exact h1
        filter_upwards [h4.mem_nhds h5] with z hz h6 using absurd h6 hz
    have h1 : ∀ᶠ p : (Fin e → ℝ) × (Fin e → ℝ) in 𝓝 0, p.1 ∈ O₂ :=
      (continuous_fst.tendsto' _ _ rfl).eventually hO₂
    have h2 : ∀ᶠ p : (Fin e → ℝ) × (Fin e → ℝ) in 𝓝 0, p.2 ∈ O₂ :=
      (continuous_snd.tendsto' _ _ rfl).eventually hO₂
    filter_upwards [hsmall, h1, h2] with p h3 h4 h5 h h6
    obtain ⟨Y, hY, w, hw, rfl⟩ := h3 h (mem_univ _) h6
    rw [conjT_mul_center _ hw] at h6
    have h7 : k (logTup L b (sliceMat b ι (Y, p.1))) = (Y, p.1) := hOO (mk_mem_prod hY h4)
    have h8 : k (logTup L b (sliceMat b ι (0, p.2))) = (0, p.2) :=
      hOO (mk_mem_prod (mem_of_mem_nhds hO) h5)
    rw [hslice, ← h6, ← sliceMat_eq b ι hL (Y, p.1), h7] at h8
    obtain ⟨h9, h10⟩ := Prod.ext_iff.mp h8
    change Y = 0 at h9
    refine ⟨?_, h10⟩
    rw [h9]
    change expG (0 : Mat n) * w ∈ _
    rw [expG_zero hL, one_mul]
    exact hw

end GoldmanDenseOrbits.Chart
