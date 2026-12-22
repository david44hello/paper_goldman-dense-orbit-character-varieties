-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.LieProj
public import GoldmanDenseOrbits.Average.Positive.Torus
public import GoldmanDenseOrbits.Proofs.ClosedLines

/-!
# The central directions of the holonomies

If the image of a representation in the abelian quotient is dense, then the projections to the centre of
the Lie algebras of the closures of the holonomy groups along nonseparating curves span the centre.
-/

@[expose] public noncomputable section

open Set hiding diagonal
open Filter Topology Matrix
open scoped commutatorElement

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### One-parameter subgroups of the closed commutator subgroup -/

section Velocity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- A differentiable curve through the identity in a closed monoid yields the exponential of its initial
velocity. -/
theorem exp_velocity_mem (S : Submonoid R) (hs : IsClosed (S : Set R)) {f : ℝ → R} {v : R}
    (hf : HasDerivAt f v 0) (hf0 : f 0 = 1) (hmem : ∀ t, f t ∈ S) : NormedSpace.exp v ∈ S := by
  have he : HasStrictFDerivAt NormedSpace.exp (ContinuousLinearEquiv.refl ℝ R : R →L[ℝ] R) 0 :=
    hasStrictFDerivAt_exp_zero
  let L := he.localInverse NormedSpace.exp _ _
  have h0 : L (f 0) = 0 := by
    rw [hf0, ← NormedSpace.exp_zero (𝔸 := R)]
    exact he.localInverse_apply_image
  have hL : HasFDerivAt L (1 : R →L[ℝ] R) (f 0) := by
    rw [hf0, ← NormedSpace.exp_zero (𝔸 := R)]
    exact he.to_localInverse.hasFDerivAt
  have hinv : ∀ᶠ z in 𝓝 (f 0), NormedSpace.exp (L z) = z := by
    rw [hf0, ← NormedSpace.exp_zero (𝔸 := R)]
    exact he.eventually_right_inverse
  have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have hd : HasDerivAt (fun t ↦ L (f t)) v 0 := hL.comp_hasDerivAt 0 hf
  have hlim := hd.tendsto_slope_zero.comp hseq
  simp only [Function.comp_def, inv_inv, zero_add, h0, sub_zero, Nat.cast_smul_eq_nsmul] at hlim
  apply hs.mem_of_tendsto hlim.exp
  filter_upwards [((hf.continuousAt.tendsto).comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually hinv] with n hn
  rw [NormedSpace.exp_nsmul, show NormedSpace.exp (L (f (n : ℝ)⁻¹)) = f (n : ℝ)⁻¹ from hn]
  exact S.pow_mem (hmem _) n

end Velocity

/-- The matrices of the elements of a subgroup. -/
def matMonoid (H : Subgroup G) : Submonoid (Mat n) where
  carrier := {A | ∃ k ∈ H, toMat k = A}
  one_mem' := ⟨1, H.one_mem, toMat_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, toMat_mul a b⟩

theorem isClosed_matMonoid [CompactSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed (matMonoid H : Set (Mat n)) := by
  have h1 : (matMonoid H : Set (Mat n)) = toMat '' (H : Set G) := rfl
  rw [h1]
  exact (hH.isCompact.image continuous_toMat).isClosed

section MatrixNorm

open scoped Matrix.Norms.Operator

/-- The same for matrices, with entrywise derivatives. -/
theorem exp_mem_of_HD {S : Submonoid (Mat n)} (hS : IsClosed (S : Set (Mat n))) {f : ℝ → Mat n}
    {v : Mat n} (hf : HD f v 0) (hf0 : f 0 = 1) (hmem : ∀ t, f t ∈ S) : NormedSpace.exp v ∈ S := by
  have h1 : HasDerivAt f v 0 := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hf i j
  have h2 : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  exact exp_velocity_mem S hS h1 hf0 hmem

/-- The exponential directions of a closed monoid form a subspace. -/
theorem exists_directions {S : Submonoid (Mat n)} (hS : IsClosed (S : Set (Mat n))) :
    ∃ V : Submodule ℝ (Mat n), ∀ X, X ∈ V ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ S := by
  have h2 : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℝ (Mat n)
  obtain ⟨V, hV, -⟩ := exponential_lines S hS
  exact ⟨V, hV⟩

/-- A closed additive group of matrices without lines is countable. -/
theorem countable_of_no_line {P : AddSubgroup (Mat n)} (hP : IsClosed (P : Set (Mat n)))
    (hline : ∀ v : Mat n, (∀ s : ℝ, s • v ∈ P) → v = 0) : (P : Set (Mat n)).Countable := by
  obtain ⟨ε, hε, h⟩ := isolated_zero hP hline
  have h1 : DiscreteTopology P := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have h2 : ({0} : Set P) = Subtype.val ⁻¹' Metric.ball (0 : Mat n) ε := by
      ext p
      simp only [mem_singleton_iff, mem_preimage, mem_ball_zero_iff]
      exact ⟨fun hp => by simp [hp, hε], fun hp => Subtype.ext (h p p.2 hp)⟩
    rw [h2]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  have h3 : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have h4 : Countable P := countable_of_Lindelof_of_discrete
  exact h4

end MatrixNorm

theorem exp_Ad (h : G) (X : Mat n) (s : ℝ) :
    NormedSpace.exp (s • Ad h X) = toMat h * NormedSpace.exp (s • X) * star (toMat h) := by
  let u : (Mat n)ˣ := ⟨toMat h, star (toMat h), toMat_mul_star h, star_mul_toMat h⟩
  have h1 := Matrix.exp_units_conj u (s • X)
  rw [← map_smul]
  exact h1

/-- The closed commutator subgroup. -/
abbrev derGroup (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Subgroup G :=
  (commutator G).topologicalClosure

theorem commutator_mem_derGroup (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ derGroup G :=
  Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

theorem exp_neg_eq {k : G} {X : Mat n} (hk : toMat k = NormedSpace.exp X) :
    toMat k⁻¹ = NormedSpace.exp (-X) := by
  have h1 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
    have h2 := exp_smul_add X (-1) 1
    simpa using h2.symm
  calc toMat k⁻¹ = NormedSpace.exp (-X) * toMat k * toMat k⁻¹ := by rw [hk, h1, one_mul]
    _ = _ := by rw [mul_assoc, ← toMat_mul, mul_inv_cancel, toMat_one, mul_one]

/-- The part of the Lie algebra orthogonal to the centre exponentiates to the closed commutator
subgroup. -/
theorem exp_mem_derGroup [CompactSpace G] (hL : LieFacts G) {X : Mat n}
    (hX : X ∈ sSup {W | IsSimpleIdeal G W}) :
    ∃ k ∈ derGroup G, toMat k = NormedSpace.exp X := by
  have hcl : IsClosed (matMonoid (derGroup G) : Set (Mat n)) :=
    isClosed_matMonoid (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨V, hV⟩ := exists_directions hcl
  suffices h : sSup {W | IsSimpleIdeal G W} ≤ V by
    have h1 := (hV X).mp (h hX) 1
    rwa [one_smul] at h1
  refine sSup_le fun W hW => ?_
  have hW' : IsSimpleIdeal G W := hW
  have hstab : IsAdStable G (W ⊓ V) := by
    refine ⟨inf_le_left.trans hW'.1.1, fun h X hX => ⟨hW'.1.2 h X hX.1, (hV _).mpr fun s => ?_⟩⟩
    obtain ⟨k, hk, hk'⟩ := (hV X).mp hX.2 s
    refine ⟨h * k * h⁻¹, (inferInstance : (derGroup G).Normal).conj_mem k hk h, ?_⟩
    rw [toMat_mul, toMat_mul, hk', exp_Ad]
    rfl
  rcases hW'.2.2 _ inf_le_left hstab with h0 | h1
  · exfalso
    apply hW'.2.1
    intro X hX
    refine mem_centreAlg.mpr ⟨hW'.1.1 hX, fun h => ?_⟩
    have h2 : Ad h X - X ∈ W ⊓ V := by
      refine ⟨W.sub_mem (hW'.1.2 h X hX) hX, (hV _).mpr fun s => ?_⟩
      have h3 := (HD.exp (s • Ad h X)).mul (HD.exp (-(s • X)))
      simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at h3
      have h4 : s • (Ad h X - X) = s • Ad h X + -(s • X) := by rw [smul_sub, sub_eq_add_neg]
      rw [h4]
      refine exp_mem_of_HD hcl h3 (by simp) fun t => ?_
      obtain ⟨k, hk⟩ := (hL.mem_iff X).mp (hW'.1.1 hX) (t * s)
      refine ⟨h * k * h⁻¹ * k⁻¹, commutator_mem_derGroup h k, ?_⟩
      rw [toMat_mul, exp_neg_eq hk, toMat_mul, toMat_mul, hk, smul_smul, exp_Ad, smul_neg, smul_smul]
      rfl
    rw [h0] at h2
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h2)
  · rw [← h1]; exact inf_le_right

theorem skew_of_mem_lieAlg (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) : Xᴴ = -X := by
  have h1 := (HD.exp X).mul (HD.exp X).star
  have h2 : HD (fun t : ℝ => NormedSpace.exp (t • X) * (NormedSpace.exp (t • X))ᴴ) 0 0 := by
    refine (HD.const 1).congr (Eventually.of_forall fun t => ?_)
    obtain ⟨k, hk⟩ := (hL.mem_iff X).mp hX t
    rw [← hk]
    exact (toMat_mul_star k).symm
  have h3 := h1.unique h2
  simp only [zero_smul, NormedSpace.exp_zero, conjTranspose_one, mul_one, one_mul] at h3
  exact eq_neg_of_add_eq_zero_right h3

/-- No central direction exponentiates into the closed commutator subgroup: the determinant on an
eigenspace is a character of `G`. -/
theorem no_central_line (hL : LieFacts G) {V : Mat n} (hV : V ∈ centreAlg G)
    (h : ∀ s : ℝ, ∃ k ∈ derGroup G, toMat k = NormedSpace.exp (s • V)) : V = 0 := by
  classical
  have hskew := skew_of_mem_lieAlg hL hV.1
  have hherm : (Complex.I • V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, hskew]
    simp
  let U : Mat n := (hherm.eigenvectorUnitary : Mat n)
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hherm.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hherm.eigenvectorUnitary.2
  let ξ : Fin n → ℝ := hherm.eigenvalues
  have hspec : Complex.I • V = U * diagonal (fun j => (ξ j : ℂ)) * Uᴴ := by
    have h1 := hherm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  have hVd : V = U * diagonal (fun j => -Complex.I * (ξ j : ℂ)) * Uᴴ := by
    have h1 : V = (-Complex.I) • (Complex.I • V) := by
      rw [smul_smul]; simp
    rw [h1, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  by_contra hne
  obtain ⟨j₀, hj₀⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra! hcon
    apply hne
    rw [hVd]
    simp [hcon]
  let e : Fin n → ℂ := fun j => if ξ j = ξ j₀ then 1 else 0
  let E : Mat n := U * diagonal e * Uᴴ
  have hEE : E * E = E := by
    calc E * E = U * diagonal e * (Uᴴ * U) * diagonal e * Uᴴ := by simp only [E, Matrix.mul_assoc]
      _ = U * (diagonal e * diagonal e) * Uᴴ := by rw [hU']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = E := by
        rw [diagonal_mul_diagonal]
        congr 3
        ext j; simp only [e]; split_ifs <;> simp
  have hEcomm : ∀ k : G, E * toMat k = toMat k * E := by
    intro k
    have h1 : V * toMat k = toMat k * V := (Ad_eq_self_iff.mp ((mem_centreAlg.mp hV).2 k)).symm
    let B := Uᴴ * toMat k * U
    have hB : toMat k = U * B * Uᴴ := by
      calc toMat k = (U * Uᴴ) * toMat k * (U * Uᴴ) := by rw [hU]; simp
        _ = _ := by simp only [B, Matrix.mul_assoc]
    have h2 : diagonal (fun j => -Complex.I * (ξ j : ℂ)) * B =
        B * diagonal (fun j => -Complex.I * (ξ j : ℂ)) := by
      have h3 := congrArg (fun A => Uᴴ * A * U) h1
      simp only [hVd] at h3
      calc _ = Uᴴ * U * diagonal (fun j => -Complex.I * (ξ j : ℂ)) * Uᴴ * toMat k * U := by
            rw [hU']; simp only [B, Matrix.mul_assoc, Matrix.one_mul]
        _ = Uᴴ * (U * diagonal (fun j => -Complex.I * (ξ j : ℂ)) * Uᴴ * toMat k) * U := by
            simp only [Matrix.mul_assoc]
        _ = Uᴴ * (toMat k * (U * diagonal (fun j => -Complex.I * (ξ j : ℂ)) * Uᴴ)) * U := h3
        _ = B * diagonal (fun j => -Complex.I * (ξ j : ℂ)) * (Uᴴ * U) := by
            simp only [B, Matrix.mul_assoc]
        _ = _ := by rw [hU', Matrix.mul_one]
    have h4 : diagonal e * B = B * diagonal e := by
      ext i j
      have h5 := congrFun (congrFun h2 i) j
      rw [diagonal_mul, mul_diagonal] at h5 ⊢
      by_cases hb : B i j = 0
      · simp [hb]
      · have h6 : (ξ i : ℂ) = ξ j := by
          have h7 : (-Complex.I * (ξ i : ℂ)) = (-Complex.I * (ξ j : ℂ)) := by
            apply mul_right_cancel₀ hb
            rw [h5, mul_comm]
          exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h7
        have h8 : ξ i = ξ j := by exact_mod_cast h6
        simp only [e, h8, mul_comm]
    calc E * toMat k = U * diagonal e * (Uᴴ * U) * B * Uᴴ := by rw [hB]; simp only [E, Matrix.mul_assoc]
      _ = U * (diagonal e * B) * Uᴴ := by rw [hU']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = U * (B * diagonal e) * Uᴴ := by rw [h4]
      _ = U * B * (Uᴴ * U) * diagonal e * Uᴴ := by rw [hU']; simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = _ := by rw [hB]; simp only [E, Matrix.mul_assoc]
  let χ : G → ℂ := fun k => (toMat k * E + (1 - E)).det
  have hχmul : ∀ a b : G, χ (a * b) = χ a * χ b := by
    intro a b
    simp only [χ]
    rw [← Matrix.det_mul]
    congr 1
    have h1 : toMat a * E * (toMat b * E) = toMat (a * b) * E := by
      calc _ = toMat a * (E * toMat b) * E := by simp only [mul_assoc]
        _ = toMat a * toMat b * (E * E) := by rw [hEcomm]; simp only [mul_assoc]
        _ = _ := by rw [hEE, toMat_mul]
    have h2 : toMat a * E * (1 - E) = 0 := by rw [mul_assoc, mul_sub, mul_one, hEE, sub_self, mul_zero]
    have h3 : (1 - E) * (toMat b * E) = 0 := by
      rw [← hEcomm, ← mul_assoc, sub_mul, one_mul, hEE, sub_self, zero_mul]
    have h4 : (1 - E) * (1 - E) = 1 - E := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hEE, sub_self, sub_zero]
    rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
  have hχ1 : χ 1 = 1 := by simp [χ]
  let K : Subgroup G :=
    { carrier := {k | χ k = 1}
      one_mem' := hχ1
      mul_mem' := by
        intro a b ha hb
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [hχmul, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        simp only [mem_ofPred_eq] at ha ⊢
        have h1 := hχmul a⁻¹ a
        rwa [inv_mul_cancel, hχ1, ha, mul_one, eq_comm] at h1 }
  have hK : IsClosed (K : Set G) := by
    refine isClosed_eq ?_ continuous_const
    exact ((continuous_toMat.matrix_mul continuous_const).add continuous_const).matrix_det
  have hle : derGroup G ≤ K := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hK
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    change χ ⁅a, b⁆ = 1
    rw [commutatorElement_def, hχmul, hχmul, hχmul]
    have h1 := hχmul a a⁻¹
    have h2 := hχmul b b⁻¹
    rw [mul_inv_cancel, hχ1] at h1 h2
    calc _ = (χ a * χ a⁻¹) * (χ b * χ b⁻¹) := by ring
      _ = 1 := by rw [← h1, ← h2, one_mul]
  have hval : ∀ s : ℝ, ∀ k : G, toMat k = NormedSpace.exp (s • V) →
      χ k = ∏ j, (Complex.exp (s * (-Complex.I * ξ j)) * e j + (1 - e j)) := by
    intro s k hk
    let u : (Mat n)ˣ := ⟨U, Uᴴ, hU, hU'⟩
    have h1 : NormedSpace.exp (s • V) =
        U * diagonal (fun j => Complex.exp (s * (-Complex.I * ξ j))) * Uᴴ := by
      have h2 := Matrix.exp_units_conj u (s • diagonal fun j => -Complex.I * (ξ j : ℂ))
      have h3 : (u : Mat n) * (s • diagonal fun j => -Complex.I * (ξ j : ℂ)) * (↑u⁻¹ : Mat n) =
          s • V := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        conv_rhs => rw [hVd]
        rfl
      rw [h3] at h2
      rw [h2, ← diagonal_smul, Matrix.exp_diagonal]
      change U * _ * Uᴴ = _
      congr 3
      ext j
      rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
      congr 1
    have h4 : toMat k * E + (1 - E) =
        U * diagonal (fun j => Complex.exp (s * (-Complex.I * ξ j)) * e j + (1 - e j)) * Uᴴ := by
      have h5 : (1 : Mat n) - E = U * diagonal (fun j => 1 - e j) * Uᴴ := by
        have h6 : diagonal (fun j => 1 - e j) = 1 - diagonal e := by
          rw [← diagonal_one, diagonal_sub]
        rw [h6, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
      have h7 : toMat k * E = U * diagonal (fun j => Complex.exp (s * (-Complex.I * ξ j)) * e j) * Uᴴ := by
        rw [hk, h1]
        calc _ = U * diagonal (fun j => Complex.exp (s * (-Complex.I * ξ j))) * (Uᴴ * U) *
              diagonal e * Uᴴ := by simp only [E, Matrix.mul_assoc]
          _ = _ := by
            rw [hU', Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
      rw [h5, h7, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    simp only [χ]
    rw [h4, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU, Matrix.det_one,
      one_mul, Matrix.det_diagonal]
  let r : ℕ := (Finset.univ.filter fun j => ξ j = ξ j₀).card
  have hr : 0 < r := Finset.card_pos.mpr ⟨j₀, by simp⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hξ' : (ξ j₀ : ℂ) ≠ 0 := by exact_mod_cast hj₀
  obtain ⟨k, hk, hk'⟩ := h (Real.pi / (ξ j₀ * r))
  have h1 : χ k = 1 := hle hk
  rw [hval _ k hk'] at h1
  have h2 : ∀ j, (Complex.exp (((Real.pi / (ξ j₀ * r) : ℝ) : ℂ) * (-Complex.I * ξ j)) * e j + (1 - e j)) =
      if ξ j = ξ j₀ then Complex.exp (-(Real.pi * Complex.I) / r) else 1 := by
    intro j
    simp only [e]
    split_ifs with hj
    · rw [hj]
      simp only [mul_one, sub_self, add_zero]
      congr 1
      push_cast
      field_simp
    · simp
  rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one] at h1
  change Complex.exp (-(Real.pi * Complex.I) / r) ^ r = 1 at h1
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hr', Complex.exp_neg, Complex.exp_pi_mul_I] at h1
  norm_num at h1

end GoldmanDenseOrbits.Positive
