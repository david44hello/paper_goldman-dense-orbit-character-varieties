-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Proofs.ClosedLines

/-!
# The closed subgroup theorem

Let `S` be a closed subgroup of the units of a finite-dimensional real Banach algebra, and `V` the space
of all `x` with `exp (t x) ∈ S` for every real `t`. Then every element of `S` near `1` is `exp x` for a
small `x ∈ V`.
-/

public section

namespace GoldmanDenseOrbits

open NormedSpace Set Filter
open scoped Topology

/-- Rounding `t` down to a multiple of `r` changes it by at most `r`. -/
theorem abs_floor_div_mul_sub_le (t : ℝ) {r : ℝ} (hr : 0 < r) : |(⌊t / r⌋ : ℝ) * r - t| ≤ r := by
  have h1 := Int.floor_le (t / r)
  have h2 := Int.lt_floor_add_one (t / r)
  rw [le_div_iff₀ hr] at h1
  rw [div_lt_iff₀ hr] at h2
  rw [abs_le]
  constructor <;> nlinarith

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] [CompleteSpace R]
  [FiniteDimensional ℝ R]

omit [NormedAlgebra ℚ R] [CompleteSpace R] [FiniteDimensional ℝ R] in
/-- Along vectors that tend to zero and whose directions converge to `y`, suitable integer multiples
converge to `t y`. -/
theorem tendsto_floor_smul {l : Filter R} (hl : l ≤ 𝓝 0) (hne : ∀ᶠ x in l, x ≠ 0) {y : R}
    (hy : Tendsto (fun x : R => ‖x‖⁻¹ • x) l (𝓝 y)) (t : ℝ) :
    Tendsto (fun x : R => ⌊t / ‖x‖⌋ • x) l (𝓝 (t • y)) := by
  have hnorm : Tendsto (fun x : R => ‖x‖) l (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : R)).mono_left hl
  have h1 : Tendsto (fun x : R => (⌊t / ‖x‖⌋ : ℝ) * ‖x‖) l (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hnorm
    filter_upwards [hne] with x hx
    exact abs_floor_div_mul_sub_le t (norm_pos_iff.mpr hx)
  refine (h1.smul hy).congr' ?_
  filter_upwards [hne] with x hx
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one, Int.cast_smul_eq_zsmul]

/-- A subspace without exponential lines in the closed set `S` has no small nonzero vector whose
exponential lies in `S`, if `S` is stable under integer multiples of logarithms. -/
theorem eventually_eq_zero_of_exp_mem {S : Set R} (hs : IsClosed S)
    (hz : ∀ x, exp x ∈ S → ∀ m : ℤ, exp (m • x) ∈ S) (C : Submodule ℝ R)
    (hC : ∀ x ∈ C, (∀ t : ℝ, exp (t • x) ∈ S) → x = 0) :
    ∀ᶠ x in 𝓝 (0 : R), x ∈ C → exp x ∈ S → x = 0 := by
  by_contra h
  have h1 : ∃ᶠ x in 𝓝 (0 : R), x ∈ {x : R | x ∈ C ∧ exp x ∈ S ∧ x ≠ 0} := by
    refine (not_eventually.mp h).mono fun x hx => ?_
    push Not at hx
    exact hx
  have := frequently_mem_iff_neBot.mp h1
  set F : Filter R := 𝓝 (0 : R) ⊓ 𝓟 {x : R | x ∈ C ∧ exp x ∈ S ∧ x ≠ 0}
  let u : Ultrafilter R := Ultrafilter.of F
  have huF : (u : Filter R) ≤ F := Ultrafilter.of_le F
  have hu0 : (u : Filter R) ≤ 𝓝 0 := huF.trans inf_le_left
  have huP : ∀ᶠ x in (u : Filter R), x ∈ C ∧ exp x ∈ S ∧ x ≠ 0 :=
    (huF.trans inf_le_right) (mem_principal_self _)
  have hsph : ∀ᶠ x in (u : Filter R), ‖x‖⁻¹ • x ∈ Metric.sphere (0 : R) 1 := by
    filter_upwards [huP] with x hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2.2)]
  have := FiniteDimensional.proper_real R
  obtain ⟨y, hy1, hy⟩ := (isCompact_sphere (0 : R) 1).ultrafilter_le_nhds'
    (u.map fun x => ‖x‖⁻¹ • x) hsph
  have hy' : Tendsto (fun x : R => ‖x‖⁻¹ • x) u (𝓝 y) := hy
  have hyC : y ∈ C := by
    refine C.closed_of_finiteDimensional.mem_of_tendsto hy' ?_
    filter_upwards [huP] with x hx
    exact C.smul_mem _ hx.1
  have hy0 : y = 0 := by
    refine hC y hyC fun t => ?_
    have h2 := (tendsto_floor_smul hu0 (huP.mono fun x hx => hx.2.2) hy' t).exp
    refine hs.mem_of_tendsto h2 ?_
    filter_upwards [huP] with x hx
    exact hz x hx.2.1 _
  rw [hy0] at hy1
  simp at hy1

omit [NormedAlgebra ℚ R] [FiniteDimensional ℝ R] in
/-- The product of the exponentials of the two components of a vector is a local homeomorphism at zero:
its derivative at zero is the identity. -/
theorem hasStrictFDerivAt_exp_mul_exp (p : R →L[ℝ] R) :
    HasStrictFDerivAt (fun x : R => exp (p x) * exp (x - p x))
      (ContinuousLinearEquiv.refl ℝ R : R →L[ℝ] R) 0 := by
  have h0 : HasStrictFDerivAt (exp : R → R) (1 : R →L[ℝ] R) 0 := hasStrictFDerivAt_exp_zero
  have h1 : HasStrictFDerivAt (fun x : R => exp (p x)) ((1 : R →L[ℝ] R).comp p) 0 :=
    HasStrictFDerivAt.comp (g := exp) (0 : R) (by rw [map_zero]; exact h0) p.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun x : R => exp (x - p x))
      ((1 : R →L[ℝ] R).comp (ContinuousLinearMap.id ℝ R - p)) 0 :=
    HasStrictFDerivAt.comp (g := exp) (f := fun x : R => x - p x) (0 : R)
      (by rw [map_zero, sub_zero]; exact h0) ((hasStrictFDerivAt_id _).sub p.hasStrictFDerivAt)
  refine (h1.mul' h2).congr_fderiv ?_
  ext x
  simp

/-- **The closed subgroup theorem.** -/
theorem eventually_exists_exp (S : Submonoid R) (hs : IsClosed (S : Set R))
    (hz : ∀ x, exp x ∈ S → ∀ m : ℤ, exp (m • x) ∈ S) (V : Submodule ℝ R)
    (hV : ∀ x, x ∈ V ↔ ∀ t : ℝ, exp (t • x) ∈ S) {U : Set R} (hU : U ∈ 𝓝 (0 : R)) :
    ∀ᶠ h in 𝓝 (1 : R), h ∈ S → ∃ X ∈ V, X ∈ U ∧ h = exp X := by
  obtain ⟨p₀, hp₀⟩ := LinearMap.exists_leftInverse_of_injective V.subtype (Submodule.ker_subtype V)
  have hp₁ : ∀ x ∈ V, ((p₀ x : V) : R) = x := fun x hx => by
    have := LinearMap.congr_fun hp₀ ⟨x, hx⟩
    exact congrArg Subtype.val this
  let p : R →L[ℝ] R := LinearMap.toContinuousLinearMap (V.subtype ∘ₗ p₀)
  have hpV : ∀ x, p x ∈ V := fun x => (p₀ x).2
  have hpp : ∀ x ∈ V, p x = x := hp₁
  let C : Submodule ℝ R := LinearMap.ker (p : R →ₗ[ℝ] R)
  have hqC : ∀ x, x - p x ∈ C := fun x => by
    change p (x - p x) = 0
    rw [map_sub, hpp _ (hpV x), sub_self]
  have hC : ∀ x ∈ C, (∀ t : ℝ, exp (t • x) ∈ (S : Set R)) → x = 0 := fun x hx h => by
    rw [← hpp x ((hV x).mpr h)]
    exact hx
  have hΦ := hasStrictFDerivAt_exp_mul_exp p
  have hΦ0 : exp (p 0) * exp ((0 : R) - p 0) = 1 := by simp
  set L := hΦ.localInverse (fun x : R => exp (p x) * exp (x - p x)) _ _ with hL
  have hL0 : L 1 = 0 := by
    have := hΦ.localInverse_apply_image
    rwa [hΦ0] at this
  have hLc : Tendsto L (𝓝 1) (𝓝 0) := by
    have := hΦ.to_localInverse.hasFDerivAt.continuousAt.tendsto
    rwa [hΦ0, ← hL, hL0] at this
  have hinv : ∀ᶠ h in 𝓝 (1 : R), exp (p (L h)) * exp (L h - p (L h)) = h := by
    have := hΦ.eventually_right_inverse
    rwa [hΦ0] at this
  have hpt : Tendsto (fun h => p (L h)) (𝓝 1) (𝓝 0) := by
    have := (p.continuous.tendsto 0).comp hLc
    rwa [map_zero] at this
  have hqt : Tendsto (fun h => L h - p (L h)) (𝓝 1) (𝓝 0) := by
    simpa using hLc.sub hpt
  filter_upwards [hinv, hpt.eventually hU,
    hqt.eventually (eventually_eq_zero_of_exp_mem hs hz C hC)] with h h1 h2 h3 hhS
  refine ⟨p (L h), hpV _, h2, ?_⟩
  have h4 : exp (-p (L h)) ∈ S := by
    simpa using (hV _).mp (hpV (L h)) (-1)
  have h5 : exp (-p (L h)) * exp (p (L h)) = 1 := by
    rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  have h6 : exp (L h - p (L h)) ∈ S := by
    have : exp (L h - p (L h)) = exp (-p (L h)) * h := by
      calc _ = exp (-p (L h)) * exp (p (L h)) * exp (L h - p (L h)) := by rw [h5, one_mul]
        _ = exp (-p (L h)) * (exp (p (L h)) * exp (L h - p (L h))) := mul_assoc _ _ _
        _ = _ := by rw [h1]
    rw [this]
    exact S.mul_mem h4 hhS
  have h7 := h3 (hqC _) h6
  rw [h7, exp_zero, mul_one] at h1
  exact h1.symm

/-! ### Derivatives along exponential lines -/

omit [NormedAlgebra ℚ R] [FiniteDimensional ℝ R] in
theorem hasDerivAt_exp_line (x : R) : HasDerivAt (fun s : ℝ => exp (s • x)) x 0 := by
  simpa using hasDerivAt_exp_smul_const x (0 : ℝ)

omit [NormedAlgebra ℚ R] [FiniteDimensional ℝ R] in
/-- The derivative of conjugation along an exponential line is the commutator. -/
theorem hasDerivAt_conj_line (x y : R) :
    HasDerivAt (fun s : ℝ => exp (s • x) * y * exp (-(s • x))) (x * y - y * x) 0 := by
  have h := ((hasDerivAt_exp_line x).mul_const y).mul (hasDerivAt_exp_line (-x))
  simp only [zero_smul, exp_zero, one_mul, mul_neg, mul_one, ← sub_eq_add_neg] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Pi.mul_apply, smul_neg]

end GoldmanDenseOrbits
