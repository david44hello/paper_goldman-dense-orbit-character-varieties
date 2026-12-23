-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Fixed vectors of commuting unitary matrices

For a unitary matrix `A` there is a neighbourhood in which every matrix that commutes with `A` has only
fixed vectors that `A` fixes too. A comparison of ranks turns the inclusion into an equality.
-/

@[expose] public noncomputable section

open Matrix Filter
open scoped Topology ComplexOrder

namespace GoldmanDenseOrbits.GeneralPosition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For unitary `A`, the root zero of `A - 1` is semisimple. -/
theorem sub_one_mulVec_eq_zero {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) {v : ι → ℂ}
    (h : (A - 1) *ᵥ ((A - 1) *ᵥ v) = 0) : (A - 1) *ᵥ v = 0 := by
  set w := (A - 1) *ᵥ v with hw
  have h1 : A *ᵥ w = w := by
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h
  have h2 : Aᴴ *ᵥ w = w := by
    conv_lhs => rw [← h1]
    rw [mulVec_mulVec, hA, one_mulVec]
  have h3 : star w ᵥ* (A - 1) = 0 := by
    have h4 : (A - 1)ᴴ *ᵥ w = 0 := by
      rw [conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec, h2, sub_self]
    have h5 := star_mulVec (A - 1)ᴴ w
    rw [h4, conjTranspose_conjTranspose, star_zero] at h5
    exact h5.symm
  have h6 : star w ⬝ᵥ (A - 1) *ᵥ v = 0 := by rw [dotProduct_mulVec, h3, zero_dotProduct]
  exact dotProduct_star_self_eq_zero.mp h6

/-- Near a unitary matrix `A`, the matrices commuting with `A` have no other fixed vectors. -/
theorem eventually_fixed {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) :
    ∀ᶠ B in 𝓝 A, A * B = B * A → ∀ v, B *ᵥ v = v → A *ᵥ v = v := by
  let f := (A - 1).mulVecLin
  have hinj : LinearMap.ker (f.domRestrict (LinearMap.range f)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, v, rfl⟩ hv
    exact Subtype.ext (sub_one_mulVec_eq_zero hA hv)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let R := LinearMap.toMatrix' ((LinearMap.range f).subtype ∘ₗ r)
  have hR (v : ι → ℂ) : R *ᵥ ((A - 1) *ᵥ ((A - 1) *ᵥ v)) = (A - 1) *ᵥ v := by
    have h1 := LinearMap.congr_fun hr ⟨f v, v, rfl⟩
    have h2 := congrArg Subtype.val h1
    rw [LinearMap.toMatrix'_mulVec]
    exact h2
  have hcont : Continuous fun B : Matrix ι ι ℂ => (1 - R * (A - B)).det :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).matrix_det
  have hne : (fun B : Matrix ι ι ℂ => (1 - R * (A - B)).det) A ≠ 0 := by simp
  filter_upwards [hcont.continuousAt.eventually_ne hne] with B hB hcomm v hv
  have h1 : B *ᵥ ((A - 1) *ᵥ v) = (A - 1) *ᵥ v := by
    rw [mulVec_mulVec, mul_sub, mul_one, ← hcomm, sub_mulVec, ← mulVec_mulVec, hv, sub_mulVec,
      one_mulVec]
  have h2 : (1 - R * (A - B)) *ᵥ ((A - 1) *ᵥ v) = 0 := by
    have h3 : (A - B) *ᵥ ((A - 1) *ᵥ v) = (A - 1) *ᵥ ((A - 1) *ᵥ v) := by
      rw [sub_mulVec, h1, sub_mulVec A 1 ((A - 1) *ᵥ v), one_mulVec]
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, h3, hR, sub_self]
  have h4 := eq_zero_of_mulVec_eq_zero hB h2
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h4

/-- An inclusion of fixed spaces is an equality if the ranks allow it. -/
theorem fixed_of_rank_le {A B : Matrix ι ι ℂ} (h : ∀ v, B *ᵥ v = v → A *ᵥ v = v)
    (hr : (B - 1).rank ≤ (A - 1).rank) {v : ι → ℂ} (hv : A *ᵥ v = v) : B *ᵥ v = v := by
  have hmem (C : Matrix ι ι ℂ) (v : ι → ℂ) : v ∈ LinearMap.ker (C - 1).mulVecLin ↔ C *ᵥ v = v := by
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
  have hle : LinearMap.ker (B - 1).mulVecLin ≤ LinearMap.ker (A - 1).mulVecLin := fun v hv =>
    (hmem A v).mpr (h v ((hmem B v).mp hv))
  have h1 := (A - 1).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (B - 1).mulVecLin.finrank_range_add_finrank_ker
  have h3 : LinearMap.ker (B - 1).mulVecLin = LinearMap.ker (A - 1).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    unfold Matrix.rank at hr
    omega
  exact (hmem B v).mp (h3 ▸ (hmem A v).mpr hv)

end GoldmanDenseOrbits.GeneralPosition
