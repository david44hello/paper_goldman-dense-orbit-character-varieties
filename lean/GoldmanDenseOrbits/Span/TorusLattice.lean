-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.TorusGroup
public import GoldmanDenseOrbits.Proofs.UnitaryBasis

/-!
# Rational parameters on the torus of a generic element

The torus of a generic element `h` consists of combinations of the spectral projectors of `h`. The fixed
Lie space is spanned by vectors `X` with `exp (2 π X) = 1`, that is with integral weights. The
substitution `u ↦ (1 + i u) / (1 - i u)` in the corresponding circles gives parameters on the torus that
are rational functions.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Spectral projectors -/

/-- The spectral decomposition of a matrix with orthogonal projectors. -/
structure SpecDec (A : Mat n) (W : Type) [Fintype W] [DecidableEq W] where
  /-- The projectors. -/
  Pr : W → Mat n
  /-- The values. -/
  ev : W → ℂ
  orth : ∀ w w', Pr w * Pr w' = if w = w' then Pr w else 0
  sum_eq : ∑ w, Pr w = 1
  ne_zero : ∀ w, Pr w ≠ 0
  star_eq : ∀ w, star (Pr w) = Pr w
  ev_inj : Function.Injective ev
  dec : A = ∑ w, ev w • Pr w

theorem exists_specDec (h : G) : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W),
    Nonempty (SpecDec (toMat h) W) := by
  classical
  obtain ⟨V, hV, d, hd⟩ := diagonalize_unitary (h : Matrix.unitaryGroup (Fin n) ℂ).2
  have hV1 : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV2 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  let W : Type := ↥(Finset.univ.image d)
  let _ : Fintype W := inferInstanceAs (Fintype ↥(Finset.univ.image d))
  let D : W → Mat n := fun w => Matrix.diagonal fun i => if d i = w then 1 else 0
  have hconj : ∀ A B : Mat n, V * A * star V * (V * B * star V) = V * (A * B) * star V := by
    intro A B
    calc _ = V * A * (star V * V) * B * star V := by simp only [mul_assoc]
      _ = _ := by rw [hV1, mul_one]; simp only [mul_assoc]
  refine ⟨W, inferInstance, inferInstance, ⟨⟨fun w => V * D w * star V, Subtype.val, ?_, ?_, ?_, ?_,
    Subtype.val_injective, ?_⟩⟩⟩
  · intro w w'
    rw [hconj, Matrix.diagonal_mul_diagonal]
    split_ifs with hw
    · subst hw
      congr 3
      funext i
      split_ifs <;> simp
    · have h1 : (fun i => (if d i = w then (1 : ℂ) else 0) * if d i = w' then 1 else 0) = 0 := by
        funext i
        split_ifs with h2 h3
        · exact absurd (Subtype.ext (h2.symm.trans h3)) hw
        · simp
        · simp
        · simp
      rw [h1, Matrix.diagonal_zero', mul_zero, zero_mul]
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : ∑ w, D w = 1 := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩]
        · simp
        · intro w _ hw
          exact ite_eq_right fun h2 => hw (Subtype.ext h2.symm)
        · simp
      · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [h1, mul_one, hV2]
  · intro w h0
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp w.2
    have h1 : D w = 0 := by
      calc D w = star V * V * D w * (star V * V) := by rw [hV1, one_mul, mul_one]
        _ = star V * (V * D w * star V) * V := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    have h2 := congrFun (congrFun h1 i) i
    simp [D, hi] at h2
  · intro w
    rw [star_mul, star_mul, star_star, ← mul_assoc]
    congr 2
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · have h1 : ∑ w : W, (w : ℂ) • D w = Matrix.diagonal d := by
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.smul_apply, Matrix.diagonal_apply_eq]
        rw [Finset.sum_eq_single ⟨d i, Finset.mem_image_of_mem d (Finset.mem_univ i)⟩]
        · simp
        · intro w _ hw
          rw [ite_eq_right fun h2 => hw (Subtype.ext h2.symm), smul_zero]
        · simp
      · simp [D, Matrix.diagonal_apply_ne _ hij]
    have h2 : ∑ w : W, (w : ℂ) • (V * D w * star V) = V * (∑ w : W, (w : ℂ) • D w) * star V := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [mul_smul_comm, smul_mul_assoc]
    rw [h2, h1, ← hd]
    calc toMat h = V * star V * toMat h * (V * star V) := by rw [hV2, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]; rfl

namespace SpecDec

variable {W : Type} [Fintype W] [DecidableEq W] {A : Mat n} (S : SpecDec A W)

/-- Combinations of the projectors, as an algebra homomorphism. -/
def comb : (W → ℂ) →ₐ[ℂ] Mat n :=
  AlgHom.ofLinearMap (Fintype.linearCombination ℂ S.Pr)
    (by simp [Fintype.linearCombination_apply, S.sum_eq])
    (by
      intro f f'
      simp only [Fintype.linearCombination_apply, Finset.sum_mul, Pi.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single w]
      · rw [smul_mul_smul_comm, S.orth, ite_eq_left rfl]
      · intro w' _ hw'
        rw [smul_mul_smul_comm, S.orth, ite_eq_right hw'.symm, smul_zero]
      · simp)

theorem comb_apply (f : W → ℂ) : S.comb f = ∑ w, f w • S.Pr w := rfl

theorem comb_ev : S.comb S.ev = A := S.dec.symm

theorem comb_mul_Pr (f : W → ℂ) (w : W) : S.comb f * S.Pr w = f w • S.Pr w := by
  rw [comb_apply, Finset.sum_mul, Finset.sum_eq_single w]
  · rw [smul_mul_assoc, S.orth, ite_eq_left rfl]
  · intro w' _ hw'
    rw [smul_mul_assoc, S.orth, ite_eq_right hw', smul_zero]
  · simp

theorem comb_injective : Function.Injective S.comb := by
  intro f f' h
  funext w
  have h1 : f w • S.Pr w = f' w • S.Pr w := by rw [← comb_mul_Pr, ← comb_mul_Pr, h]
  exact smul_left_injective ℂ (S.ne_zero w) h1

theorem star_comb (f : W → ℂ) : star (S.comb f) = S.comb (star f) := by
  simp only [comb_apply, star_sum, star_smul, S.star_eq]
  rfl

theorem continuous_comb : Continuous S.comb :=
  S.comb.toLinearMap.continuous_of_finiteDimensional

theorem exp_comb (f : W → ℂ) : NormedSpace.exp (S.comb f) = S.comb fun w => Complex.exp (f w) := by
  have h1 := NormedSpace.map_exp (S.comb : (W → ℂ) →+* Mat n) S.continuous_comb f
  refine h1.symm.trans (congrArg S.comb (funext fun w => ?_))
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The combinations of the projectors form a real subspace. -/
def range : Submodule ℝ (Mat n) := LinearMap.range (S.comb.toLinearMap.restrictScalars ℝ)

theorem mem_range {X : Mat n} : X ∈ S.range ↔ ∃ f, S.comb f = X := Iff.rfl

end SpecDec

/-- The elements of the torus are combinations of the projectors. -/
theorem SpecDec.mem_range_of_mem_cyc {h : G} {W : Type} [Fintype W] [DecidableEq W]
    (S : SpecDec (toMat h) W) {k : G} (hk : k ∈ cyc h) : toMat k ∈ S.range := by
  let T : Subgroup G :=
    { carrier := {k | toMat k ∈ S.range}
      one_mem' := S.mem_range.mpr ⟨1, map_one _⟩
      mul_mem' := by
        rintro a b ⟨f, hf⟩ ⟨f', hf'⟩
        have hf1 : S.comb f = toMat a := hf
        have hf2 : S.comb f' = toMat b := hf'
        exact S.mem_range.mpr ⟨f * f', by rw [map_mul, hf1, hf2, toMat_mul]⟩
      inv_mem' := by
        rintro a ⟨f, hf⟩
        have hf1 : S.comb f = toMat a := hf
        exact S.mem_range.mpr ⟨star f, by rw [← S.star_comb, hf1, toMat_inv]⟩ }
  have hcl : IsClosed (T : Set G) := S.range.closed_of_finiteDimensional.preimage continuous_toMat
  have h1 : cyc h ≤ T := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hcl
    rw [Subgroup.zpowers_le]
    exact S.mem_range.mpr ⟨S.ev, S.comb_ev⟩
  exact h1 hk

end GoldmanDenseOrbits.Span
