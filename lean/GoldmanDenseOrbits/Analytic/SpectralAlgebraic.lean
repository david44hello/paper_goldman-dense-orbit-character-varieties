-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Spectral projectors are algebraic in the matrix entries

Let `R` be a domain over a domain `A`, and let `M` be a matrix over `R` whose entries are algebraic
over `A`. If `M = ∑ w, ev w • Pr w` for orthogonal idempotent matrices `Pr w ≠ 0` with sum `1` and
pairwise different `ev w`, then all `ev w` and all entries of all `Pr w` are algebraic over `A`.
Hence `∑ w, z w • Pr w` has algebraic entries for all algebraic `z w`.
-/

@[expose] public section

open Matrix

namespace GoldmanDenseOrbits

section
variable {A R : Type*} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
variable {n W : Type*} [Fintype n] [DecidableEq n] [Fintype W] [DecidableEq W]

/-- A polynomial in `∑ w, ev w • Pr w` is computed on the coefficients `ev w`. -/
theorem aeval_sum_smul_idempotents (ev : W → R) (Pr : W → Matrix n n R)
    (horth : ∀ w w', Pr w * Pr w' = if w = w' then Pr w else 0) (hsum : ∑ w, Pr w = 1)
    (p : Polynomial R) :
    Polynomial.aeval (∑ w, ev w • Pr w) p = ∑ w, p.eval (ev w) • Pr w := by
  induction p using Polynomial.induction_on with
  | C r => simp [Algebra.algebraMap_eq_smul_one, ← hsum, Finset.smul_sum]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | monomial k r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, Polynomial.aeval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single w]
    · rw [smul_mul_smul_comm, horth, ite_eq_left rfl]
      simp
    · intro w' _ hw'
      rw [smul_mul_smul_comm, horth, ite_eq_right hw'.symm, smul_zero]
    · simp

/-- The coefficients `ev w` are algebraic. -/
theorem isAlgebraic_spectral_value (M : Matrix n n R) (hM : ∀ i j, IsAlgebraic A (M i j))
    (ev : W → R) (Pr : W → Matrix n n R)
    (horth : ∀ w w', Pr w * Pr w' = if w = w' then Pr w else 0)
    (hdec : M = ∑ w, ev w • Pr w) (w : W) (hne : Pr w ≠ 0) : IsAlgebraic A (ev w) := by
  let S := Subalgebra.algebraicClosure A R
  let M' : Matrix n n S := fun i j => ⟨M i j, hM i j⟩
  have hM' : M'.map (algebraMap S R) = M := rfl
  have h1 : (scalar n (ev w) - M) * Pr w = 0 := by
    have h2 : M * Pr w = ev w • Pr w := by
      rw [hdec, Finset.sum_mul, Finset.sum_eq_single w]
      · rw [smul_mul_assoc, horth, ite_eq_left rfl]
      · intro w' _ hw'
        rw [smul_mul_assoc, horth, ite_eq_right hw', smul_zero]
      · simp
    rw [sub_mul, h2]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  have hdet : (scalar n (ev w) - M).det = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, (fun i => Pr w i j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Matrix.ext fun i j => congrFun (h j) i)
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hj, ?_⟩
    ext i
    exact congrFun (congrFun h1 i) j
  have hroot : Polynomial.aeval (ev w) M'.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, hM',
      Matrix.eval_charpoly, hdet]
  have hS : IsAlgebraic S (ev w) := ⟨M'.charpoly, M'.charpoly_monic.ne_zero, hroot⟩
  exact hS.restrictScalars A

/-- The entries of the projectors `Pr w` are algebraic. -/
theorem isAlgebraic_spectral_projector (M : Matrix n n R) (hM : ∀ i j, IsAlgebraic A (M i j))
    (ev : W → R) (Pr : W → Matrix n n R)
    (horth : ∀ w w', Pr w * Pr w' = if w = w' then Pr w else 0) (hsum : ∑ w, Pr w = 1)
    (hdec : M = ∑ w, ev w • Pr w) (hne : ∀ w, Pr w ≠ 0) (hdist : Function.Injective ev)
    (w : W) (i j : n) : IsAlgebraic A (Pr w i j) := by
  let S := Subalgebra.algebraicClosure A R
  have hev : ∀ w, IsAlgebraic A (ev w) := fun w =>
    isAlgebraic_spectral_value M hM ev Pr horth hdec w (hne w)
  let M' : Matrix n n S := fun i j => ⟨M i j, hM i j⟩
  have hM' : (algebraMap S R).mapMatrix M' = M := rfl
  let p' : Polynomial S := ∏ w' ∈ Finset.univ.erase w, (Polynomial.X - Polynomial.C ⟨ev w', hev w'⟩)
  let p : Polynomial R := ∏ w' ∈ Finset.univ.erase w, (Polynomial.X - Polynomial.C (ev w'))
  have hp : p'.map (algebraMap S R) = p := by
    simp only [p', p, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have h1 : Polynomial.aeval M p = p.eval (ev w) • Pr w := by
    conv_lhs => rw [hdec]
    rw [aeval_sum_smul_idempotents ev Pr horth hsum, Finset.sum_eq_single w]
    · intro w' _ hw'
      have : p.eval (ev w') = 0 := by
        simp only [p, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hw', Finset.mem_univ _⟩) (by simp)
      rw [this, zero_smul]
    · simp
  have h2 : Polynomial.aeval M p = (algebraMap S R).mapMatrix (Polynomial.aeval M' p') := by
    rw [← hp, ← hM', Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.hom_eval₂]
    congr 1
    ext x i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply, hij]
  have h3 : p.eval (ev w) ≠ 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun w' hw' =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw').1 (hdist h).symm
  have h4 : p.eval (ev w) * Pr w i j = ((Polynomial.aeval M' p') i j : S) := by
    have := congrFun (congrFun (h1.symm.trans h2) i) j
    simpa using this
  have h5 : IsAlgebraic A (p.eval (ev w)) := by
    have : p.eval (ev w) = ((p'.eval ⟨ev w, hev w⟩ : S) : R) := by
      rw [← hp, Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ p' (RingHom.id S) (algebraMap S R) ⟨ev w, hev w⟩).symm
    rw [this]
    exact (p'.eval ⟨ev w, hev w⟩).2
  refine h5.of_mul (mem_nonZeroDivisors_of_ne_zero h3) ?_
  rw [h4]
  exact ((Polynomial.aeval M' p') i j).2

/-- **The twisting element is algebraic.** `∑ w, z w • Pr w` has algebraic entries for algebraic
`z w`. For `M = k a k⁻¹` with `a` in a torus whose weights take different values at `a`, and
`z w` the values of the weights at `t`, this element is `k t k⁻¹`. -/
theorem isAlgebraic_twisting_element (M : Matrix n n R) (hM : ∀ i j, IsAlgebraic A (M i j))
    (ev : W → R) (Pr : W → Matrix n n R)
    (horth : ∀ w w', Pr w * Pr w' = if w = w' then Pr w else 0) (hsum : ∑ w, Pr w = 1)
    (hdec : M = ∑ w, ev w • Pr w) (hne : ∀ w, Pr w ≠ 0) (hdist : Function.Injective ev)
    (z : W → R) (hz : ∀ w, IsAlgebraic A (z w)) (i j : n) :
    IsAlgebraic A ((∑ w, z w • Pr w) i j) := by
  rw [Matrix.sum_apply]
  refine (Subalgebra.algebraicClosure A R).sum_mem fun w _ => ?_
  exact (hz w).mul (isAlgebraic_spectral_projector M hM ev Pr horth hsum hdec hne hdist w i j)

end

end GoldmanDenseOrbits

