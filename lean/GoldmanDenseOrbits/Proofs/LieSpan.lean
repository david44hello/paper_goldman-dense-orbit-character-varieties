-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace GoldmanDenseOrbits

open Matrix Complex
open scoped ComplexConjugate

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

/-- A four-dimensional slice of the purely imaginary symmetric matrices. -/
private def imagPart (d p q r : ℝ) : M3 :=
  I • !![-2 * (d : ℂ), (p : ℂ), (q : ℂ);
         (p : ℂ), (d : ℂ), (r : ℂ);
         (q : ℂ), (r : ℂ), (d : ℂ)]

/-- Real skew-symmetric matrices. -/
private def realPart (p q r : ℝ) : M3 :=
  !![0, (p : ℂ), (q : ℂ); -(p : ℂ), 0, (r : ℂ); -(q : ℂ), -(r : ℂ), 0]

private noncomputable def reflector (u : ℝ) : M3 :=
  !![0, (u : ℂ), (u : ℂ); (u : ℂ), -1/2, 1/2; (u : ℂ), 1/2, -1/2]

private theorem reflector_eq (u : ℝ) (hu : u^2 = 1/2) :
    sMat (realVec u (1/2) (1/2)) = reflector u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [reflector, sMat, realVec, Matrix.one_apply, vecMulVec, Complex.star_def, map_ofNat] <;>
    ring_nf
  norm_num [hu]

private theorem reflector_mul (u : ℝ) (hu : u^2 = 1/2) :
    reflector u * reflector u = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [reflector, Matrix.one_apply] <;>
    ring_nf <;> norm_num [hu]

private theorem reflector_conjugation (u : ℝ) (hu : u^2 = 1/2) :
    (4 : ℝ) • (reflector u * X0 * reflector u) = imagPart 1 (2*u) (-(2*u)) 3 := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [reflector, X0, Dmat, imagPart, Matrix.diagonal_apply, Complex.real_smul] <;>
    ring_nf <;> norm_num [hu]

private theorem four_y :
    ∃ t : ℝ, t ≠ 0 ∧ (4 : ℝ) • Ymat = imagPart 1 t (-t) 3 := by
  let u := 1 / Real.sqrt 2
  have hu : u^2 = 1/2 := by
    rw [show u = 1 / Real.sqrt 2 from rfl, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨2 * u, mul_ne_zero (by norm_num) (by unfold u; positivity), ?_⟩
  unfold Ymat v3
  rw [reflector_eq u hu, Matrix.inv_eq_right_inv (reflector_mul u hu)]
  exact reflector_conjugation u hu

private theorem X_imag (d p q r : ℝ) :
    comm X0 (imagPart d p q r) = realPart (-2*p) (-q) r := by
  ext i j
  simp only [comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X0, Dmat, imagPart, realPart, Matrix.diagonal_apply] <;> ring

private theorem X_real (p q r : ℝ) :
    comm X0 (realPart p q r) = imagPart 0 (2*p) q (-r) := by
  ext i j
  simp only [comm, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [X0, Dmat, imagPart, realPart, Matrix.diagonal_apply] <;> ring

private theorem second_imag (p q r : ℝ) :
    comm (imagPart 1 0 0 0) (imagPart 0 p q r) = realPart (3*p) (3*q) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [imagPart, realPart, comm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem X0_mem : X0 ∈ su3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [X0, Dmat, diagonal_apply, Complex.star_def, Matrix.conjTranspose_apply]
  · norm_num [X0, Dmat, trace_fin_three, Fin.sum_univ_three]

private theorem imag_mem (d p q r : ℝ) : imagPart d p q r ∈ su3 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [imagPart, Complex.star_def, Matrix.conjTranspose_apply]
  · simp [imagPart, trace_fin_three]
    ring

private theorem add_imag (d p q r e a b c : ℝ) :
    imagPart d p q r + imagPart e a b c = imagPart (d+e) (p+a) (q+b) (r+c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [imagPart] <;> ring

private theorem smul_imag (t d p q r : ℝ) :
    t • imagPart d p q r = imagPart (t*d) (t*p) (t*q) (t*r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [imagPart, Complex.real_smul] <;> ring

/-- In a subspace closed under brackets with the first diagonal, use
the squared adjoint action to separate the 12 entry from the other two. -/
private theorem imaginary_span (V : Submodule ℝ M3)
    (hX : X0 ∈ V) (hY : Ymat ∈ V) (hcomm : ∀ A ∈ V, ∀ B ∈ V, comm A B ∈ V)
    (d p q r : ℝ) : imagPart d p q r ∈ V := by
  obtain ⟨t, ht, hy⟩ := four_y
  have h0 := V.smul_mem (4 : ℝ) hY
  rw [hy] at h0
  have step {e a b c : ℝ} (h : imagPart e a b c ∈ V) :
      imagPart 0 (-4*a) (-b) (-c) ∈ V := by
    have h2 := hcomm _ hX _ (hcomm _ hX _ h)
    rw [X_imag, X_real, show (2 : ℝ) * (-2*a) = -4*a by ring] at h2
    exact h2
  have h2 := step h0
  have h4 := step h2
  have hp : imagPart 0 1 0 0 ∈ V := by
    apply (V.smul_mem_iff (show (12 : ℝ) * t ≠ 0 from mul_ne_zero (by norm_num) ht)).mp
    have he : (12*t) • imagPart 0 1 0 0 =
        imagPart 0 (-4*t) (- -t) (-3) + imagPart 0 (-4*(-4*t)) (- - -t) (- -3) := by
      rw [smul_imag, add_imag]
      congr 1 <;> ring
    rw [he]
    exact V.add_mem h2 h4
  have hd : imagPart 1 0 0 0 ∈ V := by
    have h := V.add_mem (V.add_mem h0 h2) (V.smul_mem (3*t) hp)
    rw [add_imag, smul_imag, add_imag] at h
    convert h using 2 <;> ring
  have hqr : imagPart 0 0 (-t) 3 ∈ V := by
    have h := V.add_mem (V.add_mem h0 (V.smul_mem (-1 : ℝ) hd)) (V.smul_mem (-t) hp)
    rw [smul_imag, add_imag, smul_imag, add_imag] at h
    convert h using 2 <;> ring
  -- The second diagonal acts nontrivially on 13 but kills 23.
  have hq : imagPart 0 0 1 0 ∈ V := by
    apply (V.smul_mem_iff (show (-3 : ℝ) * t ≠ 0 from mul_ne_zero (by norm_num) ht)).mp
    have h := hcomm _ hX _ (hcomm _ hd _ hqr)
    rw [second_imag, X_real] at h
    rw [smul_imag]
    convert h using 2 <;> ring
  have hr : imagPart 0 0 0 1 ∈ V := by
    apply (V.smul_mem_iff (show (3 : ℝ) ≠ 0 by norm_num)).mp
    have h := V.add_mem hqr (V.smul_mem t hq)
    rw [smul_imag, add_imag] at h
    rw [smul_imag]
    convert h using 2 <;> ring
  have h := V.add_mem (V.add_mem (V.smul_mem d hd) (V.smul_mem p hp))
    (V.add_mem (V.smul_mem q hq) (V.smul_mem r hr))
  simpa only [smul_imag, add_imag, mul_zero, mul_one, zero_add, add_zero] using h

/-- Decompose a traceless skew-Hermitian matrix into the two diagonal
directions and its real skew and imaginary symmetric off-diagonal entries. -/
private theorem skew_coordinates (A : M3) (hA : A ∈ su3) :
    A = ((A 2 2).im - (A 1 1).im) • X0 +
      imagPart (A 2 2).im (A 0 1).im (A 0 2).im (A 1 2).im +
      realPart (A 0 1).re (A 0 2).re (A 1 2).re := by
  obtain ⟨hsk, htr⟩ := hA
  have hentry (i j : Fin 3) : conj (A i j) = -A j i := by
    have h := congrArg (fun B : M3 ↦ B j i) hsk
    simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] using h
  have hr (i j : Fin 3) : (A j i).re = -(A i j).re := by
    have h := congrArg Complex.re (hentry i j)
    simp only [conj_re, neg_re] at h
    linarith only [h]
  have hi (i j : Fin 3) : (A j i).im = (A i j).im := by
    have h := congrArg Complex.im (hentry i j)
    simpa using h.symm
  rw [trace_fin_three] at htr
  have ht := congrArg Complex.im htr
  simp only [add_im, zero_im] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [imagPart, realPart, X0, Dmat, Matrix.diagonal_apply, Complex.real_smul] <;>
    linarith only [ht, hr 0 0, hr 1 1, hr 2 2, hr 0 1, hr 0 2, hr 1 2, hi 0 1, hi 0 2, hi 1 2]

/-- The concrete pair generates the full real special unitary Lie algebra.
After isolating a second diagonal, commutators separate the last two
off-diagonal directions without requiring a transitivity theorem. -/
theorem sec10_lieSpan_su3_proved :
    lieClosure {X0, Ymat} = su3 := by
  apply le_antisymm
  · apply sInf_le
    constructor
    · have hY : Ymat ∈ su3 := by
        obtain ⟨t, _, hy⟩ := four_y
        apply (su3.smul_mem_iff (show (4 : ℝ) ≠ 0 by norm_num)).mp
        rw [hy]
        exact imag_mem _ _ _ _
      exact Set.insert_subset X0_mem (Set.singleton_subset_iff.mpr hY)
    · rintro A ⟨hA, tA⟩ B ⟨hB, tB⟩
      constructor
      · rw [comm, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA, hB]
        simp [neg_mul, mul_neg, neg_sub]
      · rw [comm, trace_sub, trace_mul_comm, sub_self]
  · intro A hA
    apply Submodule.mem_sInf.mpr
    rintro V ⟨hsub, hcomm⟩
    have hX : X0 ∈ V := hsub (by simp)
    have hY : Ymat ∈ V := hsub (by simp)
    have him := imaginary_span V hX hY hcomm
    have hre (p q r : ℝ) : realPart p q r ∈ V := by
      have h := hcomm _ hX _ (him 0 (-p/2) (-q) r)
      rw [X_imag, neg_neg, show -2 * (-p/2) = p by ring] at h
      exact h
    rw [skew_coordinates A hA]
    exact V.add_mem (V.add_mem (V.smul_mem _ hX) (him _ _ _ _)) (hre _ _ _)

end GoldmanDenseOrbits
