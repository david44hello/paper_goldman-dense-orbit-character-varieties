-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairGeneric
public import GoldmanDenseOrbits.Lie.PairSimple
public import GoldmanDenseOrbits.Lie.PairPerturb

/-!
# The compressed projections span all squares

For generic `A` the differences of the operators `P_A P_{tB} P_A` lie in the span `S_A` of the `e ⊗ e`, where
`e` runs through the vectors of `𝔱 ∩ W`, `W` a simple ideal. The dimension of `S_A` does not depend on `A`.
So the differences for finitely many powers `t` of `A` span `S_A` as soon as a Gram determinant is not zero.
With cleared denominators this determinant is a polynomial, invariant under conjugation. It is not zero at a
pair `A₀, exp (ε Z)`, by the expansion of second order.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Gram determinants of symmetric operators -/

theorem isSymOp_rkOp (x : Mat n) : IsSymOp (rkOp x x) := fun X Y => by
  rw [rkOp_apply, rkOp_apply, ip_smul_left, ip_smul_right, ip_comm X x]; ring

theorem IsSymOp.sum {ι : Type*} (s : Finset ι) {D : ι → Op n} (h : ∀ i, IsSymOp (D i)) :
    IsSymOp (∑ i ∈ s, D i) := fun X Y => by
  simp only [LinearMap.sum_apply, ip_sum_left, ip_sum_right]
  exact Finset.sum_congr rfl fun i _ => h i X Y

theorem IsSymOp.smul {D : Op n} (h : IsSymOp D) (r : ℝ) : IsSymOp (r • D) := fun X Y => by
  simp only [LinearMap.smul_apply, ip_smul_left, ip_smul_right]
  rw [h]

theorem IsSymOp.sub {D E : Op n} (h : IsSymOp D) (h' : IsSymOp E) : IsSymOp (D - E) := fun X Y => by
  simp only [LinearMap.sub_apply, ip_sub_left, ip_sub_right]
  rw [h, h']

theorem trace_rkOp (x y : Mat n) : LinearMap.trace ℝ (Mat n) (rkOp x y) = ip x y :=
  LinearMap.trace_smulRight (ipForm n x) y

/-- A symmetric operator with `tr D² = 0` is zero. -/
theorem IsSymOp.eq_zero_of_trace {D : Op n} (hD : IsSymOp D) (h : LinearMap.trace ℝ (Mat n) (D * D) = 0) :
    D = 0 := by
  obtain ⟨m, f, -, hf⟩ := exists_onb (⊤ : Submodule ℝ (Mat n))
  have h1 : D * D = ∑ i, rkOp (f i) ((D * D) (f i)) := LinearMap.ext fun X => by
    rw [LinearMap.sum_apply]
    conv_lhs => rw [hf X Submodule.mem_top, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, rkOp_apply, ip_comm]
  rw [h1, map_sum] at h
  have h2 : ∀ i, LinearMap.trace ℝ (Mat n) (rkOp (f i) ((D * D) (f i))) = ip (D (f i)) (D (f i)) := fun i => by
    rw [trace_rkOp, Module.End.mul_apply, ← hD]
  simp_rw [h2] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => ip_self_nonneg _] at h
  refine LinearMap.ext fun X => ?_
  rw [hf X Submodule.mem_top, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, ip_self_eq_zero.mp (h i hi), smul_zero]

/-- The Gram matrix for the trace form. -/
def gram {N : ℕ} (D : Fin N → Op n) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => LinearMap.trace ℝ (Mat n) (D i * D j)

theorem gram_mulVec {N : ℕ} (D : Fin N → Op n) (c : Fin N → ℝ) (i : Fin N) :
    (gram D).mulVec c i = LinearMap.trace ℝ (Mat n) (D i * ∑ j, c j • D j) := by
  rw [Finset.mul_sum, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem linearIndependent_of_gram {N : ℕ} {D : Fin N → Op n} (h : (gram D).det ≠ 0) :
    LinearIndependent ℝ D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  refine h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h0 => hi (congrFun h0 i), ?_⟩)
  funext i
  rw [gram_mulVec, hc, mul_zero, map_zero]
  rfl

theorem gram_ne_zero {N : ℕ} {D : Fin N → Op n} (hD : ∀ i, IsSymOp (D i)) (h : LinearIndependent ℝ D) :
    (gram D).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h2 : LinearMap.trace ℝ (Mat n) ((∑ i, c i • D i) * ∑ j, c j • D j) = 0 := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, map_smul, ← gram_mulVec, h1, Pi.zero_apply, smul_zero]
  have h3 := (IsSymOp.sum Finset.univ fun i => (hD i).smul (c i)).eq_zero_of_trace h2
  exact hc (funext (Fintype.linearIndependent_iff.mp h c h3))

theorem tendsto_gram {β : Type*} {l : Filter β} {N : ℕ} {D : β → Fin N → Op n} {D₀ : Fin N → Op n}
    (h : ∀ i, TendstoOp (fun s => D s i) l (D₀ i)) :
    Tendsto (fun s => (gram (D s)).det) l (𝓝 (gram D₀).det) := by
  refine ((Continuous.matrix_det continuous_id).tendsto (gram D₀)).comp ?_
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ((h i).mul (h j)).trace

/-! ### The span of the squares -/

/-- The span of the squares `e ⊗ e` with `e ∈ 𝔱 ∩ W`, `W` a simple ideal. -/
def sqSpan (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (T : Submodule ℝ (Mat n)) : Submodule ℝ (Op n) :=
  Submodule.span ℝ {D | ∃ W, IsSimpleIdeal G W ∧ ∃ e ∈ W ⊓ T, D = rkOp e e}

/-- A symmetric operator with values in `E` is a combination of squares of vectors of `E`. -/
theorem IsSymOp.mem_span {D : Op n} (hD : IsSymOp D) {E : Submodule ℝ (Mat n)} (h : ∀ X, D X ∈ E) :
    D ∈ Submodule.span ℝ {F | ∃ e ∈ E, F = rkOp e e} := by
  obtain ⟨m, f, hfE, hf⟩ := exists_onb E
  have h1 : D = ∑ i, rkOp (D (f i)) (f i) := LinearMap.ext fun X => by
    rw [LinearMap.sum_apply]
    conv_lhs => rw [hf (D X) (h X)]
    exact Finset.sum_congr rfl fun i _ => by rw [rkOp_apply, hD, ip_comm]
  have h2 : D = ∑ i, rkOp (f i) (D (f i)) := LinearMap.ext fun X => eq_of_ip fun Y => by
    rw [hD, LinearMap.sum_apply, ip_sum_left]
    conv_lhs => rw [hf (D Y) (h Y), ip_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rkOp_apply, ip_smul_left, ip_smul_right, hD, ip_comm Y, ip_comm X, mul_comm]
  have h3 : (2 : ℝ) • D = ∑ i, (rkOp (D (f i) + f i) (D (f i) + f i) - rkOp (D (f i)) (D (f i)) -
      rkOp (f i) (f i)) := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← rkB_apply, map_add, LinearMap.add_apply]
    abel
  rw [← Submodule.smul_mem_iff _ (two_ne_zero (α := ℝ)), h3]
  refine Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.subset_span ⟨_, E.add_mem (h _) (hfE i), rfl⟩
  · exact Submodule.subset_span ⟨_, h _, rfl⟩
  · exact Submodule.subset_span ⟨_, hfE i, rfl⟩

section Facts

variable (hL : LieFacts G)
include hL

omit hL in
theorem isSymOp_prF_sub (h h' : G) : IsSymOp (prF h - prF h') :=
  (isSymOp_orthProj (fixAlg h)).sub (isSymOp_orthProj (fixAlg h'))

omit hL in
/-- The projection to a stable subspace preserves the fixed algebras. -/
theorem orthProj_mem_fixAlg {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {h : G} {X : Mat n}
    (hX : X ∈ fixAlg h) : orthProj W X ∈ fixAlg h :=
  mem_fixAlg.mpr ⟨hW.1 (orthProj_mem W X), by rw [← orthProj_Ad hW.2, (mem_fixAlg.mp hX).2]⟩

omit hL in
/-- The projection to a fixed algebra preserves stable subspaces. -/
theorem prF_mem {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (h : G) {X : Mat n} (hX : X ∈ W) :
    prF h X ∈ W := by
  have h1 : prF h X = orthProj W (prF h X) := by
    refine orthProj_unique (orthProj_mem_fixAlg hW (orthProj_mem _ _)) fun Y hY => ?_
    have h2 := orthProj_mem_fixAlg hW hY
    rw [ip_sub_left, isSymOp_orthProj W, prF, ip_orthProj_left _ X h2, ← isSymOp_orthProj W,
      orthProj_of_mem hX, sub_self]
  rw [h1]
  exact orthProj_mem W _

/-- The component of a vector outside the simple ideals is central. -/
theorem sub_sum_mem_centre {X : Mat n} (hX : X ∈ lieAlg G) :
    X - ∑ W ∈ hL.finite.toFinset, orthProj W X ∈ centreAlg G := by
  classical
  let R : Op n := 1 - ∑ W ∈ hL.finite.toFinset, orthProj W
  have hR : ∀ X, R X = X - ∑ W ∈ hL.finite.toFinset, orthProj W X := fun X => by
    simp only [R, LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply]
  have h1 : lieAlg G ≤ (centreAlg G).comap R := by
    rw [← hL.sup]
    refine sup_le (fun Y hY => ?_) (sSup_le fun W hW Y hY => ?_)
    · rw [Submodule.mem_comap, hR, Finset.sum_eq_zero, sub_zero]
      · exact hY
      · intro W hW
        refine orthProj_of_orth fun Z hZ => ?_
        rw [ip_comm]
        exact hL.orth_centre W (hL.finite.mem_toFinset.mp hW) Z hZ Y hY
    · rw [Submodule.mem_comap, hR, Finset.sum_eq_single W, orthProj_of_mem hY, sub_self]
      · exact Submodule.zero_mem _
      · intro W' hW' hne
        exact orthProj_of_orth fun Z hZ =>
          hL.orth W W' hW (hL.finite.mem_toFinset.mp hW') (Ne.symm hne) Y hY Z hZ
      · intro h; exact absurd (hL.finite.mem_toFinset.mpr hW) h
  have h2 : R X ∈ centreAlg G := h1 hX
  rwa [hR] at h2

omit hL in
theorem centre_le_fixAlg (h : G) : centreAlg G ≤ fixAlg h := fun _ hX =>
  Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hX).1, (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hX).2 h⟩

omit hL in
/-- The difference of two compressed projections. -/
def cmp (T : Submodule ℝ (Mat n)) (h h' : G) : Op n := orthProj T * (prF h - prF h') * orthProj T

omit hL in
theorem isSymOp_cmp (T : Submodule ℝ (Mat n)) (h h' : G) : IsSymOp (cmp T h h') := fun X Y => by
  change ip (orthProj T ((prF h - prF h') (orthProj T X))) Y = ip X (orthProj T ((prF h - prF h') (orthProj T Y)))
  rw [isSymOp_orthProj T, isSymOp_prF_sub h h', isSymOp_orthProj T]

omit hL in
theorem ip_cmp {T : Submodule ℝ (Mat n)} (h h' : G) {X Y : Mat n} (hX : X ∈ T) (hY : Y ∈ T) :
    ip (cmp T h h' X) Y = ip (orthProj (fixAlg h) X) Y - ip (orthProj (fixAlg h') X) Y := by
  have h1 : cmp T h h' X = orthProj T (prF h (orthProj T X) - prF h' (orthProj T X)) := rfl
  rw [h1, ip_orthProj_left _ _ hY, orthProj_of_mem hX, ip_sub_left, prF, prF]

omit hL in
theorem smul_sub_cmp (T : Submodule ℝ (Mat n)) (h h' : G) (r : ℝ) :
    r • (orthProj T * (1 - prF h') * orthProj T) - r • (orthProj T * (1 - prF h) * orthProj T) =
      r • cmp T h h' := by
  refine LinearMap.ext fun X => ?_
  change r • orthProj T (orthProj T X - prF h' (orthProj T X)) -
    r • orthProj T (orthProj T X - prF h (orthProj T X)) =
      r • orthProj T (prF h (orthProj T X) - prF h' (orthProj T X))
  simp only [map_sub, smul_sub]
  abel

/-- The differences of compressed projections are combinations of squares. -/
theorem cmp_mem (A h h' : G) : cmp (fixAlg A) h h' ∈ sqSpan G (fixAlg A) := by
  set T := fixAlg A with hT
  set S := hL.finite.toFinset with hS
  have hTG : T ≤ lieAlg G := fun X hX => (mem_fixAlg.mp hX).1
  let D : Submodule ℝ (Mat n) → Op n := fun W =>
    orthProj T * orthProj W * (prF h - prF h') * orthProj W * orthProj T
  have hDa : ∀ W X, D W X = orthProj T (orthProj W ((prF h - prF h') (orthProj W (orthProj T X)))) :=
    fun _ _ => rfl
  have h1 : cmp T h h' = ∑ W ∈ S, D W := by
    refine LinearMap.ext fun X => ?_
    set Y := orthProj T X with hY
    have hYG : Y ∈ lieAlg G := hTG (orthProj_mem _ _)
    have h2 := sub_sum_mem_centre hL hYG
    have h3 : (prF h - prF h') (Y - ∑ W ∈ S, orthProj W Y) = 0 := by
      rw [LinearMap.sub_apply, prF, prF, orthProj_of_mem (centre_le_fixAlg h h2),
        orthProj_of_mem (centre_le_fixAlg h' h2), sub_self]
    have h4 : (prF h - prF h') Y = ∑ W ∈ S, orthProj W ((prF h - prF h') (orthProj W Y)) := by
      rw [map_sub, sub_eq_zero, map_sum] at h3
      rw [h3]
      refine Finset.sum_congr rfl fun W hW => (orthProj_of_mem ?_).symm
      have hW' := (hL.finite.mem_toFinset.mp hW).1
      exact W.sub_mem (prF_mem hW' h (orthProj_mem W Y)) (prF_mem hW' h' (orthProj_mem W Y))
    change orthProj T ((prF h - prF h') Y) = _
    rw [h4, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun W _ => (hDa W X).symm
  rw [h1]
  refine Submodule.sum_mem _ fun W hW => ?_
  have hWs : IsSimpleIdeal G W := hL.finite.mem_toFinset.mp hW
  have h2 : IsSymOp (D W) := fun X Y => by
    rw [hDa, hDa, isSymOp_orthProj T, isSymOp_orthProj W, isSymOp_prF_sub h h',
      isSymOp_orthProj W, isSymOp_orthProj T]
  have h3 : ∀ X, D W X ∈ W ⊓ T := fun X => ⟨prF_mem hWs.1 A (orthProj_mem W _), orthProj_mem T _⟩
  refine Submodule.span_mono ?_ (h2.mem_span h3)
  rintro F ⟨e, he, rfl⟩
  exact ⟨W, hWs, e, he, rfl⟩

/-- The span of the squares has the same dimension for all generic elements. -/
theorem finrank_sqSpan_le [CompactSpace G] {A A' : G} (hA : IsGenericElt A) (hA' : IsGenericElt A') :
    Module.finrank ℝ (sqSpan G (fixAlg A)) ≤ Module.finrank ℝ (sqSpan G (fixAlg A')) := by
  obtain ⟨g, hg⟩ := exists_conj hL hA hA'
  have h1 : ∀ e, cj g (rkOp e e) = rkOp (Ad g e) (Ad g e) := fun e => LinearMap.ext fun X => by
    rw [cj_apply, rkOp_apply, rkOp_apply, map_smul, Ad_symm]
  have h2 : (sqSpan G (fixAlg A)).map ((cj g : Op n ≃ₐ[ℝ] Op n).toLinearEquiv : Op n →ₗ[ℝ] Op n) ≤
      sqSpan G (fixAlg A') := by
    rw [sqSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨W, hW, e, he, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨W, hW, Ad g e, ⟨hW.1.2 g e he.1, hg e he.2⟩, h1 e⟩
  calc Module.finrank ℝ (sqSpan G (fixAlg A))
      = Module.finrank ℝ ((sqSpan G (fixAlg A)).map
          ((cj g : Op n ≃ₐ[ℝ] Op n).toLinearEquiv : Op n →ₗ[ℝ] Op n)) :=
        (LinearEquiv.finrank_map_eq (cj g : Op n ≃ₐ[ℝ] Op n).toLinearEquiv _).symm
    _ ≤ _ := Submodule.finrank_mono h2

end Facts

/-! ### The polynomial condition -/

/-- The difference of compressed projections with cleared denominators. -/
def cmpNum (A h h' : G) : Op n := num A * (dlt h' • num h - dlt h • num h') * num A

/-- The Gram determinant of finitely many differences, times all denominators. -/
def pSq {N : ℕ} (A : G) (h h' : Fin N → G) : ℝ :=
  dlt A * (∏ j, dlt (h j) * dlt (h' j)) * (gram fun j => cmpNum A (h j) (h' j)).det

section Facts

variable (hL : LieFacts G)
include hL

theorem cmpNum_eq {A h h' : G} (hA : IsRegularElt A) (hh : IsRegularElt h) (hh' : IsRegularElt h') :
    cmpNum A h h' = (dlt A * dlt A * (dlt h * dlt h')) • cmp (fixAlg A) h h' := by
  refine LinearMap.ext fun X => ?_
  change num A ((dlt h' • num h - dlt h • num h') (num A X)) =
    (dlt A * dlt A * (dlt h * dlt h')) • prF A ((prF h - prF h') (prF A X))
  rw [num_eq hL hA, num_eq hL hh, num_eq hL hh']
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
  module

theorem pSq_ne_zero {N : ℕ} {A : G} {h h' : Fin N → G} (hA : IsRegularElt A) (hh : ∀ j, IsRegularElt (h j))
    (hh' : ∀ j, IsRegularElt (h' j)) (hli : LinearIndependent ℝ fun j => cmp (fixAlg A) (h j) (h' j)) :
    pSq A h h' ≠ 0 := by
  have hd := dlt_ne_zero hL hA
  have hj : ∀ j, dlt (h j) * dlt (h' j) ≠ 0 := fun j =>
    mul_ne_zero (dlt_ne_zero hL (hh j)) (dlt_ne_zero hL (hh' j))
  refine mul_ne_zero (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun j _ => hj j)) (gram_ne_zero ?_ ?_)
  · intro j
    rw [cmpNum_eq hL hA (hh j) (hh' j)]
    exact (isSymOp_cmp _ _ _).smul _
  · have h1 := hli.units_smul fun j => Units.mk0 (dlt A * dlt A * (dlt (h j) * dlt (h' j)))
      (mul_ne_zero (mul_ne_zero hd hd) (hj j))
    have h2 : (fun j => cmpNum A (h j) (h' j)) =
        (fun j => Units.mk0 (dlt A * dlt A * (dlt (h j) * dlt (h' j)))
          (mul_ne_zero (mul_ne_zero hd hd) (hj j))) • fun j => cmp (fixAlg A) (h j) (h' j) := by
      funext j
      rw [cmpNum_eq hL hA (hh j) (hh' j)]
      rfl
    rw [h2]
    exact h1

theorem of_pSq_ne_zero {N : ℕ} {A : G} {h h' : Fin N → G} (hp : pSq A h h' ≠ 0) :
    IsRegularElt A ∧ (∀ j, IsRegularElt (h j)) ∧ (∀ j, IsRegularElt (h' j)) ∧
      LinearIndependent ℝ fun j => cmp (fixAlg A) (h j) (h' j) := by
  have h1 := left_ne_zero_of_mul hp
  have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1)
  have hA := isRegularElt_of_dlt hL (left_ne_zero_of_mul h1)
  have hh : ∀ j, IsRegularElt (h j) := fun j =>
    isRegularElt_of_dlt hL (left_ne_zero_of_mul (h2 j (Finset.mem_univ j)))
  have hh' : ∀ j, IsRegularElt (h' j) := fun j =>
    isRegularElt_of_dlt hL (right_ne_zero_of_mul (h2 j (Finset.mem_univ j)))
  refine ⟨hA, hh, hh', ?_⟩
  have h3 := linearIndependent_of_gram (right_ne_zero_of_mul hp)
  have hd := dlt_ne_zero hL hA
  have hj : ∀ j, dlt (h j) * dlt (h' j) ≠ 0 := fun j => h2 j (Finset.mem_univ j)
  have h4 : (fun j => cmpNum A (h j) (h' j)) =
      (fun j => Units.mk0 (dlt A * dlt A * (dlt (h j) * dlt (h' j)))
        (mul_ne_zero (mul_ne_zero hd hd) (hj j))) • fun j => cmp (fixAlg A) (h j) (h' j) := by
    funext j
    rw [cmpNum_eq hL hA (hh j) (hh' j)]
    rfl
  rw [h4] at h3
  exact (LinearIndependent.units_smul_iff _ _).mp h3

theorem pSq_conj {N : ℕ} (g A : G) (h h' : Fin N → G) :
    pSq (g * A * g⁻¹) (fun j => g * h j * g⁻¹) (fun j => g * h' j * g⁻¹) = pSq A h h' := by
  have h1 : ∀ j, cmpNum (g * A * g⁻¹) (g * h j * g⁻¹) (g * h' j * g⁻¹) = cj g (cmpNum A (h j) (h' j)) := by
    intro j
    simp only [cmpNum, num_conj hL, dlt_conj hL, map_mul, map_sub, map_smul]
  have h2 : (gram fun j => cmpNum (g * A * g⁻¹) (g * h j * g⁻¹) (g * h' j * g⁻¹)) =
      gram fun j => cmpNum A (h j) (h' j) := by
    ext i j
    change LinearMap.trace ℝ (Mat n) (cmpNum (g * A * g⁻¹) (g * h i * g⁻¹) (g * h' i * g⁻¹) *
      cmpNum (g * A * g⁻¹) (g * h j * g⁻¹) (g * h' j * g⁻¹)) =
        LinearMap.trace ℝ (Mat n) (cmpNum A (h i) (h' i) * cmpNum A (h j) (h' j))
    rw [h1, h1, ← map_mul, trace_cj]
  rw [pSq, pSq, h2, dlt_conj hL]
  simp only [dlt_conj hL]

omit hL in
theorem PolyFun.pSq {N : ℕ} {a : G → G → G} {h h' : Fin N → G → G → G} (ha : PolyG a)
    (hh : ∀ j, PolyG (h j)) (hh' : ∀ j, PolyG (h' j)) :
    PolyFun fun A B => pSq (a A B) (fun j => h j A B) (fun j => h' j A B) := by
  have h1 : ∀ j, PolyOp fun A B => cmpNum (a A B) (h j A B) (h' j A B) := fun j =>
    ((PolyOp.num ha).mul ((PolyOp.smul (.dlt (hh' j)) (.num (hh j))).sub
      (.smul (.dlt (hh j)) (.num (hh' j))))).mul (.num ha)
  exact ((PolyFun.dlt ha).mul (.prod _ fun j => (PolyFun.dlt (hh j)).mul (.dlt (hh' j)))).mul
    (.det fun i j => ((h1 i).mul (h1 j)).trace)

omit hL in
theorem tendsto_pSq {β : Type*} {l : Filter β} {N : ℕ} {A : G} {h h' : β → Fin N → G} {h₀ h₀' : Fin N → G}
    (hh : ∀ j, Tendsto (fun s => h s j) l (𝓝 (h₀ j))) (hh' : ∀ j, Tendsto (fun s => h' s j) l (𝓝 (h₀' j))) :
    Tendsto (fun s => pSq A (h s) (h' s)) l (𝓝 (pSq A h₀ h₀')) := by
  have hd : ∀ {k : β → G} {k₀ : G}, Tendsto k l (𝓝 k₀) → Tendsto (fun s => dlt (k s)) l (𝓝 (dlt k₀)) :=
    fun hk => PolyFun.tendsto (f := dlt) (PolyFun.dlt PolyG.fst) hk
  have hn : ∀ {k : β → G} {k₀ : G}, Tendsto k l (𝓝 k₀) → TendstoOp (fun s => num (k s)) l (num k₀) :=
    fun hk => PolyOp.tendsto (F := num) (PolyOp.num PolyG.fst) hk
  refine (tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hd (hh j)).mul (hd (hh' j)))).mul
    (tendsto_gram fun j => ?_)
  refine ((TendstoOp.const (num A)).mul ?_).mul (TendstoOp.const (num A))
  exact TendstoOp.sub (fun X => (hd (hh' j)).smul (hn (hh j) X)) (fun X => (hd (hh j)).smul (hn (hh' j) X))

/-! ### The witness -/

omit hL in
/-- A vector of the Lie algebra with all possible entries different from zero. -/
theorem exists_full (U : Mat n) : ∃ Z ∈ lieAlg G, ∀ V ∈ lieAlg G, ∀ j k, ent U V j k ≠ 0 → ent U Z j k ≠ 0 := by
  obtain ⟨Z, hZ, h1⟩ := exists_forall_ne (lieAlg G)
    (fun p : {p : Fin n × Fin n // ∃ V ∈ lieAlg G, ent U V p.1 p.2 ≠ 0} => entL U p.1.1 p.1.2)
    (fun p => p.2)
  exact ⟨Z, hZ, fun V hV j k h => h1 ⟨(j, k), V, hV, h⟩⟩

omit hL in
theorem isSymOp_qOp (T : Submodule ℝ (Mat n)) (U Z x : Mat n) : IsSymOp (qOp T U Z x) :=
  IsSymOp.sum _ fun _ => IsSymOp.sum _ fun _ => (isSymOp_rkOp _).smul _

/-- The differences of the second order terms span the squares. -/
theorem sqSpan_le [ConnectedSpace G] {T : Submodule ℝ (Mat n)} {U : Mat n} (hF : Frame G T U) {Z : Mat n}
    (hZ : ∀ V ∈ lieAlg G, ∀ j k, ent U V j k ≠ 0 → ent U Z j k ≠ 0) :
    sqSpan G T ≤ Submodule.span ℝ {D | ∃ x ∈ T, ∃ x' ∈ T, OffWalls T U x ∧ OffWalls T U x' ∧
      D = qOp T U Z x' - qOp T U Z x} := by
  set Q : Set (Op n) := {D | ∃ x ∈ T, ∃ x' ∈ T, OffWalls T U x ∧ OffWalls T U x' ∧
      D = qOp T U Z x' - qOp T U Z x} with hQ
  intro D hD
  by_contra hDQ
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hDQ
  have h1 : ∃ κ : ℝ, ∀ x ∈ T, OffWalls T U x → φ (qOp T U Z x) = κ := by
    by_cases hx : ∃ x ∈ T, OffWalls T U x
    · obtain ⟨x, hx, hw⟩ := hx
      refine ⟨φ (qOp T U Z x), fun x' hx' hw' => ?_⟩
      have h2 : qOp T U Z x' - qOp T U Z x ∈ LinearMap.ker φ :=
        hker (Submodule.subset_span ⟨x, hx, x', hx', hw, hw', rfl⟩)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
      exact h2
    · exact ⟨0, fun x' hx' hw' => absurd ⟨x', hx', hw'⟩ hx⟩
  obtain ⟨κ, h1⟩ := h1
  have h2 : ∀ V ∈ lieAlg G, ∀ j k, ent U V j k ≠ 0 → φ (rkOp (wt T U j k) (wt T U j k)) = 0 :=
    fun V hV j k h => square_of_const φ κ h1 (hZ V hV j k h)
  have h3 : sqSpan G T ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨W, hW, e, he, rfl⟩
    exact hF.square_eq_zero hL hW φ h2 he
  exact hφ (h3 hD)

/-- One pair at which the Gram determinant does not vanish, with powers of the first element as parameters,
and at least as many parameters as the dimension of the span of the squares. -/
theorem exists_pSq [ConnectedSpace G] {A : G} (hA : IsGenericElt A) :
    ∃ (B : G) (N : ℕ) (k k' : Fin N → ℤ), Module.finrank ℝ (sqSpan G (fixAlg A)) ≤ N ∧
      pSq A (fun j => A ^ k j * B) (fun j => A ^ k' j * B) ≠ 0 := by
  obtain ⟨U, hF⟩ := exists_frame hL hA
  set T := fixAlg A with hT
  have hrk : Module.finrank ℝ T = rk G := isRegularElt_iff.mp hA.regular
  obtain ⟨Z, hZ, hZf⟩ := exists_full (G := G) U
  set Q : Set (Op n) := {D | ∃ x ∈ T, ∃ x' ∈ T, OffWalls T U x ∧ OffWalls T U x' ∧
      D = qOp T U Z x' - qOp T U Z x} with hQ
  have hle : sqSpan G T ≤ Submodule.span ℝ Q := sqSpan_le hL hF hZf
  obtain ⟨N, hN, f, hfQ, hfl⟩ : ∃ N, N = Module.finrank ℝ (Submodule.span ℝ Q) ∧
      ∃ f : Fin N → Op n, (∀ i, f i ∈ Q) ∧ LinearIndependent ℝ f := by
    obtain ⟨f, hfQ, -, hfl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ Q
    exact ⟨_, rfl, f, hfQ, hfl⟩
  choose x hx x' hx' hw hw' hfe using hfQ
  -- a small perturbation of the identity
  have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, (∀ j, IsRegularElt (gexp G (x j) * gexp G (s • Z))) ∧
      (∀ j, IsRegularElt (gexp G (x' j) * gexp G (s • Z))) ∧
      LinearIndependent ℝ fun j => cmp T (gexp G (x j) * gexp G (s • Z)) (gexp G (x' j) * gexp G (s • Z)) := by
    have h2 := fun j => hF.second_order hL hrk (hx j) (hw j) hZ
    have h3 := fun j => hF.second_order hL hrk (hx' j) (hw' j) hZ
    have h4 : ∀ j, TendstoOp (fun s : ℝ => (s ^ 2)⁻¹ •
        cmp T (gexp G (x j) * gexp G (s • Z)) (gexp G (x' j) * gexp G (s • Z))) (𝓝[≠] 0) (f j) := by
      intro j
      have h5 := (h3 j).2.sub (h2 j).2
      rw [← hfe j] at h5
      intro X
      exact (h5 X).congr fun s => LinearMap.congr_fun (smul_sub_cmp T _ _ _) X
    have h5 : (gram f).det ≠ 0 := by
      refine gram_ne_zero (fun j => ?_) hfl
      rw [hfe j]
      exact (isSymOp_qOp _ _ _ _).sub (isSymOp_qOp _ _ _ _)
    filter_upwards [(eventually_all.mpr fun j => (h2 j).1).filter_mono nhdsWithin_le_nhds,
      (eventually_all.mpr fun j => (h3 j).1).filter_mono nhdsWithin_le_nhds,
      (tendsto_gram h4).eventually_ne h5, self_mem_nhdsWithin] with s hs1 hs2 hs3 hs4
    refine ⟨hs1, hs2, ?_⟩
    have h6 := linearIndependent_of_gram hs3
    have h7 : ((s ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero 2 hs4)
    exact (LinearIndependent.units_smul_iff _ fun _ => Units.mk0 _ h7).mp h6
  obtain ⟨s, hs1, hs2, hs3⟩ := h1.exists
  set B := gexp G (s • Z) with hB
  have hp := pSq_ne_zero hL hA.regular hs1 hs2 hs3
  -- powers of `A` in place of the exponentials
  set τ₀ : Fin N × Bool → G := fun q => if q.2 then gexp G (x q.1) else gexp G (x' q.1) with hτ₀
  have hτ₀m : τ₀ ∈ closure (univ.pi fun _ : Fin N × Bool => (Subgroup.zpowers A : Set G)) := by
    rw [closure_pi_set]
    refine mem_univ_pi.mpr fun q => ?_
    simp only [hτ₀]
    split_ifs
    · exact gexp_mem_closure hL hA (hx _)
    · exact gexp_mem_closure hL hA (hx' _)
  have hlim : Tendsto (fun τ : Fin N × Bool → G => pSq A (fun j => τ (j, true) * B) fun j => τ (j, false) * B)
      (𝓝 τ₀) (𝓝 (pSq A (fun j => τ₀ (j, true) * B) fun j => τ₀ (j, false) * B)) :=
    tendsto_pSq (fun j => ((continuous_apply (j, true)).tendsto τ₀).mul_const B)
      (fun j => ((continuous_apply (j, false)).tendsto τ₀).mul_const B)
  obtain ⟨τ, hτ1, hτ2⟩ := mem_closure_iff_nhds.mp hτ₀m _ (hlim.eventually_ne hp)
  have h2 : ∀ q, ∃ k : ℤ, A ^ k = τ q := fun q => Subgroup.mem_zpowers_iff.mp (mem_univ_pi.mp hτ2 q)
  choose k hk using h2
  refine ⟨B, N, fun j => k (j, true), fun j => k (j, false), hN ▸ Submodule.finrank_mono hle, ?_⟩
  simp only [hk]
  exact hτ1

/-- The condition `spans` of a good pair follows from one polynomial condition. -/
theorem spans_of_pSq [CompactSpace G] {A₀ A B : G} (hA₀ : IsGenericElt A₀) (hA : IsGenericElt A) {N : ℕ}
    {k k' : Fin N → ℤ} (hN : Module.finrank ℝ (sqSpan G (fixAlg A₀)) ≤ N)
    (hp : pSq A (fun j => A ^ k j * B) (fun j => A ^ k' j * B) ≠ 0) (W : Submodule ℝ (Mat n))
    (hW : IsSimpleIdeal G W) (e : Mat n) (he : e ∈ W ⊓ fixAlg A) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (t : Fin m → G),
      (∀ j, t j ∈ closure (Subgroup.zpowers A : Set G)) ∧ (∀ j, IsRegularElt (t j * B)) ∧
      ∀ X ∈ fixAlg A, ∀ Y ∈ fixAlg A,
        ip e X * ip e Y = ∑ j, c j * ip (orthProj (fixAlg (t j * B)) X) Y := by
  obtain ⟨-, h1, h2, h3⟩ := of_pSq_ne_zero hL hp
  set D : Fin N → Op n := fun j => cmp (fixAlg A) (A ^ k j * B) (A ^ k' j * B) with hD
  have h4 : Submodule.span ℝ (range D) = sqSpan G (fixAlg A) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact cmp_mem hL A _ _
    · rw [finrank_span_eq_card h3, Fintype.card_fin]
      exact (finrank_sqSpan_le hL hA hA₀).trans hN
  have h5 : rkOp e e ∈ Submodule.span ℝ (range D) := by
    rw [h4]
    exact Submodule.subset_span ⟨W, hW, e, he, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h5
  have h6 : ∀ X ∈ fixAlg A, ∀ Y ∈ fixAlg A, ip e X * ip e Y =
      ∑ j, (c j * ip (orthProj (fixAlg (A ^ k j * B)) X) Y +
        (-c j) * ip (orthProj (fixAlg (A ^ k' j * B)) X) Y) := by
    intro X hX Y hY
    have h7 : ip e X * ip e Y = ip (rkOp e e X) Y := by rw [rkOp_apply, ip_smul_left]
    rw [h7, ← hc, LinearMap.sum_apply, ip_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h8 : ip (D j X) Y = ip (orthProj (fixAlg (A ^ k j * B)) X) Y -
        ip (orthProj (fixAlg (A ^ k' j * B)) X) Y := ip_cmp _ _ hX hY
    rw [LinearMap.smul_apply, ip_smul_left, h8]
    ring
  let E : Fin (N + N) ≃ Fin N ⊕ Fin N := finSumFinEquiv.symm
  have h7 : ∀ q : Fin N ⊕ Fin N, Sum.elim (fun j => A ^ k j) (fun j => A ^ k' j) q ∈
      closure (Subgroup.zpowers A : Set G) := by
    rintro (j | j) <;> exact subset_closure (Subgroup.zpow_mem_zpowers A _)
  have h8 : ∀ q : Fin N ⊕ Fin N,
      IsRegularElt (Sum.elim (fun j => A ^ k j) (fun j => A ^ k' j) q * B) := by
    rintro (j | j)
    · exact h1 j
    · exact h2 j
  refine ⟨N + N, fun i => Sum.elim c (fun j => - c j) (E i),
    fun i => Sum.elim (fun j => A ^ k j) (fun j => A ^ k' j) (E i), fun i => h7 (E i), fun i => h8 (E i),
    fun X hX Y hY => ?_⟩
  · rw [h6 X hX Y hY, Finset.sum_add_distrib]
    rw [Equiv.sum_comp E fun q => Sum.elim c (fun j => - c j) q *
      ip (orthProj (fixAlg (Sum.elim (fun j => A ^ k j) (fun j => A ^ k' j) q * B)) X) Y, Fintype.sum_sum_type]
    rfl

end Facts

end GoldmanDenseOrbits.PairPos
