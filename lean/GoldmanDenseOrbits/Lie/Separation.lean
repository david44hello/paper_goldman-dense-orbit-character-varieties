-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.Tensor

/-!
# A closed subgroup is determined by its fixed vectors in the tensor powers
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set

namespace GoldmanDenseOrbits.GeneralPosition

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

instance compactSpace_unitaryGroup : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ ?_
  · have h2 : ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) =
        {A | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [h2]
    exact isClosed_eq (f := fun A : Mat n => A * star A) (continuous_id.mul continuous_star)
      continuous_const
  · intro A hA i _ j _
    simpa using entry_norm_bound_of_unitary hA i j

theorem compactSpace_of_isClosed (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact

section Average

variable (T : Subgroup G) [CompactSpace T] [MeasurableSpace T] [BorelSpace T] (μ : Measure T)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [μ.IsMulLeftInvariant] in
theorem integrable_restrict {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Continuous f) :
    Integrable (fun t : T => f t) μ :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average of the tensor power over `T`. -/
def avg (d : ℕ) : Matrix (Fin d → Base n) (Fin d → Base n) ℂ :=
  Matrix.of fun I J => ∫ t : T, tensorRep d (t : G) I J ∂μ

omit [μ.IsMulLeftInvariant] in
theorem tensorRep_mul_avg (d : ℕ) (k : G) (I J : Fin d → Base n) :
    (tensorRep d k * avg T μ d) I J = ∫ t : T, tensorRep d (k * (t : G)) I J ∂μ := by
  simp only [map_mul, Matrix.mul_apply, avg, of_apply]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro L _
    exact (integrable_restrict T μ (continuous_of_mem_polyFunK (tensorRep_entry d L J))).const_mul _

theorem tensorRep_mul_avg_of_mem (d : ℕ) {s : G} (hs : s ∈ T) :
    tensorRep d s * avg T μ d = avg T μ d := by
  ext I J
  rw [tensorRep_mul_avg]
  exact integral_mul_left_eq_self (μ := μ) (fun t : T => tensorRep d (t : G) I J) ⟨s, hs⟩

/-- If `k` fixes the vectors fixed by `T`, the averages of a polynomial function over `T` and over the
coset `k T` agree. -/
theorem integral_translate {k : G}
    (H : ∀ d (v : (Fin d → Base n) → ℂ), (∀ t ∈ T, tensorRep d t *ᵥ v = v) →
      tensorRep d k *ᵥ v = v) {f : G → ℝ} (hf : f ∈ polyFun G) :
    ∫ t : T, f (k * (t : G)) ∂μ = ∫ t : T, f t ∂μ := by
  have hk (d : ℕ) : tensorRep d k * avg T μ d = avg T μ d := by
    ext I J
    refine congrFun (H d (fun L => avg T μ d L J) fun t ht => ?_) I
    ext L
    exact congrFun (congrFun (tensorRep_mul_avg_of_mem T μ d ht) L) J
  have hpoly (d : ℕ) (F : G → ℂ) (hF : F ∈ coefSpace G ^ d) :
      Continuous F ∧ ∫ t : T, F (k * (t : G)) ∂μ = ∫ t : T, F t ∂μ := by
    rw [coefSpace_pow] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨⟨I, J⟩, rfl⟩ := hF
      refine ⟨continuous_of_mem_polyFunK (tensorRep_entry d I J), ?_⟩
      rw [← tensorRep_mul_avg, hk]
      rfl
    | zero => exact ⟨continuous_const, by simp⟩
    | add F F' _ _ h1 h2 =>
      refine ⟨h1.1.add h2.1, ?_⟩
      simp only [Pi.add_apply]
      rw [integral_add, integral_add, h1.2, h2.2]
      · exact integrable_restrict T μ h1.1
      · exact integrable_restrict T μ h2.1
      · exact integrable_restrict T μ (h1.1.comp (continuous_const_mul k))
      · exact integrable_restrict T μ (h2.1.comp (continuous_const_mul k))
    | smul c F _ h1 =>
      refine ⟨h1.1.const_smul c, ?_⟩
      simp only [Pi.smul_apply, integral_smul, h1.2]
  obtain ⟨d, hd⟩ := exists_mem_coefSpace_pow hf
  have h1 := (hpoly d _ hd).2
  rw [integral_complex_ofReal, integral_complex_ofReal] at h1
  exact_mod_cast h1

end Average

/-- The polynomial functions as a subalgebra of the continuous functions. -/
def polyCont (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Subalgebra ℝ C(G, ℝ) :=
  (polyFun G).comap (ContinuousMap.coeFnAlgHom ℝ)

theorem polyCont_separates : (polyCont G).SeparatesPoints := by
  intro x y hxy
  by_contra hne
  apply hxy
  have h1 (s : Fin n × Fin n × Bool) : matCoords (toMat x) s = matCoords (toMat y) s := by
    by_contra h2
    exact hne ⟨_, ⟨⟨_, (continuous_matCoords s).comp continuous_toMat⟩, coord_mem_polyFun s, rfl⟩, h2⟩
  refine Subtype.ext (Subtype.ext ?_)
  ext i j
  exact Complex.ext (h1 (i, j, false)) (h1 (i, j, true))

/-- A closed subgroup contains every element that fixes all its fixed vectors in the tensor powers. -/
theorem mem_of_fixes [CompactSpace G] (T : Subgroup G) (hT : IsClosed (T : Set G)) {k : G}
    (H : ∀ d (v : (Fin d → Base n) → ℂ), (∀ t ∈ T, tensorRep d t *ᵥ v = v) →
      tensorRep d k *ᵥ v = v) : k ∈ T := by
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isCompact
  let _ : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  let μ : Measure T := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts T))⟩
  by_contra hk
  have hd : Disjoint (T : Set G) ((fun x => k⁻¹ * x) ⁻¹' (T : Set G)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hk
    have h1 : k⁻¹ * x ∈ T := hx'
    simpa using T.mul_mem hx (T.inv_mem h1)
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed hT
    (hT.preimage (continuous_const_mul k⁻¹)) hd
  obtain ⟨⟨p, hp⟩, hlt⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (polyCont G) polyCont_separates g (1 / 4) (by norm_num)
  have hnear (x : G) : |p x - g x| ≤ 1 / 4 :=
    ((p - g).norm_coe_le_norm x).trans hlt.le
  have hint : ∫ t : T, p (k * (t : G)) ∂μ = ∫ t : T, p t ∂μ := integral_translate T μ H hp
  have h1 : ∫ t : T, p t ∂μ ≤ ∫ _ : T, (1 / 4 : ℝ) ∂μ := by
    refine integral_mono (integrable_restrict T μ p.continuous) (integrable_const _) fun t => ?_
    have h2 := (abs_le.mp (hnear t)).2
    have h4 : g (t : G) = 0 := hg0 t.2
    rwa [h4, sub_zero] at h2
  have h3 : ∫ _ : T, (3 / 4 : ℝ) ∂μ ≤ ∫ t : T, p (k * (t : G)) ∂μ := by
    have hi : Integrable (fun t : T => p (k * (t : G))) μ :=
      integrable_restrict T μ (f := fun x => p (k * x))
        (p.continuous.comp (continuous_const_mul k))
    refine integral_mono (integrable_const _) hi fun t => ?_
    have h2 := (abs_le.mp (hnear (k * (t : G)))).1
    have hmem : k * (t : G) ∈ (fun x => k⁻¹ * x) ⁻¹' (T : Set G) := by
      rw [mem_preimage, inv_mul_cancel_left]
      exact t.2
    have h4 : g (k * (t : G)) = 1 := hg1 hmem
    rw [h4] at h2
    change (3 / 4 : ℝ) ≤ p (k * (t : G))
    linarith
  simp only [integral_const, probReal_univ, one_smul] at h1 h3
  linarith

/-- The elements fixing a vector of a tensor power. -/
def fixer (d : ℕ) (v : (Fin d → Base n) → ℂ) : Subgroup G where
  carrier := {t | tensorRep d t *ᵥ v = v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ← mulVec_mulVec, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [mulVec_mulVec, ← map_mul]
    simp

theorem mem_fixer {d : ℕ} {v : (Fin d → Base n) → ℂ} {t : G} :
    t ∈ fixer d v ↔ tensorRep d t *ᵥ v = v := Iff.rfl

theorem isClosed_fixer (d : ℕ) (v : (Fin d → Base n) → ℂ) : IsClosed ((fixer d v : Subgroup G) : Set G) :=
  isClosed_eq ((continuous_tensorRep d).matrix_mulVec continuous_const) continuous_const

/-- An element that fixes all vectors fixed by `h` lies in the closure of the powers of `h`. -/
theorem mem_closure_zpowers [CompactSpace G] {h k : G}
    (H : ∀ d (v : (Fin d → Base n) → ℂ), tensorRep d h *ᵥ v = v → tensorRep d k *ᵥ v = v) :
    k ∈ closure (Subgroup.zpowers h : Set G) := by
  have h1 := mem_of_fixes (Subgroup.zpowers h).topologicalClosure
    (Subgroup.isClosed_topologicalClosure _) (k := k) fun d v hv =>
      H d v (hv h (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers h)))
  simpa [← SetLike.mem_coe] using h1

end GoldmanDenseOrbits.GeneralPosition
