-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Chart.Structure

/-!
# The smooth structure of the top stratum

`chartFacts`: the top stratum is open, it is covered by charts with open image, the dimension of the
cohomology is constant on it, and null sets of the symplectic volume pull back to null sets near a
submersive parameter. The last point uses that `ω` is nondegenerate on the top stratum, a cited result.
-/

@[expose] public noncomputable section

open Filter Set MeasureTheory
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits

namespace Chart

variable {n g d m : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Openness and dimensions -/

/-- The top stratum is open. -/
theorem isOpen_topStratum (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) : IsOpen (topStratum (g := g) G) := by
  rw [← CharSpace.isQuotientMap_mk.isOpen_preimage, isOpen_iff_mem_nhds]
  intro ρ hρ
  obtain ⟨φ, c, N, r, H, hN, -⟩ := exists_localChart hL hG (mk_mem_topStratum.mp hρ) rfl
  filter_upwards [H.isOpen.mem_nhds hN] with σ hσ
  exact mk_mem_topStratum.mpr (H.isTop σ hσ)

/-- The dimension of the cohomology is constant on the top stratum. -/
theorem finrank_H1_eq (hL : LieFacts G) {ρ σ : Rep g G} (hρ : IsTop ρ.val) (hσ : IsTop σ.val) :
    Module.finrank ℝ (H1 ρ) = Module.finrank ℝ (H1 σ) := by
  have h1 := finrank_H1 hL (hρ.isInfTop hL)
  have h2 := finrank_H1 hL (hσ.isInfTop hL)
  omega

/-- Independent vectors in the right number span. -/
theorem top_le_span_of_card {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {v : Fin d → V} (hv : LinearIndependent ℝ v) (hd : d = Module.finrank ℝ V) :
    ⊤ ≤ Submodule.span ℝ (range v) := by
  refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
  rw [finrank_span_eq_card hv, Fintype.card_fin, hd]

/-- Local coordinates give a chart. -/
theorem IsLocalChart.isChart (hL : LieFacts G) {φ : (Fin d → ℝ) → Rep g G}
    {c : (Gen g → Mat n) → (Fin d → ℝ)} {N : Set (Rep g G)} {r : ℝ} (H : IsLocalChart φ c N r)
    {ρ₀ : Rep g G} (hρ₀ : ρ₀ ∈ N) (hd : d = Module.finrank ℝ (H1 ρ₀)) :
    IsChart φ (Metric.ball 0 r) where
  isOpen := Metric.isOpen_ball
  analytic := H.family.2
  injOn := H.injOn
  mem_top t ht := mk_mem_topStratum.mpr (H.isTop _ (H.mem t ht))
  basis t ht := by
    have hli : LinearIndependent ℝ fun i => (B1 (φ t)).mkQ
        (⟨tangentCocycle φ t i, tangent_mem hL H.family ht i⟩ : Z1 (φ t)) := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have h1 : ∑ i, a i • (⟨tangentCocycle φ t i, tangent_mem hL H.family ht i⟩ : Z1 (φ t)) ∈
          B1 (φ t) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
        simpa only [map_smul] using ha
      obtain ⟨X, hX, h2⟩ := h1
      have h3 : ∀ x, (0 : SurfaceGroup g → Mat n) x =
          ∑ i, a i • tangentCocycle φ t i x + (Ad ((φ t).ev x) (-X) - -X) := by
        intro x
        have h4 : ∑ i, a i • tangentCocycle φ t i x = Ad ((φ t).ev x) X - X := by
          rw [← h2 x]
          simp [Finset.sum_apply]
        rw [h4, map_neg, Pi.zero_apply]; abel
      have h5 := H.coord_sum hL (H.mem t ht) a (fun i => tangentCocycle φ t i)
        (Submodule.neg_mem _ hX) h3
      have h6 : (fun s => (0 : SurfaceGroup g → Mat n) (PresentedGroup.of s) * toMat ((φ t).val s)) =
          0 := by funext s; simp
      rw [h6, map_zero] at h5
      simp only [H.fderiv_tangent ht] at h5
      have h7 := congrFun h5 i
      simpa [Finset.sum_apply, Pi.single_apply] using h7.symm
    refine ⟨fun i => ⟨tangentCocycle φ t i, tangent_mem hL H.family ht i⟩, fun i => rfl, hli, ?_⟩
    have : FiniteDimensional ℝ (Z1 (φ t)) := finiteDimensional_Z1 hL _
    exact top_le_span_of_card hli
      (hd.trans (finrank_H1_eq hL (H.isTop _ hρ₀) (H.isTop _ (H.mem t ht))))

/-- The image of local coordinates is open. -/
theorem IsLocalChart.isOpen_image {φ : (Fin d → ℝ) → Rep g G}
    {c : (Gen g → Mat n) → (Fin d → ℝ)} {N : Set (Rep g G)} {r : ℝ} (H : IsLocalChart φ c N r) :
    IsOpen ((fun t => CharSpace.mk (φ t)) '' Metric.ball 0 r) := by
  have h1 : (fun t => CharSpace.mk (φ t)) '' Metric.ball 0 r = CharSpace.mk '' N := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨φ t, H.mem t ht, rfl⟩
    · rintro _ ⟨ρ, hρ, rfl⟩
      obtain ⟨h, hh⟩ := H.conj ρ hρ
      refine ⟨_, H.coord_mem ρ hρ, ?_⟩
      change CharSpace.mk (φ _) = _
      rw [← CharSpace.mk_smul h, ← hh]
  rw [h1]
  have h2 : IsOpenMap (CharSpace.mk : Rep g G → CharSpace g G) :=
    isOpenMap_quotient_mk'_mul (Γ := G) (T := Rep g G)
  exact h2 N H.isOpen

/-! ### The form in a chart -/

section Omega

variable {ρ : Rep g G}

/-- `ω` as a bilinear form. -/
def omegaForm (ρ : Rep g G) : LinearMap.BilinForm ℝ (SurfaceGroup g → Mat n) :=
  LinearMap.mk₂ ℝ (omega ρ)
    (fun u u' v => by
      simp only [omega, Pi.add_apply, ip_add_left, Finset.sum_add_distrib]; ring)
    (fun r u v => by
      simp only [omega, Pi.smul_apply, ip_smul_left, ← Finset.mul_sum, smul_eq_mul]; ring)
    (fun u v v' => by
      simp only [omega, Pi.add_apply, map_add, ip_add_right, Finset.sum_add_distrib]; ring)
    (fun r u v => by
      simp only [omega, Pi.smul_apply, map_smul, ip_smul_right, ← Finset.mul_sum, smul_eq_mul]; ring)

@[simp] theorem omegaForm_apply (u v : SurfaceGroup g → Mat n) : omegaForm ρ u v = omega ρ u v := rfl

/-- The Gram determinant of `ω` on a basis of the cohomology is not zero. -/
theorem det_omega_ne_zero [NeZero g] (hO : OmegaFacts ρ)
    (hnd : ∀ u : Z1 ρ, (∀ v : Z1 ρ, omega ρ u.1 v.1 = 0) → u ∈ B1 ρ) {z : Fin d → Z1 ρ}
    (hli : LinearIndependent ℝ fun i => (B1 ρ).mkQ (z i))
    (hsp : ⊤ ≤ Submodule.span ℝ (range fun i => (B1 ρ).mkQ (z i))) :
    (Matrix.of fun i j => omega ρ (z i).1 (z j).1).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let u : Z1 ρ := ∑ i, a i • z i
  have hu : ∀ w, omega ρ u.1 w = ∑ i, a i * omega ρ (z i).1 w := by
    intro w
    have h2 : u.1 = ∑ i, a i • (z i).1 := by simp [u]
    rw [← omegaForm_apply, h2, map_sum, LinearMap.sum_apply]
    simp [map_smul]
  have h2 : ∀ j, omega ρ u.1 (z j).1 = 0 := by
    intro j
    rw [hu]
    exact congrFun h1 j
  have h3 : u ∈ B1 ρ := by
    refine hnd u fun v => ?_
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (hsp (Submodule.mem_top (x := (B1 ρ).mkQ v)))
    have h4 : v - ∑ i, b i • z i ∈ B1 ρ := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum, sub_eq_zero, ← hb]
      simp only [map_smul]
    have h5 : omega ρ u.1 (v - ∑ i, b i • z i : Z1 ρ).1 = 0 := by
      rw [hO.antisymm, hO.left _ h4, neg_zero]
    have h6 : (v - ∑ i, b i • z i : Z1 ρ).1 = v.1 - ∑ i, b i • (z i).1 := by
      simp
    rw [h6, ← omegaForm_apply, map_sub, map_sum, sub_eq_zero] at h5
    simp only [map_smul, omegaForm_apply, h2, smul_zero, Finset.sum_const_zero] at h5
    exact h5
  have h4 : ∑ i, a i • (B1 ρ).mkQ (z i) = 0 := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum] at h3
    simpa only [map_smul] using h3
  exact ha (funext fun i => Fintype.linearIndependent_iff.mp hli a h4 i)

theorem continuous_re_trace : Continuous fun A : Mat n => (Matrix.trace A).re :=
  Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)

theorem continuousOn_ip {X : Type*} [TopologicalSpace X] {f k : X → Mat n} {s : Set X}
    (hf : ContinuousOn f s) (hk : ContinuousOn k s) : ContinuousOn (fun x => ip (f x) (k x)) s := by
  have h1 : ContinuousOn (fun x => f x * star (k x)) s :=
    hf.mul (continuous_star.comp_continuousOn hk)
  exact continuous_re_trace.comp_continuousOn h1

/-- The adjoint action is continuous along a continuous family. -/
theorem continuousOn_Ad {X : Type*} [TopologicalSpace X] {a : X → G} {k : X → Mat n} {s : Set X}
    (ha : ContinuousOn (fun x => toMat (a x)) s) (hk : ContinuousOn k s) :
    ContinuousOn (fun x => Ad (a x) (k x)) s :=
  (ha.mul hk).mul (continuous_star.comp_continuousOn ha)

/-- The form `ω` on tangent cocycles is continuous along an analytic family. -/
theorem continuousOn_omega {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) (i j : Fin m) :
    ContinuousOn (fun t => omega (φ t) (tangentCocycle φ t i) (tangentCocycle φ t j)) U := by
  have hterm : ∀ x y z : SurfaceGroup g, ContinuousOn
      (fun t => ip (tangentCocycle φ t i x) (Ad ((φ t).ev y) (tangentCocycle φ t j z))) U := by
    intro x y z
    have h1 : ContinuousOn (fun t => toMat ((φ t).ev y)) U := fun t ht =>
      (h.analyticAt_ev ht y).continuousAt.continuousWithinAt
    exact continuousOn_ip (f := fun t => tangentCocycle φ t i x)
      (k := fun t => Ad ((φ t).ev y) (tangentCocycle φ t j z)) (continuousOn_tangentCocycle h i x)
      (continuousOn_Ad (a := fun t => (φ t).ev y) (k := fun t => tangentCocycle φ t j z) h1
        (continuousOn_tangentCocycle h j z))
  simp only [omega]
  refine ContinuousOn.sub ?_ ?_
  · exact continuousOn_finsetSum _ fun k _ => hterm ((relatorLetters g).take k).prod
      ((relatorLetters g).take k).prod ((relatorLetters g).get k)
  · exact continuousOn_finsetSum _ fun s _ => hterm (PresentedGroup.of s) (PresentedGroup.of s)
      (PresentedGroup.of s)⁻¹

/-- The symplectic density is continuous on a chart. -/
theorem continuousOn_density {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)}
    (h : IsAnalyticFamily φ U) : ContinuousOn (symplecticDensity φ) U := by
  have h1 : ContinuousOn (fun t => Matrix.of fun i j =>
      omega (φ t) (tangentCocycle φ t i) (tangentCocycle φ t j)) U :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_omega h i j
  have h2 : ContinuousOn (fun t => (Matrix.of fun i j =>
      omega (φ t) (tangentCocycle φ t i) (tangentCocycle φ t j)).det) U :=
    (Continuous.matrix_det continuous_id).comp_continuousOn h1
  exact ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn h2.abs)

end Omega

/-! ### Null sets -/

/-- Null sets of the symplectic volume are null in every chart. -/
theorem _root_.GoldmanDenseOrbits.IsChart.null [NeZero g] (hO : OmegaStmt g G) (hnd : NondegenerateFact g G)
    {ν : Measure (CharSpace g G)} (hν : IsSymplecticVolume ν) {φ : (Fin d → ℝ) → Rep g G}
    {U : Set (Fin d → ℝ)} (hφ : IsChart φ U) {Z : Set (CharSpace g G)} (hZ : ν Z = 0) :
    volume (U ∩ {t | CharSpace.mk (φ t) ∈ Z}) = 0 := by
  have hfam : IsAnalyticFamily φ U := ⟨hφ.isOpen, hφ.analytic⟩
  have hU : MeasurableSet U := hφ.isOpen.measurableSet
  have hcont : ContinuousOn (fun t => CharSpace.mk (φ t)) U := by
    refine CharSpace.continuous_mk.comp_continuousOn fun t ht => ?_
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Rep.isEmbedding_val.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
    intro s
    rw [isInducing_toMat.tendsto_nhds_iff]
    exact (hfam.analyticAt ht s).continuousAt.tendsto
  have hdens : AEMeasurable (symplecticDensity φ) (volume.restrict U) :=
    (continuousOn_density hfam).aemeasurable hU
  have hmeas : AEMeasurable (fun t => CharSpace.mk (φ t))
      ((volume.restrict U).withDensity (symplecticDensity φ)) :=
    (hcont.aemeasurable hU).mono_ac (withDensity_absolutelyContinuous _ _)
  have hpos : ∀ t ∈ U, symplecticDensity φ t ≠ 0 := by
    intro t ht
    obtain ⟨z, hz, hli, hsp⟩ := hφ.basis t ht
    have h1 := det_omega_ne_zero (hO (φ t)) (hnd (φ t) (hφ.mem_top t ht)) hli hsp
    simp only [hz] at h1
    rw [symplecticDensity]
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr h1))).ne'
  -- a measurable null set containing the given one
  let Z' := toMeasurable ν Z
  have h1 : ((volume.restrict U).withDensity (symplecticDensity φ)).map
      (fun t => CharSpace.mk (φ t)) Z' = 0 := by
    rw [← hν.2 d φ U hφ]
    exact nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans (by rw [measure_toMeasurable, hZ]))
  rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_toMeasurable _ _),
    withDensity_apply_eq_zero' hdens, Measure.restrict_apply' hU] at h1
  refine measure_mono_null ?_ h1
  rintro t ⟨ht, htZ⟩
  exact ⟨⟨hpos t ht, subset_toMeasurable ν Z htZ⟩, ht⟩

/-- Near a submersive parameter, null sets of the symplectic volume pull back to null sets. -/
theorem null_of_submersive [NeZero g] (hL : LieFacts G) (hO : OmegaStmt g G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (hnd : NondegenerateFact g G)
    {ν : Measure (CharSpace g G)} (hν : IsSymplecticVolume ν) {ψ : (Fin m → ℝ) → Rep g G}
    {U : Set (Fin m → ℝ)} (hψ : IsAnalyticFamily ψ U) {t : Fin m → ℝ} (ht : t ∈ U)
    (htop : CharSpace.mk (ψ t) ∈ topStratum G) (hsub : IsSubmersiveAt ψ t) :
    ∃ U' ∈ 𝓝 t, ∀ Z, ν Z = 0 → volume (U' ∩ {s | CharSpace.mk (ψ s) ∈ Z}) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℝ (H1 (ψ t)) := ⟨_, rfl⟩
  obtain ⟨φ, c, N, r, H, hN, hφ0⟩ := exists_localChart hL hG (mk_mem_topStratum.mp htop) hd
  have h0 := Metric.mem_ball_self (x := (0 : Fin d → ℝ)) H.pos
  obtain ⟨D, hD, hDi⟩ := H.hasFDerivAt_coord hψ ht hN
  have hDsum : ∀ a : Fin m → ℝ, D a = ∑ i, a i • fderiv ℝ c (matTup (ψ t).val)
      (fun s => tangentCocycle ψ t i (PresentedGroup.of s) * toMat ((ψ t).val s)) := by
    intro a
    have h1 : a = ∑ i, a i • (Pi.single i 1 : Fin m → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h1]
    rw [map_sum]
    simp only [map_smul, hDi]
  -- the coordinates of the family are a submersion
  have hsurj : Function.Surjective D := by
    intro y
    have hmem : (fun x => ∑ i, y i • tangentCocycle φ 0 i x) ∈ Z1 (ψ t) := by
      rw [← hφ0]
      have h1 := Submodule.sum_mem (Z1 (φ 0)) fun i (_ : i ∈ Finset.univ) =>
        Submodule.smul_mem _ (y i) (tangent_mem hL H.family h0 i)
      have h2 : ∑ i, y i • tangentCocycle φ 0 i = fun x => ∑ i, y i • tangentCocycle φ 0 i x := by
        funext x; simp [Finset.sum_apply]
      rwa [h2] at h1
    obtain ⟨a, b, ⟨X, hX, hb⟩, h1⟩ := hsub ⟨_, hmem⟩
    refine ⟨a, ?_⟩
    have h2 := H.coord_sum hL hN a (fun i => tangentCocycle ψ t i) hX
      (u := fun x => ∑ i, y i • tangentCocycle φ 0 i x) fun x => by rw [← hb]; exact h1 x
    have h3 := H.coord_sum hL (H.mem 0 h0) y (fun i => tangentCocycle φ 0 i) (Submodule.zero_mem _)
      (u := fun x => ∑ i, y i • tangentCocycle φ 0 i x) fun x => by simp
    simp only [H.fderiv_tangent h0] at h3
    rw [hφ0, h2] at h3
    rw [hDsum, h3]
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hσ : AnalyticAt ℝ (fun s => c (matTup (ψ s).val)) t :=
    AnalyticAt.comp (g := c) (f := fun s => matTup (ψ s).val) (H.analytic _ hN)
      (analyticAt_pi_iff.mpr fun s => hψ.analyticAt ht s)
  obtain ⟨U₁, hU₁, h1⟩ := null_preimage hσ hD hsurj
  have hcont : ContinuousAt ψ t := by
    rw [ContinuousAt, Rep.isEmbedding_val.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
    intro s
    rw [isInducing_toMat.tendsto_nhds_iff]
    exact (hψ.analyticAt ht s).continuousAt.tendsto
  refine ⟨U₁ ∩ ψ ⁻¹' N, inter_mem hU₁ (hcont.preimage_mem_nhds (H.isOpen.mem_nhds hN)), fun Z hZ => ?_⟩
  have h2 := (H.isChart hL hN hd).null hO hnd hν hZ
  refine measure_mono_null ?_ (h1 _ h2)
  rintro s ⟨⟨hs, hsN⟩, hsZ⟩
  obtain ⟨h, hh⟩ := H.conj _ hsN
  refine ⟨hs, H.coord_mem _ hsN, ?_⟩
  change CharSpace.mk (φ (c (matTup (ψ s).val))) ∈ Z
  rw [← CharSpace.mk_smul h, ← hh]
  exact hsZ

end Chart

open Chart

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The result -/

/-- **The smooth structure of the top stratum**, from the facts on the group and on cocycles, and from the
nondegeneracy of `ω`. -/
theorem chartFacts [NeZero g] (hL : LieFacts G) (hO : OmegaStmt g G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (hnd : NondegenerateFact g G) :
    ChartFacts g G where
  tangent_mem _ _ h _ ht i := Chart.tangent_mem hL h ht i
  isOpen_top := isOpen_topStratum hL hG
  exists_chart ρ hρ := by
    obtain ⟨φ, c, N, r, H, hN, hφ0⟩ := exists_localChart hL hG (mk_mem_topStratum.mp hρ) rfl
    exact ⟨_, φ, Metric.ball 0 r, 0, H.isChart hL hN rfl,
      ⟨⟨0, Metric.mem_ball_self H.pos⟩, (convex_ball _ _).isPreconnected⟩,
      Metric.mem_ball_self H.pos, hφ0, H.isOpen_image⟩
  null_of_submersive _ hν _ _ _ hψ _ ht htop hsub :=
    null_of_submersive hL hO hG hnd hν hψ ht htop hsub
  finrank_eq _ _ hρ hσ := finrank_H1_eq hL (mk_mem_topStratum.mp hρ) (mk_mem_topStratum.mp hσ)

end GoldmanDenseOrbits
