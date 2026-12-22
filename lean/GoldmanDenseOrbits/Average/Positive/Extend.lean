-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Family
public import GoldmanDenseOrbits.Average.Positive.CyclicFrame
public import GoldmanDenseOrbits.Average.Positive.Abelian

/-!
# Extending a family by twists and by conjugations

Let `Y` be a measurable set of characters such that from every character in `Y` the averages along all
curves stay in `Y` almost surely. An available family for `Y` can be extended by the twists in all
directions of the Lie algebras of the cyclic closures, and by conjugations. For a family of maximal rank
this gives display (18) of the paper, together with (17), at almost every parameter.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix MeasureTheory

namespace GoldmanDenseOrbits.Positive

variable {n g d l : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem isEmbedding_toMat : Topology.IsEmbedding (toMat : G → Mat n) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

instance : SecondCountableTopology (Mat n) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

/-! ### Null sets of twisting parameters -/

/-- From every character in `Y` the averages along all curves stay in `Y` almost surely. -/
def TwistInvariant [NeZero g] (Y : Set (CharSpace g G)) (m : mcg g → ℕ) : Prop :=
  ∀ ψ : mcg g, ∀ σ : Rep g G, CharSpace.mk σ ∈ Y →
    ∃ (C : Subgroup (Subgroup.centralizer {σ.ev (curve ψ)})) (θ : Measure C),
      ((fun z : Subgroup.centralizer {σ.ev (curve ψ)} => (z : G)) '' (C : Set _) =
        closure (Subgroup.zpowers (σ.ev (curve ψ) ^ m ψ) : Set G)) ∧
      IsProbabilityMeasure θ ∧ (∀ c : C, θ.map (c * ·) = θ) ∧
      ∀ᵐ z ∂θ, CharSpace.mk (twistBy ψ σ z.1) ∈ Y

/-- Almost every twist in the directions of the Lie algebra of the cyclic closure stays in `Y`. -/
theorem TwistInvariant.ae_exp [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    {Y : Set (CharSpace g G)} {m : mcg g → ℕ} (hY : TwistInvariant Y m) (ψ : mcg g) {σ : Rep g G}
    (hσ : CharSpace.mk σ ∈ Y) (R : (Fin l → ℝ) →ₗ[ℝ] Mat n)
    (hR : ∀ X, X ∈ Lz (σ.ev (curve ψ) ^ m ψ) ↔ ∃ s, R s = X) :
    ∀ᵐ s : Fin l → ℝ, ∀ z : Subgroup.centralizer {σ.ev (curve ψ)},
      toMat (z : G) = NormedSpace.exp (R s) → CharSpace.mk (twistBy ψ σ z) ∈ Y := by
  obtain ⟨C, θ, hC, hθ, hinv, hae⟩ := hY ψ σ hσ
  have hcpt : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let j : C → G := fun c => ((c : Subgroup.centralizer {σ.ev (curve ψ)}) : G)
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hjr : range j = closure (Subgroup.zpowers (σ.ev (curve ψ) ^ m ψ) : Set G) := by
    rw [← hC]
    ext k
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, c.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩
  have hjc : Topology.IsClosedEmbedding j := ⟨hj, by rw [hjr]; exact isClosed_closure⟩
  have hCc : CompactSpace C := hjc.compactSpace
  have hCs : SecondCountableTopology C := (isEmbedding_toMat.comp hj).secondCountableTopology
  have hf : ∀ s, ∃ c : C, toMat (j c) = NormedSpace.exp (R s) := by
    intro s
    obtain ⟨k, hk, hk'⟩ := (hR (R s)).mpr ⟨s, rfl⟩ 1
    rw [← hjr] at hk
    obtain ⟨c, rfl⟩ := hk
    exact ⟨c, by rw [hk', one_smul]⟩
  choose f hf using hf
  have hinj : ∀ c c' : C, toMat (j c) = toMat (j c') → c = c' := fun c c' h =>
    hj.injective (toMat_injective h)
  have hfc : Continuous f := by
    rw [(isEmbedding_toMat.comp hj).continuous_iff]
    have h1 : (toMat ∘ j) ∘ f = fun s => NormedSpace.exp (R s) := funext hf
    rw [h1]
    exact continuous_exp_mat.comp (LinearMap.continuous_of_finiteDimensional R)
  have hadd : ∀ s t, f (s + t) = f s * f t := by
    intro s t
    refine hinj _ _ ?_
    have h1 : toMat (j (f s * f t)) = toMat (j (f s)) * toMat (j (f t)) := rfl
    rw [h1, hf, hf, hf, map_add, Matrix.exp_add_of_commute]
    have h2 : R s ∈ Lz (σ.ev (curve ψ) ^ m ψ) := (hR _).mpr ⟨s, rfl⟩
    have h3 : R t ∈ Lz (σ.ev (curve ψ) ^ m ψ) := (hR _).mpr ⟨t, rfl⟩
    exact comm_of_mem_Lz (comm_of_mem_Lz rfl h2).symm h3
  have hrange : range f ∈ 𝓝 (1 : C) := by
    obtain ⟨V, hV, hVX⟩ := exists_exp_nhds hG (σ.ev (curve ψ) ^ m ψ)
    have h1 : j ⁻¹' V ∈ 𝓝 (1 : C) := hj.continuous.continuousAt.preimage_mem_nhds hV
    refine mem_of_superset h1 fun c hc => ?_
    obtain ⟨X, hX, hX'⟩ := hVX (j c) hc (by rw [← hjr]; exact ⟨c, rfl⟩)
    obtain ⟨s, rfl⟩ := (hR X).mp hX
    exact ⟨s, hinj _ _ (by rw [hf, hX'])⟩
  filter_upwards [ae_comp_of_haar θ hinv f hfc hadd hrange hae] with s hs z hz
  have h1 : z = ((f s : C) : Subgroup.centralizer {σ.ev (curve ψ)}) :=
    Subtype.ext (toMat_injective (hz.trans (hf s).symm))
  rw [h1]; exact hs

/-! ### Analytic families in more parameters -/

/-- The projection to the first parameters as a linear map. -/
def fstL (d l : ℕ) : (Fin (d + l) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := fstP
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem AnMat.comp_fst {κ ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {U : Set (Fin d → ℝ)}
    {M : (Fin d → ℝ) → Matrix κ ι 𝕜} (h : AnMat U M) :
    AnMat {r : Fin (d + l) → ℝ | fstP r ∈ U} fun r => M (fstP r) := fun i j r hr =>
  (h i j _ hr).comp ((fstL d l).toContinuousLinearMap.analyticAt r)

theorem isOpen_cylinder {U : Set (Fin d → ℝ)} (hU : IsOpen U) :
    IsOpen {r : Fin (d + l) → ℝ | fstP r ∈ U} := hU.preimage continuous_fstP

theorem continuousOn_family {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)}
    (h : ∀ s, AnMat U fun t => toMat ((φ t).val s)) : ContinuousOn φ U := by
  rw [continuousOn_iff_continuous_domRestrict, Rep.continuous_iff]
  intro s
  rw [isEmbedding_toMat.continuous_iff]
  refine continuous_matrix fun i j => ?_
  exact continuousOn_iff_continuous_domRestrict.mp (h s i j).continuousOn

theorem measurableSet_inter_preimage' {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {f : X → Z} {O : Set X}
    (hO : MeasurableSet O) (hf : ContinuousOn f O) {T : Set Z} (hT : MeasurableSet T) :
    MeasurableSet (O ∩ f ⁻¹' T) := by
  have h1 : O ∩ f ⁻¹' T = Subtype.val '' (O.domRestrict f ⁻¹' T) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
    · rintro ⟨⟨y, hy⟩, h2, rfl⟩; exact ⟨hy, h2⟩
  rw [h1]
  exact (MeasurableEmbedding.subtype_coe hO).measurableSet_image.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).measurable hT)

/-- A general extension of an available family by further parameters. -/
theorem Avail.extend {Y : Set (CharSpace g G)} (hYm : MeasurableSet Y) {ρ : Rep g G}
    {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : Avail Y ρ d φ U)
    {φ' : (Fin (d + l) → ℝ) → Rep g G}
    (han : ∀ s, AnMat {r : Fin (d + l) → ℝ | fstP r ∈ U} fun r => toMat ((φ' r).val s))
    (h0 : ∀ t ∈ U, φ' (Fin.append t 0) = φ t)
    (hae : ∀ᵐ t ∂volume.restrict U, ∀ᵐ s : Fin l → ℝ, CharSpace.mk (φ' (Fin.append t s)) ∈ Y) :
    Avail Y ρ (d + l) φ' {r : Fin (d + l) → ℝ | fstP r ∈ U} := by
  have hopen := isOpen_cylinder (l := l) h.analytic.1
  refine ⟨⟨hopen, han⟩, ?_, ?_, ?_, ?_⟩
  · exact h.convex.is_linear_preimage (fstL d l).isLinear
  · exact h.zero_mem
  · rw [← append_zero_zero, h0 _ h.zero_mem, h.base]
  · refine ae_split ?_ h.analytic.1.measurableSet hae
    have hc : ContinuousOn (fun r => CharSpace.mk (φ' r)) {r : Fin (d + l) → ℝ | fstP r ∈ U} :=
      CharSpace.continuous_mk.comp_continuousOn (continuousOn_family han)
    exact measurableSet_inter_preimage' hopen.measurableSet hc hYm.compl

/-! ### Conjugations -/

/-- **Coboundaries are tangent** to a family of maximal rank at almost every parameter. -/
theorem MaxAvail.coboundary (hL : LieFacts G) {Y : Set (CharSpace g G)} (hYm : MeasurableSet Y)
    {ρ : Rep g G} {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} {r : ℕ}
    (h : MaxAvail Y ρ d φ U r) :
    ∀ᵐ t ∂volume.restrict U, ∀ X ∈ lieAlg G,
      (fun s : Gen g => Ad ((φ t).ev (PresentedGroup.of s)) X - X) ∈ tanE φ t := by
  let b := Module.finBasis ℝ (lieAlg G)
  let R : (Fin (Module.finrank ℝ (lieAlg G)) → ℝ) →ₗ[ℝ] Mat n :=
    (lieAlg G).subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hRmem : ∀ s, R s ∈ lieAlg G := fun s => (b.equivFun.symm s).2
  have hRsurj : ∀ X ∈ lieAlg G, ∃ s, R s = X := fun X hX =>
    ⟨b.equivFun ⟨X, hX⟩, by simp [R]⟩
  have hex : ∀ s, ∃ k : G, toMat k = NormedSpace.exp (R s) := fun s => by
    obtain ⟨k, hk⟩ := (hL.mem_iff _).mp (hRmem s) 1
    exact ⟨k, by rw [hk, one_smul]⟩
  choose k hk using hex
  have hk0 : k 0 = 1 := toMat_injective (by rw [hk, map_zero, NormedSpace.exp_zero, toMat_one])
  let φ' : (Fin (d + Module.finrank ℝ (lieAlg G)) → ℝ) → Rep g G := fun r => k (sndP r) • φ (fstP r)
  have hφ' : ∀ t s, φ' (Fin.append t s) = k s • φ t := fun t s => by simp [φ']
  have h' : Avail Y ρ (d + Module.finrank ℝ (lieAlg G)) φ' {r | fstP r ∈ U} := by
    refine h.toAvail.extend hYm (fun s => ?_) (fun t _ => ?_) ?_
    · have h1 : ∀ r, toMat ((φ' r).val s) = NormedSpace.exp (R (sndP r)) * toMat ((φ (fstP r)).val s) *
          (NormedSpace.exp (R (sndP r)))ᴴ := by
        intro r
        simp only [φ', Rep.conj_apply, toMat_mul, hk, toMat_inv]
        rfl
      simp only [h1]
      have h2 : AnMat {r : Fin (d + Module.finrank ℝ (lieAlg G)) → ℝ | fstP r ∈ U}
          fun r => R (sndP r) := by
        intro i j t _
        let Λ : (Fin (d + Module.finrank ℝ (lieAlg G)) → ℝ) →ₗ[ℝ] ℂ :=
          { toFun := fun r => R (sndP r) i j
            map_add' := fun r r' => by
              have h3 : sndP (r + r') = sndP r + sndP r' := rfl
              rw [h3, map_add]; rfl
            map_smul' := fun c r => by
              have h3 : sndP (c • r) = c • sndP r := rfl
              rw [h3, map_smul]; rfl }
        exact Λ.toContinuousLinearMap.analyticAt t
      have h3 : AnMat U fun t => toMat ((φ t).val s) := h.analytic.2 s
      exact (h2.exp.mul h3.comp_fst).mul h2.exp.star
    · rw [hφ', hk0, one_smul]
    · filter_upwards [h.ae_mem] with t ht
      refine ae_of_all _ fun s => ?_
      rw [hφ', CharSpace.mk_smul]; exact ht
  filter_upwards [h.extension h' (fun t ht => by simpa using ht) fun t _ => by rw [hφ', hk0, one_smul]]
    with t ht X hX
  obtain ⟨s, hs⟩ := hRsurj (-X) (Submodule.neg_mem _ hX)
  refine ht s (fun x => Ad ((φ t).ev x) X - X) fun x => ?_
  have h1 := ((HD.exp (-X)).mul_const (toMat ((φ t).ev x))).mul (HD.exp (-X)).star
  have h2 := h1.mul_const (star (toMat ((φ t).ev x)))
  have h3 : ∀ c : ℝ, NormedSpace.exp (c • -X) * toMat ((φ t).ev x) * (NormedSpace.exp (c • -X))ᴴ *
      star (toMat ((φ t).ev x)) = toMat ((φ' (Fin.append t (c • s))).ev x) *
        star (toMat ((φ t).ev x)) := by
    intro c
    rw [hφ', ev_smul, toMat_mul, toMat_mul, hk, map_smul, hs, toMat_inv, hk, map_smul, hs]
    rfl
  have h4 := h2.congr (Eventually.of_forall h3)
  have hskew := skew_of_mem_lieAlg hL hX
  convert h4 using 1
  rw [zero_smul, NormedSpace.exp_zero, conjTranspose_neg, hskew, neg_neg, conjTranspose_one, mul_one,
    one_mul, add_mul, mul_assoc, toMat_mul_star, mul_one, Ad_apply]
  abel

/-! ### Twists -/

/-- The orthogonal complement of the fixed vectors in the Lie algebra is the image of `Ad h - 1`. -/
theorem exists_fix_decomp (hL : LieFacts G) (h : G) {X : Mat n} (hX : X ∈ lieAlg G) :
    ∃ R : Mat n, X = orthProj (fixAlg h) X + (Ad h R - R) := by
  let I : Submodule ℝ (Mat n) := (lieAlg G).map (Ad h - 1)
  obtain ⟨R, hR, hR'⟩ := orthProj_mem I X
  have hR'' : Ad h R - R = orthProj I X := hR'
  have hIle : ∀ Y ∈ I, Y ∈ lieAlg G := by
    rintro _ ⟨Y, hY, rfl⟩
    exact Submodule.sub_mem _ (hL.ad_mem h Y hY) hY
  have hD : X - orthProj I X ∈ fixAlg h := by
    have hDmem : X - orthProj I X ∈ lieAlg G := Submodule.sub_mem _ hX (hIle _ (orthProj_mem I X))
    refine mem_fixAlg.mpr ⟨hDmem, ?_⟩
    set D := X - orthProj I X with hDdef
    have h1 : ∀ Y ∈ lieAlg G, ip (Ad h⁻¹ D - D) Y = 0 := by
      intro Y hY
      have h2 : ip D (Ad h Y - Y) = 0 := ip_sub_orthProj I X ⟨Y, hY, rfl⟩
      rw [ip_sub_left, ip_Ad_left, inv_inv, ← ip_sub_right]
      exact h2
    have h3 : Ad h⁻¹ D - D = 0 := ip_self_eq_zero.mp
      (h1 _ (Submodule.sub_mem _ (hL.ad_mem _ _ hDmem) hDmem))
    have h4 := congrArg (Ad h) (sub_eq_zero.mp h3)
    rw [Ad_inv_Ad] at h4
    exact h4.symm
  have hP : orthProj (fixAlg h) X = X - orthProj I X := by
    refine orthProj_unique hD fun Y hY => ?_
    rw [sub_sub_cancel, ← hR'', ip_sub_left, ip_Ad_left]
    have h5 := (mem_fixAlg.mp hY).2
    have h6 : Ad h⁻¹ Y = Y := by
      conv_lhs => rw [← h5]
      rw [← Ad_mul, inv_mul_cancel, Ad_one]
    rw [h6, sub_self]
  exact ⟨R, by rw [hP, hR'', sub_add_cancel]⟩

/-- The value of a cocycle on a power. -/
theorem cocycle_pow {σ : Rep g G} {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (c : SurfaceGroup g)
    {P R : Mat n} (hP : Ad (σ.ev c) P = P) (h : u c = P + (Ad (σ.ev c) R - R)) (m : ℕ) :
    u (c ^ m) = (m : ℝ) • P + (Ad (σ.ev (c ^ m)) R - R) := by
  induction m with
  | zero => simp [z1_one hu, ev_one]
  | succ m ih =>
    rw [pow_succ', z1_mul hu, ih, h, ev_mul, Ad_mul, map_add, map_sub, map_smul, hP]
    push_cast
    rw [add_smul, one_smul]
    abel

theorem ev_pow (σ : Rep g G) (x : SurfaceGroup g) (m : ℕ) : σ.ev (x ^ m) = σ.ev x ^ m :=
  map_pow σ.toSurfaceGroupHom x m

/-- The real dimension of the space of matrices. -/
abbrev rdim (n : ℕ) : ℕ := Module.finrank ℝ (Mat n)

/-- **Displays (17) and (18)** for a family of maximal rank, at almost every parameter. -/
theorem MaxAvail.twist [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G) {Y : Set (CharSpace g G)}
    (hYm : MeasurableSet Y) {m : mcg g → ℕ} (hm : ∀ ψ, 0 < m ψ) (hY : TwistInvariant Y m) {ρ : Rep g G}
    {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} {r : ℕ} (h : MaxAvail Y ρ d φ U r) (ψ : mcg g) :
    ∃ N₀ : ℕ, ∀ᵐ t ∂volume.restrict U,
      (∀ X ∈ Lz ((φ t).ev (curve ψ) ^ m ψ), ∀ u ∈ Z1 (φ t),
        (∀ s, u (gen ψ s) = if s = (0, true) then Ad ((φ t).ev (curveB ψ)) X else 0) →
          (fun s => u (PresentedGroup.of s)) ∈ tanE φ t) ∧
      (∀ a, orthProj (fixAlg ((φ t).ev (curve ψ))) (dirCocycle φ t a (curve ψ)) ∈
        Lz ((φ t).ev (curve ψ) ^ m ψ)) ∧
      ∀ X : Mat n, Xᴴ = -X → (∀ N ≤ N₀, ∀ w, tp N (toMat ((φ t).ev (curve ψ) ^ m ψ)) *ᵥ w = w →
        dtp N X *ᵥ w = 0) → X ∈ Lz ((φ t).ev (curve ψ) ^ m ψ) := by
  classical
  have hUo := h.analytic.1
  have hcpt : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let H : (Fin d → ℝ) → G := fun t => (φ t).ev (curve ψ) ^ m ψ
  have hH : AnMat U fun t => toMat (H t) := by
    simp only [H, ← ev_pow]; exact anMat_ev h.analytic _
  obtain ⟨Ξ, N₀, hΞ, hframe⟩ := exists_cyclic_frame hG hUo h.convex.isPreconnected ⟨0, h.zero_mem⟩ hH
  let R : (Fin d → ℝ) → (Fin (rdim n) → ℝ) →ₗ[ℝ] Mat n := fun t => (toM n).toLinearMap ∘ₗ (Ξ t).mulVecLin
  let Q : (Fin (d + rdim n) → ℝ) → Mat n := fun r => NormedSpace.exp (R (fstP r) (sndP r))
  have hRframe : ∀ᵐ t ∂volume.restrict U, ∀ X, X ∈ Lz (H t) ↔ ∃ s, R t s = X := by
    filter_upwards [hframe] with t ht X
    have h1 := ht.1 ((toM n).symm X)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1]
    exact exists_congr fun y => (LinearEquiv.eq_symm_apply (toM n))
  -- analyticity of the twisting element
  have hRan : AnMat {r : Fin (d + rdim n) → ℝ | fstP r ∈ U} fun r => R (fstP r) (sndP r) := by
    have h1 : ∀ r, R (fstP r) (sndP r) =
        ∑ i, (∑ k, Ξ (fstP r) i k * sndP r k) • toM n (Pi.single i 1) := by
      intro r
      have h2 : Ξ (fstP r) *ᵥ sndP r = ∑ i, (Ξ (fstP r) *ᵥ sndP r) i • (Pi.single i 1 : Fin (rdim n) → ℝ) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      change toM n (Ξ (fstP r) *ᵥ sndP r) = _
      rw [h2, map_sum]
      simp only [map_smul]
      rfl
    simp only [h1]
    intro i j t ht
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.fun_smul
      (Finset.analyticAt_fun_sum _ fun k' _ => ?_) analyticAt_const
    refine (hΞ.comp_fst k k' t ht).mul ?_
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + rdim n) => ℝ)
      (Fin.natAdd d k')).analyticAt t
  have hQan : AnMat {r : Fin (d + rdim n) → ℝ | fstP r ∈ U} Q := hRan.exp
  -- the twisting element lies in the centralizer, by density for all parameters
  have hQae : ∀ s : Fin (rdim n) → ℝ, ∀ᵐ t ∂volume.restrict U,
      ∃ z : Subgroup.centralizer ({(φ t).ev (curve ψ)} : Set G),
        toMat (z : G) = NormedSpace.exp (R t s) := by
    intro s
    filter_upwards [hRframe] with t ht
    obtain ⟨z, hz⟩ := exists_exp_centralizer hL (Lz_pow_le_fixAlg ((ht _).mpr ⟨s, rfl⟩))
    exact ⟨z 1, by rw [hz, one_smul]⟩
  have hQmem : ∀ r : Fin (d + rdim n) → ℝ, fstP r ∈ U →
      ∃ z : Subgroup.centralizer ({(φ (fstP r)).ev (curve ψ)} : Set G), toMat (z : G) = Q r := by
    intro r hr
    have hcl := mem_closure_of_ae hUo (hQae (sndP r)) hr
    set D := {t ∈ U | ∃ z : Subgroup.centralizer ({(φ t).ev (curve ψ)} : Set G),
      toMat (z : G) = NormedSpace.exp (R t (sndP r))} with hDdef
    have hne : (𝓝[D] (fstP r)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hlim : Tendsto (fun t => NormedSpace.exp (R t (sndP r))) (𝓝[D] (fstP r)) (𝓝 (Q r)) := by
      have h1 : ContinuousAt Q (Fin.append (fstP r) (sndP r)) := by
        rw [append_fstP_sndP]
        exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hQan i j r hr).continuousAt
      have h2 : Continuous fun t : Fin d → ℝ => Fin.append t (sndP r) :=
        continuous_append.comp (by fun_prop : Continuous fun t : Fin d → ℝ => (t, sndP r))
      have h3 := (ContinuousAt.comp (f := fun t : Fin d → ℝ => Fin.append t (sndP r)) h1
        h2.continuousAt).tendsto
      simp only [Function.comp, append_fstP_sndP] at h3
      refine (h3.mono_left nhdsWithin_le_nhds).congr fun t => ?_
      change NormedSpace.exp (R (fstP (Fin.append t (sndP r))) (sndP (Fin.append t (sndP r)))) = _
      rw [fstP_append, sndP_append]
    have hin : ∀ᶠ t in 𝓝[D] (fstP r), t ∈ D := eventually_mem_nhdsWithin
    have hGc : IsClosed (range (toMat : G → Mat n)) := (isCompact_range continuous_toMat).isClosed
    obtain ⟨k, hk⟩ : Q r ∈ range (toMat : G → Mat n) := by
      refine hGc.mem_of_tendsto hlim ?_
      filter_upwards [hin] with t ht
      obtain ⟨z, hz⟩ := ht.2
      exact ⟨z, hz⟩
    refine ⟨⟨k, Subgroup.mem_centralizer_singleton_iff.mpr (toMat_injective ?_)⟩, hk⟩
    rw [toMat_mul, toMat_mul, hk]
    have hev : Tendsto (fun t => toMat ((φ t).ev (curve ψ))) (𝓝[D] (fstP r))
        (𝓝 (toMat ((φ (fstP r)).ev (curve ψ)))) := by
      have h1 : ContinuousAt (fun t => toMat ((φ t).ev (curve ψ))) (fstP r) :=
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
          (anMat_ev h.analytic (curve ψ) i j _ hr).continuousAt
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hlim.mul hev) ((hev.mul hlim).congr' ?_)
    filter_upwards [hin] with t ht
    obtain ⟨z, hz⟩ := ht.2
    rw [← hz, ← toMat_mul, ← toMat_mul, Subgroup.mem_centralizer_singleton_iff.mp z.2]
  -- the twisted family
  let φ' : (Fin (d + rdim n) → ℝ) → Rep g G := fun r =>
    if hz : ∃ z : Subgroup.centralizer ({(φ (fstP r)).ev (curve ψ)} : Set G), toMat (z : G) = Q r then
      twistBy ψ (φ (fstP r)) hz.choose else φ (fstP r)
  have hφ'eq : ∀ r, ∀ z : Subgroup.centralizer ({(φ (fstP r)).ev (curve ψ)} : Set G),
      toMat (z : G) = Q r → φ' r = twistBy ψ (φ (fstP r)) z := by
    intro r z hz
    have hex : ∃ z : Subgroup.centralizer ({(φ (fstP r)).ev (curve ψ)} : Set G), toMat (z : G) = Q r :=
      ⟨z, hz⟩
    simp only [φ', dite_eq_left hex]
    congr 1
    exact Subtype.ext (toMat_injective (hex.choose_spec.trans hz.symm))
  have hφ'app : ∀ (t : Fin d → ℝ) (s : Fin (rdim n) → ℝ),
      ∀ z : Subgroup.centralizer ({(φ t).ev (curve ψ)} : Set G),
        toMat (z : G) = NormedSpace.exp (R t s) → φ' (Fin.append t s) = twistBy ψ (φ t) z := by
    intro t s z hz
    have h1 : ∀ t', t' = t → ∀ z' : Subgroup.centralizer ({(φ t').ev (curve ψ)} : Set G),
        toMat (z' : G) = toMat (z : G) → twistBy ψ (φ t') z' = twistBy ψ (φ t) z := by
      rintro t' rfl z' hz'
      congr 1
      exact Subtype.ext (toMat_injective hz')
    have hUex : ∃ z' : Subgroup.centralizer ({(φ (fstP (Fin.append t s))).ev (curve ψ)} : Set G),
        toMat (z' : G) = Q (Fin.append t s) := by
      simp only [Q, sndP_append]
      rw [fstP_append]
      exact ⟨z, hz⟩
    obtain ⟨z', hz'⟩ := hUex
    rw [hφ'eq _ z' hz']
    refine h1 _ (fstP_append t s) z' (hz'.trans ?_)
    simp only [Q, fstP_append, sndP_append]
    exact hz.symm
  have hφ'0 : ∀ t, φ' (Fin.append t 0) = φ t := fun t => by
    rw [hφ'app t 0 1 (by simp), twistBy_one]
  have hφ'an : ∀ s, AnMat {r : Fin (d + rdim n) → ℝ | fstP r ∈ U} fun r => toMat ((φ' r).val s) := by
    intro s
    have h1 : ∀ x, AnMat {r : Fin (d + rdim n) → ℝ | fstP r ∈ U} fun r => toMat ((φ' r).ev x) := by
      refine gen_induction ψ ?_ ?_ ?_ fun s' => ?_
      · simp only [ev_one, toMat_one]; exact AnMat.const _
      · intro x y hx hy
        simp only [ev_mul, toMat_mul]; exact hx.mul hy
      · intro x hx
        simp only [ev_inv, toMat_inv]; exact hx.star
      · by_cases hs : s' = (0, true)
        · have h2 := (((anMat_ev h.analytic (curveB ψ)).comp_fst (l := rdim n)).mul hQan)
          refine h2.congr (isOpen_cylinder hUo) fun r hr => ?_
          obtain ⟨z, hz⟩ := hQmem r hr
          rw [hφ'eq r z hz, twistBy_ev_gen, ite_eq_left hs, toMat_mul, hz]
        · have h2 := (anMat_ev h.analytic (gen ψ s')).comp_fst (l := rdim n)
          refine h2.congr (isOpen_cylinder hUo) fun r hr => ?_
          obtain ⟨z, hz⟩ := hQmem r hr
          rw [hφ'eq r z hz, twistBy_ev_gen, ite_eq_right hs]
    have h3 := h1 (PresentedGroup.of s)
    simpa only [ev_of] using h3
  have h' : Avail Y ρ (d + rdim n) φ' {r | fstP r ∈ U} := by
    refine h.toAvail.extend hYm hφ'an (fun t _ => hφ'0 t) ?_
    filter_upwards [h.ae_mem, hRframe, ae_restrict_mem hUo.measurableSet] with t ht htR htU
    filter_upwards [hY.ae_exp hG ψ ht (R t) htR] with s hs
    obtain ⟨z, hz⟩ := hQmem (Fin.append t s) (by simpa using htU)
    have h1 : ∃ z : Subgroup.centralizer ({(φ t).ev (curve ψ)} : Set G),
        toMat (z : G) = NormedSpace.exp (R t s) := by
      have h2 := exists_exp_centralizer hL (Lz_pow_le_fixAlg ((htR _).mpr ⟨s, rfl⟩))
      obtain ⟨z, hz⟩ := h2
      exact ⟨z 1, by rw [hz, one_smul]⟩
    obtain ⟨z, hz⟩ := h1
    rw [hφ'app t s z hz]
    exact hs z hz
  refine ⟨N₀, ?_⟩
  filter_upwards [h.extension h' (fun t ht => by simpa using ht) fun t _ => hφ'0 t, hRframe, hframe,
    ae_restrict_mem hUo.measurableSet] with t hext htR htF htU
  refine ⟨fun X hX u hu hugen => ?_, fun a => ?_, htF.2.1⟩
  · -- the twist cocycle is tangent
    obtain ⟨u', hu', hugen', -, huder⟩ := exists_twist_cocycle hL (hO (φ t)) ψ (Lz_pow_le_fixAlg hX)
    have huu : u = u' := z1_ext ψ hu hu' fun s => by rw [hugen, hugen']
    obtain ⟨b, hb⟩ := (htR X).mp hX
    obtain ⟨z, hz⟩ := exists_exp_centralizer hL (Lz_pow_le_fixAlg hX)
    refine hext b u fun x => ?_
    rw [huu]
    refine (huder z hz x).congr (Eventually.of_forall fun c => ?_)
    rw [hφ'app t (c • b) (z c) (by rw [hz, map_smul, hb])]
  · -- the logarithmic derivative of the holonomy
    have hu := dirCocycle_mem_Z1 hC h.analytic htU a
    obtain ⟨R', hR'⟩ := exists_fix_decomp hL ((φ t).ev (curve ψ)) (z1_mem hu (curve ψ))
    have hPfix := orthProj_mem (fixAlg ((φ t).ev (curve ψ))) (dirCocycle φ t a (curve ψ))
    have hPfix' := mem_fixAlg.mp hPfix
    have hpow := cocycle_pow hu (curve ψ) hPfix'.2 hR' (m ψ)
    have hpath : HasDerivAt (fun s : ℝ => t + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add t
    have hV := HD_path h.analytic htU hpath (by simp) (curve ψ ^ m ψ)
    rw [hpow] at hV
    simp only [ev_pow] at hV
    refine deriv_mem_Lz hG (H := H) (t := t) htF.2.2 (a := a) (c := (m ψ : ℝ))
      (by exact_mod_cast (hm ψ).ne') hV (skew_of_mem_lieAlg hL hPfix'.1) ?_ rfl
    change Ad ((φ t).ev (curve ψ) ^ m ψ) _ = _
    rw [Ad_eq_self_iff, toMat_pow]
    exact ((show Commute (toMat ((φ t).ev (curve ψ))) _ from Ad_eq_self_iff.mp hPfix'.2).pow_left _)

end GoldmanDenseOrbits.Positive
