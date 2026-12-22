-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import GoldmanDenseOrbits.Analytic.NullZeros

/-!
# The symplectic volume of a component

Every component contains representations whose first handle generates a dense subgroup, so it meets the
top stratum. The top stratum of a component is connected, and in charts invariant polynomials are analytic.
So an invariant polynomial vanishes on a null set or on the whole component.
-/

@[expose] public noncomputable section

open scoped commutatorElement Topology
open MeasureTheory Set Filter

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Topology -/

theorem continuous_toMat : Continuous (toMat : G → Mat n) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem isEmbedding_toMat : Topology.IsEmbedding (toMat : G → Mat n) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem continuous_matCoords (s : Fin n × Fin n × Bool) : Continuous fun A : Mat n => matCoords A s := by
  obtain ⟨i, j, _ | _⟩ := s
  · exact Complex.continuous_re.comp (continuous_id.matrix_elem i j)
  · exact Complex.continuous_im.comp (continuous_id.matrix_elem i j)

theorem coords_eq (ρ : Rep g G) (s : Gen g) (i j : Fin n) (b : Bool) :
    coords ρ (s, i, j, b) = matCoords (toMat (ρ.val s)) (i, j, b) := by
  cases b <;> rfl

theorem continuous_coords (s : Gen g × Fin n × Fin n × Bool) :
    Continuous fun ρ : Rep g G => coords ρ s := by
  obtain ⟨s, i, j, b⟩ := s
  simp_rw [coords_eq]
  exact (continuous_matCoords _).comp (continuous_toMat.comp (Rep.continuous_apply s))

theorem continuous_eval_coords (p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) :
    Continuous fun ρ : Rep g G => MvPolynomial.eval (coords ρ) p :=
  (MvPolynomial.continuous_eval p).comp (continuous_pi continuous_coords)

theorem mk_mem_zeroSet {p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ}
    (hp : IsInvariantPoly (g := g) G p) (ρ : Rep g G) :
    CharSpace.mk ρ ∈ zeroSet p ↔ MvPolynomial.eval (coords ρ) p = 0 := by
  constructor
  · intro h; exact h ρ rfl
  · intro h σ hσ
    obtain ⟨k, rfl⟩ := CharSpace.mk_eq_mk.mp hσ
    rw [hp, h]

theorem isClosed_zeroSet {p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ}
    (hp : IsInvariantPoly (g := g) G p) : IsClosed (zeroSet (G := G) p) := by
  rw [← CharSpace.isQuotientMap_mk.isClosed_preimage]
  have h : CharSpace.mk ⁻¹' zeroSet (G := G) p = {ρ | MvPolynomial.eval (coords ρ) p = 0} := by
    ext ρ; exact mk_mem_zeroSet hp ρ
  rw [h]
  exact isClosed_eq (continuous_eval_coords p) continuous_const

theorem isOpenMap_mk : IsOpenMap (CharSpace.mk : Rep g G → CharSpace g G) :=
  isOpenMap_quotient_mk'_mul

instance : SecondCountableTopology G :=
  have : SecondCountableTopology (Mat n) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  isEmbedding_toMat.secondCountableTopology

instance : SecondCountableTopology (Rep g G) := Rep.isEmbedding_val.secondCountableTopology

instance : SecondCountableTopology (CharSpace g G) :=
  Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨CharSpace.mk_surjective, CharSpace.continuous_mk, isOpenMap_mk⟩

theorem isCompact_group (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) : CompactSpace G := by
  have h1 : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
    refine isCompact_iff_compactSpace.mp ?_
    have h2 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
        Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have h3 : IsClosed (unitary (Mat n) : Set (Mat n)) := isClosed_unitary
    refine h2.of_isClosed_subset h3 fun A hA => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    exact fun i j => entry_norm_bound_of_unitary hA i j
  exact isCompact_iff_compactSpace.mp hG.isCompact

/-! ### Polynomials on pairs -/

/-- A matrix coordinate as a linear form. -/
def matCoordsLin (s : Fin n × Fin n × Bool) : Mat n →ₗ[ℝ] ℝ where
  toFun A := matCoords A s
  map_add' A B := by obtain ⟨i, j, _ | _⟩ := s <;> simp [matCoords]
  map_smul' r A := by obtain ⟨i, j, _ | _⟩ := s <;> simp [matCoords]

section Exponential

open scoped Matrix.Norms.Operator

/-- A polynomial in the coordinates of `A exp X` and `B exp Y` is analytic in `X, Y`. -/
theorem analytic_pair_exp (q : MvPolynomial (Bool × Fin n × Fin n × Bool) ℝ) (A B : Mat n)
    (V : Submodule ℝ (Mat n)) (x : V × V) :
    AnalyticAt ℝ (fun P : V × V => MvPolynomial.eval
      (pairCoords (A * NormedSpace.exp (P.1 : Mat n)) (B * NormedSpace.exp (P.2 : Mat n))) q) x := by
  have hexp : ∀ X : Mat n, AnalyticAt ℝ (NormedSpace.exp : Mat n → Mat n) X :=
    fun X => NormedSpace.exp_analytic X
  have h1 : ∀ s, AnalyticAt ℝ (fun P : V × V =>
      pairCoords (A * NormedSpace.exp (P.1 : Mat n)) (B * NormedSpace.exp (P.2 : Mat n)) s) x := by
    rintro ⟨_ | _, s⟩
    · let L : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        (matCoordsLin s ∘ₗ LinearMap.mulLeft ℝ A)
      let M : V × V →L[ℝ] Mat n := V.subtypeL.comp (ContinuousLinearMap.fst ℝ V V)
      exact (L.analyticAt _).comp ((hexp (M x)).comp (M.analyticAt x))
    · let L : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        (matCoordsLin s ∘ₗ LinearMap.mulLeft ℝ B)
      let M : V × V →L[ℝ] Mat n := V.subtypeL.comp (ContinuousLinearMap.snd ℝ V V)
      exact (L.analyticAt _).comp ((hexp (M x)).comp (M.analyticAt x))
  refine (AnalyticAt.aeval_mvPolynomial h1 q).congr (Eventually.of_forall fun x => ?_)
  exact DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval _) q

/-- If a polynomial vanishes on an open set of pairs that meets every neighbourhood of `(A, B)`, it
vanishes near `(A, B)`. -/
theorem zero_near_of_mem_closure (hL : LieFacts G) (q : MvPolynomial (Bool × Fin n × Fin n × Bool) ℝ)
    (O : Set (G × G)) (hO : IsOpen O)
    (hz : ∀ P ∈ O, MvPolynomial.eval (pairCoords (toMat P.1) (toMat P.2)) q = 0) (A B : G)
    (hAB : (A, B) ∈ closure O) :
    ∀ᶠ P : G × G in 𝓝 (A, B), MvPolynomial.eval (pairCoords (toMat P.1) (toMat P.2)) q = 0 := by
  obtain ⟨V, hV, hVe⟩ := hL.exp_nhds univ univ_mem
  let W : Set (G × G) := {P | A⁻¹ * P.1 ∈ V ∧ B⁻¹ * P.2 ∈ V}
  have hW : W ∈ 𝓝 (A, B) := by
    have h1 : Tendsto (fun P : G × G => A⁻¹ * P.1) (𝓝 (A, B)) (𝓝 1) := by
      have : Continuous fun P : G × G => A⁻¹ * P.1 := by fun_prop
      simpa using this.tendsto (A, B)
    have h2 : Tendsto (fun P : G × G => B⁻¹ * P.2) (𝓝 (A, B)) (𝓝 1) := by
      have : Continuous fun P : G × G => B⁻¹ * P.2 := by fun_prop
      simpa using this.tendsto (A, B)
    exact inter_mem (h1 hV) (h2 hV)
  -- exponentials in the group
  have hex : ∀ X : lieAlg G, ∃ h : G, toMat h = NormedSpace.exp (X : Mat n) := fun X => by
    simpa using (hL.mem_iff X).mp X.2 1
  choose e he using hex
  have hecont : Continuous e := by
    rw [isEmbedding_toMat.continuous_iff]
    have : toMat ∘ e = fun X : lieAlg G => NormedSpace.exp (X : Mat n) := funext he
    rw [this]
    exact NormedSpace.exp_continuous.comp continuous_subtype_val
  let Φ : lieAlg G × lieAlg G → G × G := fun P => (A * e P.1, B * e P.2)
  have hΦ : Continuous Φ := by fun_prop
  let H : lieAlg G × lieAlg G → ℝ := fun P =>
    MvPolynomial.eval (pairCoords (toMat (Φ P).1) (toMat (Φ P).2)) q
  have hH : AnalyticOnNhd ℝ H univ := by
    intro x _
    refine (analytic_pair_exp q (toMat A) (toMat B) (lieAlg G) x).congr
      (Eventually.of_forall fun P => ?_)
    simp only [H, Φ, toMat_mul, he]
  have hcover : ∀ P ∈ W, ∃ x, Φ x = P := by
    rintro ⟨P₁, P₂⟩ ⟨h1, h2⟩
    obtain ⟨X, hX, -, hX'⟩ := hVe _ h1
    obtain ⟨Y, hY, -, hY'⟩ := hVe _ h2
    refine ⟨(⟨X, hX⟩, ⟨Y, hY⟩), ?_⟩
    have e1 : e ⟨X, hX⟩ = A⁻¹ * P₁ := isEmbedding_toMat.injective ((he _).trans hX'.symm)
    have e2 : e ⟨Y, hY⟩ = B⁻¹ * P₂ := isEmbedding_toMat.injective ((he _).trans hY'.symm)
    simp only [Φ, e1, e2, mul_inv_cancel_left]
  obtain ⟨P, hPW, hPO⟩ := mem_closure_iff_nhds.mp hAB W hW
  obtain ⟨x, hx⟩ := hcover P hPW
  have hzero : H =ᶠ[𝓝 x] 0 := by
    filter_upwards [hΦ.continuousAt.preimage_mem_nhds (hO.mem_nhds (hx ▸ hPO))] with y hy
    exact hz _ hy
  have hall := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) hzero
  filter_upwards [hW] with P hP
  obtain ⟨y, rfl⟩ := hcover P hP
  exact hall (mem_univ y)

end Exponential

/-- A polynomial that is not identically zero on `G × G` is nonzero on a dense set. -/
theorem dense_pair_ne_zero (hL : LieFacts G) (hconn : ConnectedSpace G)
    (q : MvPolynomial (Bool × Fin n × Fin n × Bool) ℝ)
    (hq : ∃ A B : G, MvPolynomial.eval (pairCoords (toMat A) (toMat B)) q ≠ 0) :
    IsOpen {P : G × G | MvPolynomial.eval (pairCoords (toMat P.1) (toMat P.2)) q ≠ 0} ∧
      Dense {P : G × G | MvPolynomial.eval (pairCoords (toMat P.1) (toMat P.2)) q ≠ 0} := by
  let F : Mat n × Mat n → ℝ := fun P => MvPolynomial.eval (pairCoords P.1 P.2) q
  have hFcont : Continuous F := by
    refine (MvPolynomial.continuous_eval q).comp (continuous_pi ?_)
    rintro ⟨_ | _, s⟩
    · exact (continuous_matCoords s).comp continuous_fst
    · exact (continuous_matCoords s).comp continuous_snd
  have hFG : Continuous fun P : G × G => F (toMat P.1, toMat P.2) :=
    hFcont.comp ((continuous_toMat.comp continuous_fst).prodMk (continuous_toMat.comp continuous_snd))
  let Z : Set (G × G) := {P | F (toMat P.1, toMat P.2) = 0}
  have hZ : IsClosed Z := isClosed_eq hFG continuous_const
  have hZc : {P : G × G | MvPolynomial.eval (pairCoords (toMat P.1) (toMat P.2)) q ≠ 0} = Zᶜ := rfl
  rw [hZc]
  refine ⟨hZ.isOpen_compl, ?_⟩
  rw [← interior_eq_empty_iff_dense_compl]
  -- the interior of the zero set is closed
  have hclosed : IsClosed (interior Z) := by
    rw [← closure_subset_iff_isClosed]
    rintro ⟨A, B⟩ hAB
    rw [mem_interior_iff_mem_nhds]
    exact zero_near_of_mem_closure hL q (interior Z) isOpen_interior
      (fun P hP => (interior_subset hP : P ∈ Z)) A B hAB
  rcases isClopen_iff.mp ⟨hclosed, isOpen_interior⟩ with h | h
  · exact h
  · obtain ⟨A, B, hAB⟩ := hq
    exact absurd (interior_subset (h ▸ mem_univ (A, B)) : (A, B) ∈ Z) hAB

/-- There is a pair in general position. -/
theorem exists_goodPair (hL : LieFacts G) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hgp : GoodPairStmt G) : ∃ A B : G, IsGoodPair A B := by
  obtain ⟨q, -, hne, hgood⟩ := hgp
  have := isCompact_group hG
  have h1 := dense_iInter_of_isOpen_nat (fun k => (dense_pair_ne_zero hL hconn (q k) (hne k)).1)
    (fun k => (dense_pair_ne_zero hL hconn (q k) (hne k)).2)
  obtain ⟨⟨A, B⟩, hAB⟩ := h1.nonempty
  exact ⟨A, B, hgood A B fun k => mem_iInter.mp hAB k⟩

/-! ### The top stratum of a component -/

/-- If the values on one handle generate a dense subgroup, the character lies in the top stratum. -/
theorem mem_top_of_dense (ρ : Rep g G) (i : Fin g)
    (h : Dense (Subgroup.closure {ρ.val (i, false), ρ.val (i, true)} : Set G)) :
    CharSpace.mk ρ ∈ topStratum G := by
  refine ⟨ρ, rfl, fun k hk => ?_⟩
  have h1 : IsClosed (Subgroup.centralizer {k} : Set G) := by
    have : (Subgroup.centralizer {k} : Set G) = {x | k * x = x * k} := by
      ext x; simp [Subgroup.mem_centralizer_singleton_iff, eq_comm]
    rw [this]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : (Subgroup.closure {ρ.val (i, false), ρ.val (i, true)} : Set G) ⊆
      Subgroup.centralizer {k} := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro x (rfl | rfl)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (hk _).symm
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (hk _).symm
  have h3 := h.closure_eq ▸ closure_minimal h2 h1
  exact Subgroup.mem_center_iff.mpr fun x =>
    Subgroup.mem_centralizer_singleton_iff.mp (h3 (mem_univ x))

/-- The centralizer condition for the top stratum holds for every representation of the character. -/
theorem top_centralizer {ρ : Rep g G} (h : CharSpace.mk ρ ∈ topStratum G) (k : G)
    (hk : ∀ s, k * ρ.val s = ρ.val s * k) : k ∈ Subgroup.center G := by
  obtain ⟨σ, hσ, hc⟩ := h
  obtain ⟨u, rfl⟩ := CharSpace.mk_eq_mk.mp hσ
  have h1 : u * k * u⁻¹ ∈ Subgroup.center G := hc _ fun s => by
    rw [Rep.conj_apply]
    calc u * k * u⁻¹ * (u * ρ.val s * u⁻¹) = u * (k * ρ.val s) * u⁻¹ := by group
      _ = _ := by rw [hk]; group
  have h2 := Subgroup.mem_center_iff.mp h1 u
  have h3 : u * k * u⁻¹ = k := by
    have h4 : u * (u * k * u⁻¹) * u⁻¹ = u * k * u⁻¹ := by rw [h2]; group
    have h5 : u * k * u⁻¹ = k := by
      have := congrArg (fun x => u⁻¹ * x * u) h4
      simpa [mul_assoc] using this
    exact h5
  rwa [h3] at h1

/-- The top stratum of a component is nonempty, connected and dense in the component. -/
theorem top_component (hL : LieFacts G) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hg : 2 ≤ g) (hgp : GoodPairStmt G) (hC : ComponentFacts g G)
    (hCh : ChartFacts g G) (htop : TopStratumFact g G) (x : CharSpace g G) :
    IsConnected (connectedComponent x ∩ topStratum G) ∧
      connectedComponent x ⊆ closure (connectedComponent x ∩ topStratum G) := by
  obtain ⟨ρ₀, rfl⟩ := CharSpace.mk_surjective x
  obtain ⟨M, hM, hρM, N, hNM, hNo, hNc, hNdM, H, hH⟩ := htop ρ₀
  -- the open and closed set is the component
  have hMX : M = connectedComponent (CharSpace.mk ρ₀) := Subset.antisymm
    ((hNc.subset_closure hNM hNdM).isPreconnected.subset_connectedComponent hρM)
    (hM.connectedComponent_subset hρM)
  have hNX : N ⊆ connectedComponent (CharSpace.mk ρ₀) := hMX ▸ hNM
  have hNd : connectedComponent (CharSpace.mk ρ₀) ⊆ closure N := hMX ▸ hNdM
  -- a point of the top stratum in the component
  obtain ⟨A, B, hAB⟩ := exists_goodPair hL hG hconn hgp
  let i₀ : Fin g := ⟨0, by omega⟩
  obtain ⟨σ, hσX, hσA, hσB⟩ := hC.free_pair ρ₀ i₀ A B
  have hσt : CharSpace.mk σ ∈ topStratum G := mem_top_of_dense σ i₀ (by rw [hσA, hσB]; exact hAB.dense)
  -- it can be found in `N`, so `N` lies in the top stratum
  obtain ⟨y, ⟨⟨hyt, -⟩, hyN⟩⟩ : ((topStratum G ∩ connectedComponent (CharSpace.mk ρ₀)) ∩ N).Nonempty :=
    mem_closure_iff.mp (hNd hσX) _ (hCh.isOpen_top.inter (hC.isOpen _)) ⟨hσt, hσX⟩
  obtain ⟨τ, rfl⟩ := CharSpace.mk_surjective y
  obtain ⟨k, hk⟩ := hH τ hyN
  have hHc : ∀ h ∈ H, h ∈ Subgroup.center G := by
    intro h hh
    have h1 : k * h * k⁻¹ ∈ Subgroup.center G :=
      top_centralizer hyt _ ((hk _).mpr (by convert hh using 1; group))
    have h2 := Subgroup.Normal.conj_mem inferInstance _ h1 k⁻¹
    convert h2 using 1; group
  have hNt : N ⊆ topStratum G := by
    intro z hz
    obtain ⟨κ, rfl⟩ := CharSpace.mk_surjective z
    obtain ⟨l, hl⟩ := hH κ hz
    refine ⟨κ, rfl, fun h hh => ?_⟩
    have h1 := hHc _ ((hl h).mp hh)
    have h2 := Subgroup.Normal.conj_mem inferInstance _ h1 l
    convert h2 using 1; group
  have hsub : N ⊆ connectedComponent (CharSpace.mk ρ₀) ∩ topStratum G := fun z hz => ⟨hNX hz, hNt hz⟩
  exact ⟨hNc.subset_closure hsub (inter_subset_left.trans hNd), hNd.trans (closure_mono hsub)⟩

/-! ### Charts -/

/-- An analytic family is continuous. -/
theorem IsAnalyticFamily.continuousOn {m : ℕ} {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) : ContinuousOn φ U := by
  rw [Rep.isEmbedding_val.continuousOn_iff, continuousOn_pi]
  intro s
  rw [isEmbedding_toMat.continuousOn_iff]
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => ?_
  exact (h.2 s j k).continuousOn

theorem IsChart.isAnalyticFamily {d : ℕ} {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)}
    (h : IsChart φ U) : IsAnalyticFamily φ U := ⟨h.isOpen, h.analytic⟩

/-- Polynomials in the coordinates are analytic along an analytic family. -/
theorem IsAnalyticFamily.analytic_eval {m : ℕ} {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) (p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) :
    AnalyticOnNhd ℝ (fun t => MvPolynomial.eval (coords (φ t)) p) U := by
  intro t ht
  have h1 : ∀ s, AnalyticAt ℝ (fun t => coords (φ t) s) t := by
    rintro ⟨s, i, j, _ | _⟩
    · exact (Complex.reCLM.analyticAt _).comp (h.2 s i j t ht)
    · exact (Complex.imCLM.analyticAt _).comp (h.2 s i j t ht)
  refine (AnalyticAt.aeval_mvPolynomial h1 p).congr (Eventually.of_forall fun x => ?_)
  exact DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval _) p

/-- The symplectic volume of a set inside a chart. -/
theorem chart_measure {ν : Measure (CharSpace g G)} (hν : IsSymplecticVolume ν) {d : ℕ}
    {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsChart φ U) {Z : Set (CharSpace g G)}
    (hZ : MeasurableSet Z) :
    ν (Z ∩ (fun t => CharSpace.mk (φ t)) '' U) =
      ∫⁻ t in U ∩ {t | CharSpace.mk (φ t) ∈ Z}, symplecticDensity φ t := by
  have hcont : ContinuousOn (fun t => CharSpace.mk (φ t)) U :=
    CharSpace.continuous_mk.comp_continuousOn h.isAnalyticFamily.continuousOn
  have hae : AEMeasurable (fun t => CharSpace.mk (φ t))
      ((volume.restrict U).withDensity (symplecticDensity φ)) :=
    (hcont.aemeasurable h.isOpen.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have hpre : MeasurableSet (U ∩ {t | CharSpace.mk (φ t) ∈ Z}) := by
    have h1 := h.isOpen.measurableSet.subtype_image (hcont.domRestrict.measurable hZ)
    convert h1 using 1
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage, Set.domRestrict_apply,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  rw [← Measure.restrict_apply hZ, hν.2 d φ U h, Measure.map_apply_of_aemeasurable hae hZ]
  have hU : ∀ᵐ t ∂(volume.restrict U).withDensity (symplecticDensity φ), t ∈ U :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem h.isOpen.measurableSet)
  have h2 : (fun t => CharSpace.mk (φ t)) ⁻¹' Z =ᵐ[(volume.restrict U).withDensity (symplecticDensity φ)]
      (U ∩ {t | CharSpace.mk (φ t) ∈ Z} : Set _) := by
    filter_upwards [hU] with t ht
    exact propext ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  rw [measure_congr h2, withDensity_apply _ hpre, Measure.restrict_restrict hpre,
    inter_eq_left.mpr inter_subset_left]

/-! ### Positivity of the density -/

theorem ip_add_right (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := by
  rw [ip_comm, ip_add_left, ip_comm Y, ip_comm Z]

theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y := by
  rw [ip_comm, ip_smul_left, ip_comm]

/-- The form `ω` as a bilinear form on functions. -/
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

@[simp] theorem omegaForm_apply (ρ : Rep g G) (u v : SurfaceGroup g → Mat n) :
    omegaForm ρ u v = omega ρ u v := rfl

/-- In a chart the symplectic density is positive. -/
theorem IsChart.density_pos [NeZero g] (hO : OmegaStmt g G) (hnd : NondegenerateFact g G) {d : ℕ}
    {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsChart φ U) {t : Fin d → ℝ} (ht : t ∈ U) :
    0 < symplecticDensity φ t := by
  obtain ⟨z, hz, hind, hspan⟩ := h.basis t ht
  rw [symplecticDensity, ENNReal.ofReal_pos, Real.sqrt_pos, abs_pos]
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : Z1 (φ t) := ∑ j, c j • z j
  have hzv : ∀ i, omega (φ t) (z i).1 v.1 = 0 := by
    intro i
    have h1 := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    have h2 : v.1 = ∑ j, c j • (z j).1 := by
      simp [v]
    rw [h2, ← omegaForm_apply, map_sum]
    simp only [map_smul, omegaForm_apply, smul_eq_mul, hz]
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hv : v ∈ B1 (φ t) := by
    refine hnd (φ t) (h.mem_top t ht) v fun u => ?_
    rw [(hO (φ t)).antisymm, neg_eq_zero]
    have hu : (B1 (φ t)).mkQ u ∈ Submodule.span ℝ (range fun i => (B1 (φ t)).mkQ (z i)) :=
      hspan Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
    have hb : u - ∑ i, a i • z i ∈ B1 (φ t) := by
      rw [← Submodule.ker_mkQ (B1 (φ t)), LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero, ← ha]
      simp
    have h1 := (hO (φ t)).left _ hb v
    have h2 : (u - ∑ i, a i • z i : Z1 (φ t)).1 = u.1 - ∑ i, a i • (z i).1 := by
      simp
    rw [h2, ← omegaForm_apply, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply] at h1
    simp only [map_smul, LinearMap.smul_apply, omegaForm_apply, hzv, smul_zero,
      Finset.sum_const_zero, sub_zero] at h1
    exact h1
  apply hc0
  have h3 : ∑ j, c j • (B1 (φ t)).mkQ (z j) = 0 := by
    have : (B1 (φ t)).mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    simpa [v] using this
  exact funext fun j => Fintype.linearIndependent_iff.mp hind c h3 j

/-- The values on all words are analytic along an analytic family. -/
theorem IsAnalyticFamily.analytic_ev {m : ℕ} {φ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily φ U) (x : SurfaceGroup g) (j k : Fin n) :
    AnalyticOnNhd ℝ (fun t => toMat ((φ t).ev x) j k) U := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective {relator g} x
  have h1 : ∀ t, (φ t).ev (PresentedGroup.mk {relator g} w) = (φ t).hom w := fun t =>
    (φ t).toSurfaceGroupHom_mk w
  simp_rw [h1]
  clear h1
  induction w using FreeGroup.induction_on generalizing j k with
  | one => simpa using analyticOnNhd_const
  | of s => simpa using h.2 s j k
  | inv_of s ih =>
    simp only [map_inv, toMat_inv, Matrix.star_apply]
    intro t ht
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (ih k j t ht)
  | mul u v hu hv =>
    simp only [map_mul, toMat_mul, Matrix.mul_apply]
    intro t ht
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      (hu j l t ht).mul (hv l k t ht)

/-- The symplectic density is continuous on a chart. -/
theorem IsAnalyticFamily.continuousOn_density {d : ℕ} {φ : (Fin d → ℝ) → Rep g G}
    {U : Set (Fin d → ℝ)} (h : IsAnalyticFamily φ U) : ContinuousOn (symplecticDensity φ) U := by
  have hev : ∀ x, ContinuousOn (fun t => toMat ((φ t).ev x)) U := fun x =>
    continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => (h.analytic_ev x j k).continuousOn
  have htan : ∀ i x, ContinuousOn (fun t => tangentCocycle φ t i x) U := by
    intro i x
    refine ContinuousOn.mul (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => ?_)
      (continuous_star.comp_continuousOn (hev x))
    exact (h.analytic_ev x j k).fderiv.continuousOn.clm_apply continuousOn_const
  have hip : ∀ {A B : (Fin d → ℝ) → Mat n}, ContinuousOn A U → ContinuousOn B U →
      ContinuousOn (fun t => ip (A t) (B t)) U := fun hA hB =>
    Complex.continuous_re.comp_continuousOn
      ((continuous_id.matrix_trace).comp_continuousOn (hA.mul (continuous_star.comp_continuousOn hB)))
  have hAd : ∀ x {A : (Fin d → ℝ) → Mat n}, ContinuousOn A U →
      ContinuousOn (fun t => Ad ((φ t).ev x) (A t)) U := fun x A hA =>
    ((hev x).mul hA).mul (continuous_star.comp_continuousOn (hev x))
  have hom : ∀ i j, ContinuousOn
      (fun t => omega (φ t) (tangentCocycle φ t i) (tangentCocycle φ t j)) U := fun i j =>
    (continuousOn_finsetSum _ fun k _ => hip (htan i _) (hAd _ (htan j _))).sub
      (continuousOn_finsetSum _ fun s _ => hip (htan i _) (hAd _ (htan j _)))
  refine ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
    (continuous_abs.comp_continuousOn ?_))
  exact continuous_id.matrix_det.comp_continuousOn
    (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hom i j)

/-! ### The volume facts -/

/-- **The symplectic volume of a component.** -/
theorem volumeFacts [NeZero g] (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (hconn : ConnectedSpace G) (hg : 2 ≤ g)
    (hgp : GoodPairStmt G) (hC : ComponentFacts g G) (hCh : ChartFacts g G) (hO : OmegaStmt g G)
    (htop : TopStratumFact g G) (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G))
    (hν : IsSymplecticVolume ν) (hfin : FiniteVolumeFact g G ν) : VolumeFacts g G ν := by
  have hT := top_component hL hG hconn hg hgp hC hCh htop
  refine ⟨fun x p hp hnot => ?_, fun x => ?_, fun x O hOo hne => ?_⟩
  · -- an invariant polynomial
    let Z := zeroSet (G := G) p
    have hZc : IsClosed Z := isClosed_zeroSet hp
    obtain ⟨hTc, hTd⟩ := hT x
    -- it does not vanish near any point of the top stratum of the component
    have hnear : ∀ y ∈ connectedComponent x ∩ topStratum G, y ∉ interior Z := by
      by_contra! hcon
      obtain ⟨y, hy, hyZ⟩ := hcon
      have hsub : connectedComponent x ∩ topStratum G ⊆ interior Z := by
        refine hTc.isPreconnected.subset_of_closure_inter_subset isOpen_interior ⟨y, hy, hyZ⟩ ?_
        rintro w ⟨hwcl, hwX, hwt⟩
        obtain ⟨ρ, rfl⟩ := CharSpace.mk_surjective w
        obtain ⟨d, φ, U, t, hφ, hUc, htU, rfl, himg⟩ := hCh.exists_chart ρ hwt
        obtain ⟨_, ⟨s, hsU, rfl⟩, hsZ⟩ := mem_closure_iff.mp hwcl _ himg ⟨t, htU, rfl⟩
        have han := hφ.isAnalyticFamily.analytic_eval p
        have hzero : (fun t => MvPolynomial.eval (coords (φ t)) p) =ᶠ[𝓝 s] 0 := by
          have hc := (CharSpace.continuous_mk.comp_continuousOn
            hφ.isAnalyticFamily.continuousOn).continuousAt (hφ.isOpen.mem_nhds hsU)
          filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds hsZ)] with r hr
          exact (mk_mem_zeroSet hp _).mp (interior_subset hr)
        have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected hsU hzero
        refine mem_interior.mpr ⟨_, ?_, himg, ⟨t, htU, rfl⟩⟩
        rintro _ ⟨r, hr, rfl⟩
        exact (mk_mem_zeroSet hp _).mpr (hall hr)
      exact hnot (hTd.trans (closure_minimal (hsub.trans interior_subset) hZc))
    -- so it vanishes on a null set in every chart
    have hnull : ν ((connectedComponent x ∩ topStratum G) ∩ Z) = 0 := by
      refine measure_null_of_locally_null _ ?_
      rintro w ⟨⟨hwX, hwt⟩, -⟩
      obtain ⟨ρ, rfl⟩ := CharSpace.mk_surjective w
      obtain ⟨d, φ, U, t, hφ, hUc, htU, rfl, himg⟩ := hCh.exists_chart ρ hwt
      refine ⟨Z ∩ (fun t => CharSpace.mk (φ t)) '' U, ?_, ?_⟩
      · rw [mem_nhdsWithin]
        exact ⟨_, himg, ⟨t, htU, rfl⟩, fun v hv => ⟨hv.2.2, hv.1⟩⟩
      · rw [chart_measure hν hφ hZc.measurableSet]
        have hne : ∃ s ∈ U, MvPolynomial.eval (coords (φ s)) p ≠ 0 := by
          by_contra! hcon
          refine hnear _ ⟨hwX, hwt⟩ (mem_interior.mpr ⟨_, ?_, himg, ⟨t, htU, rfl⟩⟩)
          rintro _ ⟨r, hr, rfl⟩
          exact (mk_mem_zeroSet hp _).mpr (hcon r hr)
        obtain ⟨s, hsU, hs⟩ := hne
        have h0 := null_zeros_of_analytic hφ.isOpen hUc.isPreconnected
          (hφ.isAnalyticFamily.analytic_eval p) hsU hs
        refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ h0)
        exact fun r hr => ⟨hr.1, (mk_mem_zeroSet hp _).mp hr.2⟩
    have h1 : connectedComponent x ∩ zeroSet p ⊆
        ((connectedComponent x ∩ topStratum G) ∩ Z) ∪ (topStratum G)ᶜ := by
      rintro w ⟨h1, h2⟩
      by_cases h3 : w ∈ topStratum G
      · exact Or.inl ⟨⟨h1, h3⟩, h2⟩
      · exact Or.inr h3
    exact measure_mono_null h1 (measure_union_null hnull hν.1)
  · -- finite volume
    obtain ⟨hTc, -⟩ := hT x
    obtain ⟨y, hyX, hyt⟩ := hTc.nonempty
    have h1 : connectedComponent x ⊆ connectedComponentIn (topStratum G) y ∪ (topStratum G)ᶜ := by
      intro w hw
      by_cases h3 : w ∈ topStratum G
      · exact Or.inl (hTc.isPreconnected.subset_connectedComponentIn ⟨hyX, hyt⟩ inter_subset_right
          ⟨hw, h3⟩)
      · exact Or.inr h3
    calc ν (connectedComponent x) ≤ ν (connectedComponentIn (topStratum G) y) + ν (topStratum G)ᶜ :=
          (measure_mono h1).trans (measure_union_le _ _)
      _ < ⊤ := by rw [hν.1, add_zero]; exact hfin y hyt
  · -- open sets
    obtain ⟨y, hyO, hyX⟩ := hne
    obtain ⟨w, hwO, hwX, hwt⟩ := mem_closure_iff.mp ((hT x).2 hyX) O hOo hyO
    obtain ⟨ρ, rfl⟩ := CharSpace.mk_surjective w
    obtain ⟨d, φ, U, t, hφ, hUc, htU, rfl, himg⟩ := hCh.exists_chart ρ hwt
    have hV : IsOpen (O ∩ connectedComponent x) := hOo.inter (hC.isOpen x)
    refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left :
      (O ∩ connectedComponent x) ∩ (fun t => CharSpace.mk (φ t)) '' U ⊆ _))
    rw [chart_measure hν hφ hV.measurableSet]
    have hS : IsOpen (U ∩ {t | CharSpace.mk (φ t) ∈ O ∩ connectedComponent x}) :=
      (CharSpace.continuous_mk.comp_continuousOn
        hφ.isAnalyticFamily.continuousOn).isOpen_inter_preimage hφ.isOpen hV
    have hmeas : AEMeasurable (symplecticDensity φ)
        (volume.restrict (U ∩ {t | CharSpace.mk (φ t) ∈ O ∩ connectedComponent x})) :=
      (hφ.isAnalyticFamily.continuousOn_density.mono inter_subset_left).aemeasurable hS.measurableSet
    rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff' hmeas]
    intro h0
    have h1 : ∀ᵐ s ∂volume.restrict (U ∩ {t | CharSpace.mk (φ t) ∈ O ∩ connectedComponent x}), False := by
      filter_upwards [h0, ae_restrict_mem hS.measurableSet] with s hs hsU
      exact (hφ.density_pos hO hnd hsU.1).ne' hs
    rw [ae_iff] at h1
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h1
    exact (hS.measure_pos volume ⟨t, htU, hwO, hwX⟩).ne' h1

end GoldmanDenseOrbits
