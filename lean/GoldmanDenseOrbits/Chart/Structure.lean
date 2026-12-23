-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Chart.Local
public import GoldmanDenseOrbits.Chart.Tangent

/-!
# Local coordinates on the top stratum

`IsLocalChart φ c N r`: the family `φ` over the ball of radius `r` parametrizes the characters of an open
set `N` of representations, and `c` is an analytic map on matrices that gives back the parameter.
Every representation with central centralizer has such coordinates, of the dimension of its cohomology.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Chart

variable {n g d m : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Conjugation -/

theorem val_smul (h : G) (ρ : Rep g G) : (h • ρ).val = conjT h ρ.val :=
  funext fun s => Rep.conj_apply h ρ s

theorem lift_conjT (h : G) (c : Gen g → G) (w : FreeGroup (Gen g)) :
    FreeGroup.lift (conjT h c) w = h * FreeGroup.lift c w * h⁻¹ := by
  have h1 : FreeGroup.lift (conjT h c) = (MulAut.conj h).toMonoidHom.comp (FreeGroup.lift c) := by
    ext s; simp [conjT]
  rw [h1]
  simp

theorem IsTop.conjT {c : Gen g → G} (hc : IsTop c) (h : G) : IsTop (conjT h c) := by
  intro k hk
  have h1 : h⁻¹ * k * h ∈ Subgroup.center G := hc _ fun s => by
    have h2 : k * (h * c s * h⁻¹) = h * c s * h⁻¹ * k := hk s
    calc h⁻¹ * k * h * c s = h⁻¹ * (k * (h * c s * h⁻¹)) * h := by group
      _ = _ := by rw [h2]; group
  have h3 := Subgroup.mem_center_iff.mp h1 h
  have h4 : k = h⁻¹ * k * h := by
    calc k = h * (h⁻¹ * k * h) * h⁻¹ := by group
      _ = _ := by rw [h3]; group
  rw [h4]; exact h1

theorem mk_mem_topStratum {ρ : Rep g G} : CharSpace.mk ρ ∈ topStratum G ↔ IsTop ρ.val := by
  constructor
  · rintro ⟨σ, hσ, h1⟩
    obtain ⟨h, h2⟩ := CharSpace.mk_eq_mk.mp hσ.symm
    rw [← h2, val_smul]
    exact IsTop.conjT h1 h
  · intro h
    exact ⟨ρ, rfl, h⟩

/-! ### Local charts -/

/-- Analytic coordinates for the characters near a point of the top stratum. -/
structure IsLocalChart (φ : (Fin d → ℝ) → Rep g G) (c : (Gen g → Mat n) → (Fin d → ℝ))
    (N : Set (Rep g G)) (r : ℝ) : Prop where
  pos : 0 < r
  isOpen : IsOpen N
  family : IsAnalyticFamily φ (Metric.ball 0 r)
  mem : ∀ t ∈ Metric.ball 0 r, φ t ∈ N
  left_inv : ∀ t ∈ Metric.ball 0 r, c (matTup (φ t).val) = t
  isTop : ∀ ρ ∈ N, IsTop ρ.val
  analytic : ∀ ρ ∈ N, AnalyticAt ℝ c (matTup ρ.val)
  coord_mem : ∀ ρ ∈ N, c (matTup ρ.val) ∈ Metric.ball 0 r
  conj : ∀ ρ ∈ N, ∃ h : G, ρ = h • φ (c (matTup ρ.val))
  injOn : InjOn (fun t => CharSpace.mk (φ t)) (Metric.ball 0 r)

theorem continuous_matTup_val : Continuous fun ρ : Rep g G => matTup ρ.val :=
  continuous_matTup.comp Rep.isEmbedding_val.continuous

/-- **Local charts exist** at every representation with central centralizer. -/
theorem exists_localChart (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {ρ₀ : Rep g G} (hρ : IsTop ρ₀.val)
    (hd : d = Module.finrank ℝ (H1 ρ₀)) :
    ∃ (φ : (Fin d → ℝ) → Rep g G) (c : (Gen g → Mat n) → (Fin d → ℝ)) (N : Set (Rep g G)) (r : ℝ),
      IsLocalChart φ c N r ∧ ρ₀ ∈ N ∧ φ 0 = ρ₀ := by
  classical
  have hinf := hρ.isInfTop hL
  obtain ⟨e, ι, x, hdim, hdec, hx, hx0, hxι, hcov, hinj⟩ := exists_slice hL hG hρ
  have hdim' := finrank_H1 hL hinf
  obtain ⟨θ, π, hθ, hθ0, hsol, hsol'⟩ := exists_solutions (d := d) ρ₀.val ι hL ρ₀.rel hinf hdec
    (by omega)
  have hθt : Tendsto θ (𝓝 0) (𝓝 0) := by
    have h1 := hθ.continuousAt.tendsto
    rwa [hθ0] at h1
  let φ : (Fin d → ℝ) → Rep g G := fun t =>
    if h : FreeGroup.lift (tup ρ₀.val (ι (θ t))) (relator g) = 1 then ⟨_, h⟩ else ρ₀
  have hφval : ∀ t, FreeGroup.lift (tup ρ₀.val (ι (θ t))) (relator g) = 1 →
      (φ t).val = tup ρ₀.val (ι (θ t)) := by
    intro t ht
    simp only [φ, ht, dite_true]
  let c : (Gen g → Mat n) → (Fin d → ℝ) := fun M => π (x M)
  have hφev : ∀ᶠ t in 𝓝 0, (φ t).val = tup ρ₀.val (ι (θ t)) := hsol.mono fun t ht => hφval t ht.1
  have hct : Continuous fun y : Fin e → ℝ => tup ρ₀.val (ι y) :=
    (continuous_tup hL ρ₀.val).comp ι.continuous
  have htup0 : tup ρ₀.val (ι 0) = ρ₀.val := by rw [map_zero, tup_zero hL]
  have hφ0 : φ 0 = ρ₀ := by
    apply Rep.val_injective
    rw [hφev.self_of_nhds, hθ0, htup0]
  have hφt : Tendsto φ (𝓝 0) (𝓝 ρ₀) := by
    rw [Rep.isEmbedding_val.isInducing.tendsto_nhds_iff]
    have h1 : Tendsto (fun t => tup ρ₀.val (ι (θ t))) (𝓝 0) (𝓝 ρ₀.val) :=
      (hct.tendsto' 0 _ htup0).comp hθt
    exact h1.congr' (hφev.mono fun t ht => ht.symm)
  have hcφ : ∀ᶠ t in 𝓝 0, c (matTup (φ t).val) = t := by
    filter_upwards [hφev, hsol, hθt.eventually hxι] with t h1 h2 h3
    change π (x _) = t
    rw [h1, h3, h2.2]
  -- the good representations near the given one
  let P : Set (Rep g G) := {ρ | IsTop ρ.val ∧ AnalyticAt ℝ c (matTup ρ.val) ∧
    ∃ h : G, ρ = h • φ (c (matTup ρ.val))}
  have hP : P ∈ 𝓝 ρ₀ := by
    have h1 : Tendsto (fun ρ : Rep g G => matTup ρ.val) (𝓝 ρ₀) (𝓝 (matTup ρ₀.val)) :=
      continuous_matTup_val.tendsto ρ₀
    have h2 : Tendsto (fun ρ : Rep g G => x (matTup ρ.val)) (𝓝 ρ₀) (𝓝 0) := by
      have h3 := hx.continuousAt.tendsto
      rw [hx0] at h3
      exact h3.comp h1
    have hdiag : Tendsto (fun y : Fin e → ℝ => (y, y)) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk continuous_id continuous_id).tendsto' 0 0 rfl
    filter_upwards [h1.eventually hx.eventually_analyticAt,
      (Rep.isEmbedding_val.continuous.tendsto ρ₀).eventually hcov, h2.eventually hsol',
      h2.eventually (hdiag.eventually hinj)] with ρ h3 h4 h5 h6
    obtain ⟨h, h7⟩ := h4
    have h8 : IsTop (tup ρ₀.val (ι (x (matTup ρ.val)))) := fun k hk =>
      (h6 k (funext fun s => by
        change k * _ * k⁻¹ = _
        rw [hk s, mul_inv_cancel_right])).1
    have h9 : FreeGroup.lift (tup ρ₀.val (ι (x (matTup ρ.val)))) (relator g) = 1 := by
      have h10 := ρ.rel
      rw [h7, lift_conjT] at h10
      have h11 : FreeGroup.lift (tup ρ₀.val (ι (x (matTup ρ.val)))) (relator g) = h⁻¹ * 1 * h := by
        rw [← h10]; group
      rw [h11]; group
    have h12 := h5 h9
    refine ⟨?_, (π.analyticAt _).comp h3, h, ?_⟩
    · rw [h7]; exact h8.conjT h
    · apply Rep.val_injective
      change ρ.val = (h • φ (π (x (matTup ρ.val)))).val
      rw [val_smul, hφval _ (by rw [h12]; exact h9), h12]
      exact h7
  -- conjugate parameters agree
  have hpair : ∀ᶠ q : (Fin d → ℝ) × (Fin d → ℝ) in 𝓝 0,
      ∀ h : G, conjT h (tup ρ₀.val (ι (θ q.1))) = tup ρ₀.val (ι (θ q.2)) → θ q.1 = θ q.2 := by
    have h1 : Tendsto (fun q : (Fin d → ℝ) × (Fin d → ℝ) => (θ q.1, θ q.2)) (𝓝 0) (𝓝 0) :=
      (hθt.comp (continuous_fst.tendsto' _ _ rfl)).prodMk_nhds
        (hθt.comp (continuous_snd.tendsto' _ _ rfl))
    exact (h1.eventually hinj).mono fun q hq h hh => (hq h hh).2
  obtain ⟨O₁, hO₁, O₂, hO₂, hOO⟩ := mem_nhds_prod_iff.mp
    (show _ ∈ 𝓝 ((0 : Fin d → ℝ), (0 : Fin d → ℝ)) from hpair)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hφev.and (hcφ.and
    (hθ.eventually_analyticAt.and ((hφt.eventually (interior_mem_nhds.mpr hP)).and
      ((show ∀ᶠ t in 𝓝 0, t ∈ O₁ from hO₁).and (show ∀ᶠ t in 𝓝 0, t ∈ O₂ from hO₂))))))
  have hcont : ContinuousOn (fun ρ : Rep g G => c (matTup ρ.val)) (interior P) := fun ρ hρ' =>
    (ContinuousAt.comp (f := fun ρ : Rep g G => matTup ρ.val) (g := c)
      (interior_subset hρ').2.1.continuousAt continuous_matTup_val.continuousAt).continuousWithinAt
  refine ⟨φ, c, interior P ∩ (fun ρ : Rep g G => c (matTup ρ.val)) ⁻¹' Metric.ball 0 r, r, ?_,
    ⟨mem_interior_iff_mem_nhds.mpr hP, ?_⟩, hφ0⟩
  · refine ⟨hr, hcont.isOpen_inter_preimage isOpen_interior Metric.isOpen_ball,
      ⟨Metric.isOpen_ball, fun s j k t ht => ?_⟩, fun t ht => ?_, fun t ht => (hball t ht).2.1,
      fun ρ hρ' => (interior_subset hρ'.1).1, fun ρ hρ' => (interior_subset hρ'.1).2.1,
      fun ρ hρ' => hρ'.2, fun ρ hρ' => (interior_subset hρ'.1).2.2, ?_⟩
    · have h1 : AnalyticAt ℝ (fun t => toMat (tup ρ₀.val (ι (θ t)) s)) t :=
        AnalyticAt.comp (g := fun y => toMat (tup ρ₀.val (ι y) s)) (f := θ)
          (analyticAt_tup ρ₀.val ι hL s (θ t)) (hball t ht).2.2.1
      have h2 : AnalyticAt ℝ (fun t => toMat ((φ t).val s)) t := by
        refine h1.congr ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
        rw [(hball u hu).1]
      exact analyticAt_iff_entries.mp h2 j k
    · refine ⟨(hball t ht).2.2.2.1, ?_⟩
      change c (matTup (φ t).val) ∈ Metric.ball (0 : Fin d → ℝ) r
      rw [(hball t ht).2.1]; exact ht
    · intro t ht u hu htu
      obtain ⟨h, hh⟩ := CharSpace.mk_eq_mk.mp (show CharSpace.mk (φ u) = CharSpace.mk (φ t) from htu.symm)
      have h1 := congrArg Rep.val hh
      rw [val_smul, (hball t ht).1, (hball u hu).1] at h1
      have h2 : θ t = θ u := hOO (mk_mem_prod (hball t ht).2.2.2.2.1 (hball u hu).2.2.2.2.2) h h1
      have h3 : (φ t).val = (φ u).val := by rw [(hball t ht).1, (hball u hu).1, h2]
      rw [← (hball t ht).2.1, ← (hball u hu).2.1, h3]
  · change c (matTup ρ₀.val) ∈ Metric.ball (0 : Fin d → ℝ) r
    have h1 := hcφ.self_of_nhds
    rw [hφ0] at h1
    rw [h1]; exact Metric.mem_ball_self hr

/-! ### Derivatives of the coordinates -/

/-- The derivative of the matrices of a family, through the tangent cocycles. -/
theorem hasFDerivAt_matTup {ψ : (Fin m → ℝ) → Rep g G} {U : Set (Fin m → ℝ)}
    (h : IsAnalyticFamily ψ U) {t : Fin m → ℝ} (ht : t ∈ U) :
    ∃ D : (Fin m → ℝ) →L[ℝ] (Gen g → Mat n), HasFDerivAt (fun t => matTup (ψ t).val) D t ∧
      ∀ i, D (Pi.single i 1) =
        fun s => tangentCocycle ψ t i (PresentedGroup.of s) * toMat ((ψ t).val s) := by
  refine ⟨ContinuousLinearMap.pi fun s => fderiv ℝ (fun t => toMat ((ψ t).val s)) t,
    hasFDerivAt_pi.mpr fun s => (h.analyticAt ht s).differentiableAt.hasFDerivAt, fun i => ?_⟩
  funext s
  exact fderiv_val s (h.analyticAt ht s).differentiableAt i

namespace IsLocalChart

variable {φ : (Fin d → ℝ) → Rep g G} {c : (Gen g → Mat n) → (Fin d → ℝ)} {N : Set (Rep g G)} {r : ℝ}

/-- Representations with the same character have the same coordinates. -/
theorem coord_eq (H : IsLocalChart φ c N r) {ρ σ : Rep g G} (hρ : ρ ∈ N) (hσ : σ ∈ N)
    (h : CharSpace.mk ρ = CharSpace.mk σ) : c (matTup ρ.val) = c (matTup σ.val) := by
  obtain ⟨k, hk⟩ := H.conj ρ hρ
  obtain ⟨l, hl⟩ := H.conj σ hσ
  refine H.injOn (H.coord_mem ρ hρ) (H.coord_mem σ hσ) ?_
  change CharSpace.mk (φ _) = CharSpace.mk (φ _)
  rw [← CharSpace.mk_smul k, ← hk, ← CharSpace.mk_smul l (φ (c (matTup σ.val))), ← hl, h]

/-- The coordinates do not change along coboundaries. -/
theorem fderiv_coboundary (hL : LieFacts G) (H : IsLocalChart φ c N r) {ρ : Rep g G} (hρ : ρ ∈ N)
    {Y : Mat n} (hY : Y ∈ lieAlg G) :
    fderiv ℝ c (matTup ρ.val) (fun s => (Ad (ρ.val s) Y - Y) * toMat (ρ.val s)) = 0 := by
  let γ : ℝ → Rep g G := fun u => (expG (u • Y) : G) • ρ
  have hγ : ∀ u s, toMat ((γ u).val s) =
      NormedSpace.exp (u • Y) * toMat (ρ.val s) * star (NormedSpace.exp (u • Y)) := fun u s => by
    change toMat (((expG (u • Y) : G) • ρ).val s) = _
    rw [Rep.conj_apply, toMat_mul, toMat_mul, toMat_inv, toMat_expG hL ((lieAlg G).smul_mem u hY)]
  have hγ0 : γ 0 = ρ := by
    change (expG ((0 : ℝ) • Y) : G) • ρ = ρ
    rw [zero_smul, expG_zero hL, one_smul]
  have h1 : ∀ s, HasDerivAt (fun u => toMat ((γ u).val s))
      (-((Ad (ρ.val s) Y - Y) * toMat (ρ.val s))) 0 := by
    intro s
    have h2 := hasDerivAt_exp_smul Y
    have h3 : HasDerivAt (fun u : ℝ => star (NormedSpace.exp (u • Y))) (star Y) 0 :=
      (starL n).hasFDerivAt.comp_hasDerivAt 0 h2
    have h4 := (h2.mul_const (toMat (ρ.val s))).mul h3
    have h5 : HasDerivAt (fun u => toMat ((γ u).val s)) _ 0 :=
      h4.congr_of_eventuallyEq (Eventually.of_forall fun u => hγ u s)
    refine h5.congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, star_one, mul_one, one_mul]
    rw [star_eq_neg hL hY, Ad_apply, sub_mul, mul_assoc (toMat (ρ.val s) * Y), star_mul_toMat, mul_one,
      mul_neg]
    abel
  have h2 : HasDerivAt (fun u => matTup (γ u).val)
      (fun s => -((Ad (ρ.val s) Y - Y) * toMat (ρ.val s))) 0 := hasDerivAt_pi.mpr h1
  have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ N := by
    have h4 : ContinuousAt γ 0 := by
      rw [ContinuousAt, Rep.isEmbedding_val.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro s
      rw [isInducing_toMat.tendsto_nhds_iff]
      exact (h1 s).continuousAt.tendsto
    refine h4.eventually_mem (H.isOpen.mem_nhds ?_)
    rw [hγ0]; exact hρ
  have h4 : HasDerivAt (fun u => c (matTup (γ u).val))
      (fderiv ℝ c (matTup ρ.val) (fun s => -((Ad (ρ.val s) Y - Y) * toMat (ρ.val s)))) 0 := by
    have h5 : HasFDerivAt c (fderiv ℝ c (matTup ρ.val)) (matTup (γ 0).val) := by
      rw [hγ0]; exact (H.analytic ρ hρ).differentiableAt.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := c) (f := fun u => matTup (γ u).val) (0 : ℝ) h5 h2
  have h5 : HasDerivAt (fun u => c (matTup (γ u).val)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (c (matTup ρ.val))).congr_of_eventuallyEq ?_
    filter_upwards [h3] with u hu
    exact H.coord_eq hu hρ (CharSpace.mk_smul _ _)
  have h6 := h4.unique h5
  have h7 : (fun s => -((Ad (ρ.val s) Y - Y) * toMat (ρ.val s))) =
      -(fun s => (Ad (ρ.val s) Y - Y) * toMat (ρ.val s)) := rfl
  rw [h7, map_neg, neg_eq_zero] at h6
  exact h6

/-- The coordinates of an analytic family have the expected derivative. -/
theorem hasFDerivAt_coord (H : IsLocalChart φ c N r) {ψ : (Fin m → ℝ) → Rep g G}
    {U : Set (Fin m → ℝ)} (h : IsAnalyticFamily ψ U) {t : Fin m → ℝ} (ht : t ∈ U) (htN : ψ t ∈ N) :
    ∃ D : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ), HasFDerivAt (fun t => c (matTup (ψ t).val)) D t ∧
      ∀ i, D (Pi.single i 1) = fderiv ℝ c (matTup (ψ t).val)
        (fun s => tangentCocycle ψ t i (PresentedGroup.of s) * toMat ((ψ t).val s)) := by
  obtain ⟨D, hD, hDi⟩ := hasFDerivAt_matTup h ht
  refine ⟨(fderiv ℝ c (matTup (ψ t).val)).comp D, ?_, fun i => ?_⟩
  · exact HasFDerivAt.comp (g := c) (f := fun t => matTup (ψ t).val) t
      (H.analytic _ htN).differentiableAt.hasFDerivAt hD
  · rw [ContinuousLinearMap.comp_apply, hDi]

/-- The tangent cocycles of the chart are dual to the coordinates. -/
theorem fderiv_tangent (H : IsLocalChart φ c N r) {t : Fin d → ℝ} (ht : t ∈ Metric.ball 0 r)
    (i : Fin d) : fderiv ℝ c (matTup (φ t).val)
      (fun s => tangentCocycle φ t i (PresentedGroup.of s) * toMat ((φ t).val s)) = Pi.single i 1 := by
  obtain ⟨D, hD, hDi⟩ := H.hasFDerivAt_coord H.family ht (H.mem t ht)
  have h1 : HasFDerivAt (fun t => c (matTup (φ t).val)) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) t := by
    refine (hasFDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu using H.left_inv u hu
  rw [← hDi i, hD.unique h1]
  rfl

/-- A combination of tangent cocycles that differs from a cocycle by a coboundary has the
same coordinates. -/
theorem coord_sum (hL : LieFacts G) (H : IsLocalChart φ c N r) {ρ : Rep g G} (hρ : ρ ∈ N) {k : ℕ}
    (a : Fin k → ℝ) (z : Fin k → SurfaceGroup g → Mat n) {u : SurfaceGroup g → Mat n} {X : Mat n}
    (hX : X ∈ lieAlg G) (hu : ∀ x, u x = ∑ i, a i • z i x + (Ad (ρ.ev x) X - X)) :
    fderiv ℝ c (matTup ρ.val) (fun s => u (PresentedGroup.of s) * toMat (ρ.val s)) =
      ∑ i, a i • fderiv ℝ c (matTup ρ.val)
        (fun s => z i (PresentedGroup.of s) * toMat (ρ.val s)) := by
  have h1 : (fun s => u (PresentedGroup.of s) * toMat (ρ.val s)) =
      ∑ i, a i • (fun s => z i (PresentedGroup.of s) * toMat (ρ.val s)) +
        fun s => (Ad (ρ.val s) X - X) * toMat (ρ.val s) := by
    funext s
    rw [hu, Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul, ev_of]
    simp only [Pi.smul_apply, smul_mul_assoc]
  rw [h1, map_add, map_sum, H.fderiv_coboundary hL hρ hX, add_zero]
  simp only [map_smul]

end IsLocalChart

end GoldmanDenseOrbits.Chart
