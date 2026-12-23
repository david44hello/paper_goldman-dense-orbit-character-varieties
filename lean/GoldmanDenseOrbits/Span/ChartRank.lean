-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# The dimension of the cohomology and relations between invariant polynomials

If any `r + 1` invariant polynomials satisfy a polynomial relation on the component of `ρ`, then the
cohomology at `ρ` has dimension at most `r`. Otherwise, in a chart, the differentials of all invariant
polynomials have rank less than the dimension. Where the rank is maximal there is a curve along which
all invariant polynomials are constant. They separate characters and the chart is injective, a
contradiction.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace GoldmanDenseOrbits.Span

/-! ### Analytic functions of several variables -/

section Analytic

/-- Linearly independent functionals form a surjective map. -/
theorem range_pi_eq_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {l : Fin k → (E →L[ℝ] ℝ)} (h : LinearIndependent ℝ l) :
    (ContinuousLinearMap.pi l : E →L[ℝ] (Fin k → ℝ)).range = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf0
  have h1 : ∑ i, (f fun j => if i = j then 1 else 0) • l i = 0 := by
    ext v
    have h2 : f (fun j => l j v) = 0 := hle ⟨v, rfl⟩
    rw [LinearMap.pi_apply_eq_sum_univ f] at h2
    simp only [smul_eq_mul] at h2
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ h2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := Fintype.linearIndependent_iff.mp h _ h1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ f]
  simp [h2]

variable {d m : ℕ} {U : Set (Fin d → ℝ)} {f : Fin m → (Fin d → ℝ) → ℝ}

theorem hasStrictFDerivAt_family (hf : ∀ j, AnalyticOnNhd ℝ (f j) U) {s : Fin d → ℝ} (hs : s ∈ U) :
    HasStrictFDerivAt (fun x j => f j x) (ContinuousLinearMap.pi fun j => fderiv ℝ (f j) s) s :=
  hasStrictFDerivAt_pi'.mpr fun j => (hf j s hs).hasStrictFDerivAt

/-- Functions satisfying a polynomial relation have dependent differentials. -/
theorem not_linearIndependent_of_relation (hU : IsOpen U) (hf : ∀ j, AnalyticOnNhd ℝ (f j) U)
    {Q : MvPolynomial (Fin m) ℝ} (hQ0 : Q ≠ 0) (hQ : ∀ x ∈ U, MvPolynomial.eval (fun j => f j x) Q = 0)
    {s : Fin d → ℝ} (hs : s ∈ U) : ¬ LinearIndependent ℝ fun j => fderiv ℝ (f j) s := by
  intro hli
  have h1 := (hasStrictFDerivAt_family hf hs).map_nhds_eq_of_surj (range_pi_eq_top hli)
  have h2 : {y : Fin m → ℝ | MvPolynomial.eval y Q = 0} ∈ 𝓝 fun j => f j s := by
    rw [← h1, mem_map]
    filter_upwards [hU.mem_nhds hs] with x hx
    exact hQ x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h2
  apply hQ0
  refine MvPolynomial.funext_set (fun j => Metric.ball (f j s) ε)
    (fun j => infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hε)) fun x hx => ?_
  rw [map_zero]
  refine hball ?_
  rw [ball_pi _ hε]
  exact hx

/-- If there are fewer functions than variables and their differentials are independent, there is a curve
on which the functions are constant. -/
theorem exists_level_curve (hf : ∀ j, AnalyticOnNhd ℝ (f j) U) {s : Fin d → ℝ} (hs : s ∈ U)
    (hli : LinearIndependent ℝ fun j => fderiv ℝ (f j) s) (hmd : m < d) :
    ∃ γ : ℝ → Fin d → ℝ, γ 0 = s ∧ (∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ τ) ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), ∀ j, f j (γ τ) = f j s) ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ = s → τ = 0 := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi fun j => fderiv ℝ (f j) s
  have hLr : LinearMap.range (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = ⊤ := range_pi_eq_top hli
  obtain ⟨R', hR'⟩ := (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)).exists_rightInverse_of_surjective hLr
  let R : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) := R'.toContinuousLinearMap
  have hLR : ∀ y, L (R y) = y := fun y => LinearMap.congr_fun hR' y
  obtain ⟨v, hv0, hv⟩ : ∃ v, v ≠ 0 ∧ L v = 0 := by
    have h1 : LinearMap.ker (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hmd)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    exact ⟨v, hv0, hv⟩
  let F : (Fin d → ℝ) → Fin m → ℝ := fun x j => f j x
  let Φ : (Fin d → ℝ) → Fin d → ℝ := fun x => x - R (L x) + R (F x)
  have hLΦ : ∀ x, L (Φ x) = F x := fun x => by simp only [Φ, map_add, map_sub, hLR]; abel
  have hFan : AnalyticAt ℝ F s := analyticAt_pi_iff.mpr fun j => hf j s hs
  have hΦan : AnalyticAt ℝ Φ s :=
    (analyticAt_id.sub ((R.analyticAt _).comp (L.analyticAt _))).add ((R.analyticAt _).comp hFan)
  have hΦd : HasFDerivAt Φ
      (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) s := by
    have h1 : HasFDerivAt F L s := (hasStrictFDerivAt_family hf hs).hasFDerivAt
    have h2 := ((hasFDerivAt_id s).sub (R.hasFDerivAt.comp s L.hasFDerivAt)).add
      (R.hasFDerivAt.comp s h1)
    refine h2.congr_fderiv ?_
    ext1 x
    simp
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hΦc : ContDiffAt ℝ ω Φ s := hΦan.contDiffAt
  let I := hΦc.localInverse hΦd hω
  have hI0 : I (Φ s) = s := hΦc.localInverse_apply_image hΦd hω
  have hIan : AnalyticAt ℝ I (Φ s) := (hΦc.to_localInverse hΦd hω).analyticAt
  have hIinv : ∀ᶠ y in 𝓝 (Φ s), Φ (I y) = y :=
    (hΦc.hasStrictFDerivAt' hΦd hω).eventually_right_inverse
  let c : ℝ → Fin d → ℝ := fun τ => Φ s + τ • v
  have hc0 : c 0 = Φ s := by simp [c]
  have hcd : Differentiable ℝ c := (differentiable_const _).add (differentiable_id.smul_const v)
  have hct : Tendsto c (𝓝 0) (𝓝 (Φ s)) := by
    have h1 := hcd.continuous.tendsto 0
    rwa [hc0] at h1
  refine ⟨fun τ => I (c τ), by simp only [hc0, hI0], ?_, ?_, ?_⟩
  · filter_upwards [hct.eventually hIan.eventually_analyticAt] with τ hτ
    exact DifferentiableAt.comp τ hτ.differentiableAt (hcd τ)
  · filter_upwards [hct.eventually hIinv] with τ hτ j
    have h1 : F (I (c τ)) = F s := by
      rw [← hLΦ, ← hLΦ, hτ]
      simp [c, hv]
    exact congrFun h1 j
  · filter_upwards [hct.eventually hIinv] with τ hτ h1
    rw [h1] at hτ
    have h2 : τ • v = 0 := by
      have h3 : Φ s + τ • v = Φ s := hτ.symm
      simpa using h3
    exact (smul_eq_zero.mp h2).resolve_right hv0

end Analytic

/-! ### The dimension bound -/

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- A polynomial in the coordinates is analytic along an analytic family. -/
theorem analyticAt_eval_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → Rep g G} {t : E} (h : ∀ s i j, AnalyticAt ℝ (fun y => toMat ((φ y).val s) i j) t)
    (p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (coords (φ y)) p) t := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    obtain ⟨s, i, j, _ | _⟩ := x
    · exact (Complex.reCLM.analyticAt _).comp (h s i j)
    · exact (Complex.imCLM.analyticAt _).comp (h s i j)

/-- The characters of a connected analytic family lie in one component. -/
theorem mk_mem_connectedComponent {d : ℕ} {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)}
    (hφ : ∀ s j k, AnalyticOnNhd ℝ (fun t => toMat ((φ t).val s) j k) U) (hc : IsPreconnected U)
    {t s : Fin d → ℝ} (ht : t ∈ U) (hs : s ∈ U) :
    CharSpace.mk (φ s) ∈ connectedComponent (CharSpace.mk (φ t)) := by
  have h1 : ContinuousOn φ U := by
    rw [Rep.isEmbedding_val.continuousOn_iff, continuousOn_pi]
    intro e
    rw [(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding (toMat : G → Mat n)).continuousOn_iff]
    refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun k => ?_
    exact (hφ e j k).continuousOn
  have h2 : IsPreconnected ((fun t => CharSpace.mk (φ t)) '' U) :=
    hc.image _ (CharSpace.continuous_mk.comp_continuousOn h1)
  exact h2.subset_connectedComponent (mem_image_of_mem _ ht) (mem_image_of_mem _ hs)

/-- **The dimension bound.** -/
theorem finrank_le_of_relations (hC : ChartFacts g G) (hP : PolynomialFacts g G) {ρ : Rep g G}
    (htop : CharSpace.mk ρ ∈ topStratum G) {r : ℕ}
    (hrel : ∀ p : Fin (r + 1) → MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ,
      (∀ j, IsInvariantPoly (g := g) G (p j)) → ∃ Q : MvPolynomial (Fin (r + 1)) ℝ, Q ≠ 0 ∧
        ∀ σ : Rep g G, CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ) →
          MvPolynomial.eval (fun j => MvPolynomial.eval (coords σ) (p j)) Q = 0) :
    Module.finrank ℝ (H1 ρ) ≤ r := by
  obtain ⟨d, φ, U, t₀, hφ, hUc, ht₀, rfl, -⟩ := hC.exists_chart ρ htop
  have hd : Module.finrank ℝ (H1 (φ t₀)) = d := by
    obtain ⟨z, -, hli, hsp⟩ := hφ.basis t₀ ht₀
    simpa using Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
  rw [hd]
  by_contra hlt
  push Not at hlt
  let F : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ → (Fin d → ℝ) → ℝ := fun p t =>
    MvPolynomial.eval (coords (φ t)) p
  have hF : ∀ p, AnalyticOnNhd ℝ (F p) U := fun p t ht =>
    analyticAt_eval_coords (fun s i j => hφ.analytic s i j t ht) p
  -- `r + 1` differentials are dependent
  have hdep : ∀ s ∈ U, ∀ p : Fin (r + 1) → MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ,
      (∀ j, IsInvariantPoly (g := g) G (p j)) → ¬ LinearIndependent ℝ fun j => fderiv ℝ (F (p j)) s := by
    intro s hs p hp
    obtain ⟨Q, hQ0, hQ⟩ := hrel p hp
    exact not_linearIndependent_of_relation hφ.isOpen (fun j => hF (p j)) hQ0
      (fun x hx => hQ _ (mk_mem_connectedComponent hφ.analytic hUc.isPreconnected ht₀ hx)) hs
  let S : Set ℕ := {k | ∃ s ∈ U, ∃ q : Fin k → MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ,
    (∀ j, IsInvariantPoly (g := g) G (q j)) ∧ LinearIndependent ℝ fun j => fderiv ℝ (F (q j)) s}
  have hSb : ∀ k ∈ S, k ≤ r := by
    rintro k ⟨s, hs, q, hq, hli⟩
    by_contra hk
    push Not at hk
    exact hdep s hs (fun j => q (Fin.castLE hk j)) (fun j => hq _)
      (hli.comp (Fin.castLE hk) (Fin.castLE_injective hk))
  have hS0 : S.Nonempty := ⟨0, t₀, ht₀, Fin.elim0, fun j => j.elim0, linearIndependent_empty_type⟩
  have hSm := Nat.sSup_mem hS0 ⟨r, hSb⟩
  obtain ⟨s, hs, q, hq, hli⟩ := hSm
  have hmax : ∀ k ∈ S, k ≤ sSup S := fun k hk => le_csSup ⟨r, hSb⟩ hk
  have hkd : sSup S < d := (hSb _ (Nat.sSup_mem hS0 ⟨r, hSb⟩)).trans_lt hlt
  generalize sSup S = k at q hq hli hmax hkd
  -- near `s` the differentials of all invariant polynomials are combinations of those of the `q j`
  have hnear : ∀ᶠ x in 𝓝 s, x ∈ U ∧ LinearIndependent ℝ fun j => fderiv ℝ (F (q j)) x := by
    refine (hφ.isOpen.eventually_mem hs).and ?_
    have h1 : ContinuousAt (fun x j => fderiv ℝ (F (q j)) x) s :=
      continuousAt_pi.mpr fun j => (hF (q j) s hs).fderiv.continuousAt
    exact h1.eventually (isOpen_setOfPred_linearIndependent.eventually_mem hli)
  obtain ⟨γ, hγ0, hγd, hγc, hγi⟩ := exists_level_curve (fun j => hF (q j)) hs hli hkd
  have hγt : Tendsto γ (𝓝 0) (𝓝 s) := by
    have h1 := hγd.self_of_nhds.continuousAt.tendsto
    rwa [hγ0] at h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hγd.and (hγc.and (hγi.and (hγt.eventually hnear))))
  have hconst : ∀ p, IsInvariantPoly (g := g) G p → ∀ τ ∈ Metric.ball (0 : ℝ) ε,
      F p (γ τ) = F p s := by
    intro p hp τ hτ
    have h1 : ∀ τ ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (fun τ => F p (γ τ)) 0 τ := by
      intro τ hτ
      obtain ⟨hd1, -, -, hU1, hli1⟩ := hball τ hτ
      have h2 : fderiv ℝ (F p) (γ τ) ∈ Submodule.span ℝ (range fun j => fderiv ℝ (F (q j)) (γ τ)) := by
        by_contra hnot
        have h3 : k + 1 ∈ S := by
          refine ⟨γ τ, hU1, Fin.cons p q, fun j => ?_, ?_⟩
          · refine Fin.cases ?_ (fun j => ?_) j
            · simpa using hp
            · simpa using hq j
          · have h4 : (fun j : Fin (k + 1) => fderiv ℝ (F ((Fin.cons p q :
                Fin (k + 1) → MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) j)) (γ τ)) =
                Fin.cons (fderiv ℝ (F p) (γ τ)) fun j => fderiv ℝ (F (q j)) (γ τ) := by
              funext j
              refine Fin.cases ?_ (fun j => ?_) j <;> simp
            rw [h4]
            exact linearIndependent_finCons.mpr ⟨hli1, hnot⟩
        have h5 := hmax _ h3
        omega
      have h3 : ∀ p', HasDerivAt (fun τ => F p' (γ τ)) (fderiv ℝ (F p') (γ τ) (deriv γ τ)) τ :=
        fun p' => (hF p' _ hU1).differentiableAt.hasFDerivAt.comp_hasDerivAt τ hd1.hasDerivAt
      have h4 : ∀ j, fderiv ℝ (F (q j)) (γ τ) (deriv γ τ) = 0 := by
        intro j
        have h5 : (fun τ => F (q j) (γ τ)) =ᶠ[𝓝 τ] fun _ => F (q j) s := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hτ] with τ' hτ'
          exact (hball τ' hτ').2.1 j
        exact (h3 (q j)).unique ((hasDerivAt_const τ _).congr_of_eventuallyEq h5)
      have h5 : fderiv ℝ (F p) (γ τ) (deriv γ τ) = 0 := by
        have h6 : Submodule.span ℝ (range fun j => fderiv ℝ (F (q j)) (γ τ)) ≤
            LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ (deriv γ τ) :
              ((Fin d → ℝ) →L[ℝ] ℝ) →ₗ[ℝ] ℝ) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact h4 j
        exact h6 h2
      have h6 := h3 p
      rwa [h5] at h6
    have h2 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) ε).isPreconnected
      (fun τ hτ => (h1 τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => (h1 τ hτ).deriv)
      hτ (Metric.mem_ball_self hε)
    simpa only [hγ0] using h2
  -- so the curve is constant
  have hhalf : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨-, -, hinj, hU1, -⟩ := hball _ hhalf
  have h1 : CharSpace.mk (φ (γ (ε / 2))) = CharSpace.mk (φ s) := by
    by_contra hne
    obtain ⟨p, hp, hpne⟩ := hP.separate _ _ hne
    exact hpne (hconst p hp _ hhalf)
  have h2 := hinj (hφ.injOn hU1 hs h1)
  linarith

end GoldmanDenseOrbits.Span
