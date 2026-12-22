-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PolyFun

/-!
# The identity theorem for polynomial functions on a connected group

A polynomial function on `G` that vanishes on all exponentials vanishes on `G`: along the curves
`t ↦ h exp (t X)` it is analytic, so the set of points near which it vanishes is open and closed.
-/

@[expose] public noncomputable section

open Matrix Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.GeneralPosition

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

open scoped Matrix.Norms.Operator in
theorem analyticAt_exp_entry (A X : Mat n) (i j : Fin n) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => (A * NormedSpace.exp (t • X)) i j) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => t • X) t := analyticAt_id.smul analyticAt_const
  have h2 : AnalyticAt ℝ (fun t : ℝ => NormedSpace.exp (t • X)) t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (t • X)).comp_of_eq h1 rfl
  have h3 : AnalyticAt ℝ (fun t : ℝ => A * NormedSpace.exp (t • X)) t := analyticAt_const.mul h2
  let L : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun B => B i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (L.analyticAt _).comp h3

/-- Polynomials are analytic along `t ↦ A exp (t X)`. -/
theorem analyticAt_eval (A X : Mat n) (q : MvPolynomial (Fin n × Fin n × Bool) ℝ) (t : ℝ) :
    AnalyticAt ℝ (fun t : ℝ =>
      MvPolynomial.eval (matCoords (A * NormedSpace.exp (t • X))) q) t := by
  have h := AnalyticAt.aeval_mvPolynomial (𝕜 := ℝ) (z := t)
    (f := fun t : ℝ => matCoords (A * NormedSpace.exp (t • X))) ?_ q
  · simpa [MvPolynomial.aeval_eq_eval] using! h
  · rintro ⟨i, j, b⟩
    cases b
    · exact (Complex.reCLM.analyticAt _).comp (analyticAt_exp_entry A X i j t)
    · exact (Complex.imCLM.analyticAt _).comp (analyticAt_exp_entry A X i j t)

theorem continuous_exp_smul (X : Mat n) : Continuous fun t : ℝ => NormedSpace.exp (t • X) := by
  refine continuous_matrix fun i j => ?_
  rw [continuous_iff_continuousAt]
  intro t
  simpa using (analyticAt_exp_entry 1 X i j t).continuousAt

/-- The one-parameter group of a vector of the Lie algebra. -/
theorem exists_curve {X : Mat n} (hX : ∀ t : ℝ, ∃ h : G, toMat h = NormedSpace.exp (t • X)) :
    ∃ c : ℝ → G, Continuous c ∧ ∀ t, toMat (c t) = NormedSpace.exp (t • X) := by
  choose c hc using hX
  refine ⟨c, ?_, hc⟩
  refine Continuous.subtype_mk (f := fun t => (c t : Matrix.unitaryGroup (Fin n) ℂ))
    (Continuous.subtype_mk (f := fun t => toMat (c t)) ?_ _) _
  simpa only [hc] using continuous_exp_smul X

/-- A polynomial function that vanishes near `h` vanishes at `h exp X`. -/
theorem eq_zero_of_eventually {f : G → ℝ} (hf : f ∈ polyFun G) {h k : G}
    (h0 : ∀ᶠ x in 𝓝 h, f x = 0) {X : Mat n}
    (hX : ∀ t : ℝ, ∃ h : G, toMat h = NormedSpace.exp (t • X)) (hk : toMat k = NormedSpace.exp X) :
    f (h * k) = 0 := by
  obtain ⟨q, hq⟩ := mem_polyFun.mp hf
  obtain ⟨c, hc, hc'⟩ := exists_curve hX
  have hf' (t : ℝ) : MvPolynomial.eval (matCoords (toMat h * NormedSpace.exp (t • X))) q =
      f (h * c t) := by
    rw [← hq, toMat_mul, hc']
  have hc0 : c 0 = 1 := Subtype.ext (Subtype.ext (by
    have h1 := hc' 0
    rw [zero_smul, NormedSpace.exp_zero] at h1
    exact h1))
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval
      (matCoords (toMat h * NormedSpace.exp (t • X))) q = 0 := by
    have h2 : Tendsto (fun t => h * c t) (𝓝 0) (𝓝 h) := by
      have := (continuous_const.mul hc).tendsto (x := (0 : ℝ)) (f := fun t => h * c t)
      simpa [hc0] using this
    filter_upwards [h2.eventually h0] with t ht
    rw [hf', ht]
  have h3 : AnalyticOnNhd ℝ (fun t : ℝ =>
      MvPolynomial.eval (matCoords (toMat h * NormedSpace.exp (t • X))) q) univ :=
    fun t _ => analyticAt_eval _ _ _ _
  have h4 := h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h1
    (mem_univ 1)
  have h5 : c 1 = k := Subtype.ext (Subtype.ext (by
    have := hc' 1
    rw [one_smul, ← hk] at this
    exact this))
  simp only [hf', h5] at h4
  exact h4

/-- A polynomial function on a connected group that is not identically zero does not vanish on all
exponentials. -/
theorem exists_exp_ne_zero (hL : LieFacts G) (hconn : ConnectedSpace G) {f : G → ℝ}
    (hf : f ∈ polyFun G) (hne : ∃ h, f h ≠ 0) :
    ∃ X ∈ lieAlg G, ∃ h : G, toMat h = NormedSpace.exp X ∧ f h ≠ 0 := by
  by_contra! hcon
  obtain ⟨V, hV, hVexp⟩ := hL.exp_nhds univ univ_mem
  let Z : Set G := {h | ∀ᶠ x in 𝓝 h, f x = 0}
  have hopen : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed Z := by
    rw [← closure_subset_iff_isClosed]
    intro h hh
    -- a point `y` of `Z` so near to `h` that `y⁻¹ x` is an exponential for all `x` near `h`
    have h1 : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 (h, h)) (𝓝 1) := by
      have := (continuous_fst.inv.mul continuous_snd).tendsto (h, h) (f := fun p : G × G => p.1⁻¹ * p.2)
      simpa using this
    have h2 := h1.eventually hV
    rw [nhds_prod_eq] at h2
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp h2
    obtain ⟨y, hyP, hyZ⟩ := mem_closure_iff_nhds.mp hh _ hP
    show ∀ᶠ x in 𝓝 h, f x = 0
    filter_upwards [hQ] with x hx
    obtain ⟨X, hX, -, hX'⟩ := hVexp _ (hPQ hyP hx)
    have := eq_zero_of_eventually hf hyZ ((hL.mem_iff X).mp hX) hX'
    simpa using this
  have hone : (1 : G) ∈ Z := by
    filter_upwards [hV] with x hx
    obtain ⟨X, hX, -, hX'⟩ := hVexp x hx
    exact hcon X hX x hX'
  have huniv : Z = univ := (show IsClopen Z from ⟨hclosed, hopen⟩).eq_univ ⟨1, hone⟩
  obtain ⟨h, hh⟩ := hne
  have h3 : h ∈ Z := huniv ▸ mem_univ h
  exact hh (h3 : ∀ᶠ x in 𝓝 h, f x = 0).self_of_nhds

end GoldmanDenseOrbits.GeneralPosition
