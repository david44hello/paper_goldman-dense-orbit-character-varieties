-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Zero sets of analytic functions are null sets

A real analytic function on a connected open set of `ℝ^d` that is not identically zero vanishes only on
a set of Lebesgue measure zero.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GoldmanDenseOrbits.Positive

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The zeros of an analytic function of one variable on a preconnected set. -/
theorem volume_zeros_line {f : ℝ → F} {I : Set ℝ} (hI : IsPreconnected I) (hf : AnalyticOnNhd ℝ f I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hne : f s₀ ≠ 0) : volume {s ∈ I | f s = 0} = 0 := by
  refine measure_null_of_locally_null _ fun s hs => ?_
  rcases (hf s hs.1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hI hs.1 h hs₀) hne
  · refine ⟨{s ∈ I | f s = 0} ∩ {s}, ?_, measure_mono_null inter_subset_right (by simp)⟩
    rw [eventually_nhdsWithin_iff] at h
    refine mem_nhdsWithin_iff_eventually.mpr ?_
    filter_upwards [h] with t ht htI
    exact ⟨htI, by_contra fun hts => ht hts htI.2⟩

variable {d : ℕ}

/-- The local form: near every point the zero set is null. -/
theorem volume_zeros_ball {f : (Fin d → ℝ) → F} {y : Fin d → ℝ} {r : ℝ}
    (hf : AnalyticOnNhd ℝ f (Metric.ball y r)) (hy : f y ≠ 0) :
    ∃ s ∈ Ioo (1 / 2 : ℝ) 1, volume {w ∈ Metric.ball y (s * r) | f w = 0} = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨3 / 4, by norm_num, ?_⟩
    rw [Metric.ball_eq_empty.mpr (by nlinarith)]
    simp
  let h : ℝ × (Fin d → ℝ) → (Fin d → ℝ) := fun p => y + p.1 • (p.2 - y)
  have hcont : Continuous h := by fun_prop
  let O : Set (ℝ × (Fin d → ℝ)) := Ioo (1 / 2 : ℝ) 1 ×ˢ Metric.ball y r
  have hO : IsOpen O := isOpen_Ioo.prod Metric.isOpen_ball
  have hmaps : ∀ (s : ℝ) (z), s ∈ Icc (0 : ℝ) 1 → z ∈ Metric.ball y r →
      y + s • (z - y) ∈ Metric.ball y r := by
    intro s z hs hz
    exact (convex_ball y r).add_smul_sub_mem (Metric.mem_ball_self hr) hz hs
  have hfc : ContinuousOn (fun p => f (h p)) O :=
    hf.continuousOn.comp hcont.continuousOn fun p hp => hmaps _ _ ⟨by linarith [hp.1.1], hp.1.2.le⟩ hp.2
  let S : Set (ℝ × (Fin d → ℝ)) := O ∩ {p | f (h p) = 0}
  have hS : MeasurableSet S := by
    have h1 : S = O \ (O ∩ (fun p => f (h p)) ⁻¹' {0}ᶜ) := by
      ext p
      change p ∈ O ∧ f (h p) = 0 ↔ p ∈ O ∧ ¬ (p ∈ O ∧ ¬ f (h p) = 0)
      tauto
    rw [h1]
    exact hO.measurableSet.diff (hfc.isOpen_inter_preimage hO isOpen_compl_singleton).measurableSet
  have hzero : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)]
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ Metric.ball y r
    · have hline : AnalyticOnNhd ℝ (fun s : ℝ => f (y + s • (z - y))) (Icc 0 1) := by
        intro s hs
        refine (hf _ (hmaps s z hs hz)).comp_of_eq ?_ rfl
        fun_prop
      have h2 := volume_zeros_line isPreconnected_Icc hline (s₀ := 0) (by simp) (by simpa using hy)
      refine measure_mono_null ?_ h2
      rintro s ⟨⟨hs1, -⟩, hs2⟩
      exact ⟨⟨by linarith [hs1.1], hs1.2.le⟩, hs2⟩
    · have : (fun x => (x, z)) ⁻¹' S = ∅ := by
        ext s
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact fun hs => hz hs.1.2
      simp [this]
  rw [Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)] at hzero
  have hex : ∃ s ∈ Ioo (1 / 2 : ℝ) 1, volume (Prod.mk s ⁻¹' S) = 0 := by
    by_contra hcon
    push Not at hcon
    have h3 : Ioo (1 / 2 : ℝ) 1 ⊆ {s | ¬ volume (Prod.mk s ⁻¹' S) = 0} := hcon
    have h4 := measure_mono_null h3 (ae_iff.mp hzero)
    rw [Real.volume_Ioo] at h4
    norm_num at h4
  obtain ⟨s, hs, hs0⟩ := hex
  have hspos : 0 < s := by linarith [hs.1]
  refine ⟨s, hs, ?_⟩
  have h5 : {w ∈ Metric.ball y (s * r) | f w = 0} ⊆
      AffineMap.homothety y s '' (Prod.mk s ⁻¹' S) := by
    rintro w ⟨hw, hfw⟩
    have h6 : y + s • ((y + s⁻¹ • (w - y)) - y) = w := by
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
      abel
    refine ⟨y + s⁻¹ • (w - y), ⟨⟨hs, ?_⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hspos]
      exact hw
    · change f (y + s • ((y + s⁻¹ • (w - y)) - y)) = 0
      rw [h6, hfw]
    · rw [AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [add_comm]
      exact h6
  refine measure_mono_null h5 ?_
  rw [Measure.addHaar_image_homothety, hs0, mul_zero]

/-- **Zero sets are null.** -/
theorem ae_ne_zero_of_analytic {f : (Fin d → ℝ) → F} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : AnalyticOnNhd ℝ f U) {t₀ : Fin d → ℝ} (ht₀ : t₀ ∈ U)
    (hne : f t₀ ≠ 0) : ∀ᵐ t ∂volume.restrict U, f t ≠ 0 := by
  rw [ae_restrict_iff' hU.measurableSet, ae_iff]
  have h1 : {t | ¬ (t ∈ U → f t ≠ 0)} = {t ∈ U | f t = 0} := by ext t; simp
  rw [h1]
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx.1
  have hex : ∃ y ∈ Metric.ball x (r / 4), f y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : f =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds x (by positivity)) hcon
    exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx.1 h2 ht₀)
  obtain ⟨y, hy, hfy⟩ := hex
  have hsub : Metric.ball y (r / 2) ⊆ U := by
    refine (Metric.ball_subset_ball' ?_).trans hball
    have := Metric.mem_ball.mp hy
    linarith
  obtain ⟨s, hs, h0⟩ := volume_zeros_ball (hf.mono hsub) hfy
  refine ⟨{t ∈ U | f t = 0} ∩ Metric.ball y (s * (r / 2)), ?_, measure_mono_null ?_ h0⟩
  · refine inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds ?_)
    rw [Metric.mem_ball, dist_comm]
    have := Metric.mem_ball.mp hy
    nlinarith [hs.1]
  · rintro t ⟨⟨-, ht⟩, htb⟩
    exact ⟨htb, ht⟩

/-- A property that holds almost everywhere on an open set holds on a dense subset of it. -/
theorem mem_closure_of_ae {U : Set (Fin d → ℝ)} (hU : IsOpen U) {p : (Fin d → ℝ) → Prop}
    (hp : ∀ᵐ t ∂volume.restrict U, p t) {t : Fin d → ℝ} (ht : t ∈ U) :
    t ∈ closure {s ∈ U | p s} := by
  rw [mem_closure_iff]
  intro O hO htO
  by_contra hcon
  rw [ae_restrict_iff' hU.measurableSet, ae_iff] at hp
  have h1 : O ∩ U ⊆ {a | ¬ (a ∈ U → p a)} := by
    intro a ha hpa
    exact hcon ⟨a, ha.1, ha.2, hpa ha.2⟩
  exact ((hO.inter hU).measure_pos volume ⟨t, htO, ht⟩).ne' (measure_mono_null h1 hp)

end GoldmanDenseOrbits.Positive
