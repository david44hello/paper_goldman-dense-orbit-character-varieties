-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Local inverses, implicit functions, and null sets under submersions

* `exists_local_inverse`: the analytic inverse function theorem as a statement about functions.
* `exists_implicit`: near a regular zero, the zero set of an analytic map is parametrized by a coordinate
  space, and a linear map gives the coordinates back.
* `null_preimage`: the preimage of a null set under a submersion is null near the point.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace GoldmanDenseOrbits.Chart

section Inverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The analytic inverse function theorem. -/
theorem exists_local_inverse {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : AnalyticAt ℝ f x)
    (hf' : HasFDerivAt f f' x) (hbij : Function.Bijective f') :
    ∃ k : F → E, AnalyticAt ℝ k (f x) ∧ k (f x) = x ∧ (∀ᶠ y in 𝓝 x, k (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), f (k z) = z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective f'.toLinearMap hbij).toContinuousLinearEquiv
  have he : fderiv ℝ f x = (e : E →L[ℝ] F) := by rw [hf'.fderiv]; ext v; rfl
  have hs : HasStrictFDerivAt f (e : E →L[ℝ] F) x := by
    rw [← he]; exact hf.hasStrictFDerivAt
  refine ⟨hs.localInverse f e x, ?_, hs.localInverse_apply_image, hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩
  exact (hs.toOpenPartialHomeomorph f).analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hf he

omit [FiniteDimensional ℝ F] in
/-- The zero set of an analytic map near a regular point is parametrized by a coordinate space. -/
theorem exists_implicit {f : E → F} {f' : E →L[ℝ] F} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (hf' : HasFDerivAt f f' 0) (hsurj : Function.Surjective f') {d : ℕ}
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + d) :
    ∃ (θ : (Fin d → ℝ) → E) (π : E →L[ℝ] (Fin d → ℝ)), AnalyticAt ℝ θ 0 ∧ θ 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, f (θ t) = 0 ∧ π (θ t) = t) ∧ ∀ᶠ x in 𝓝 0, f x = 0 → θ (π x) = x := by
  let L : E →ₗ[ℝ] F := f'.toLinearMap
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrk
  have hker : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_fin_fun]; omega
  let e : LinearMap.ker L ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ hker
  obtain ⟨p, hp⟩ := (LinearMap.ker L).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hp' : ∀ x : LinearMap.ker L, p x = x := fun x => LinearMap.congr_fun hp x
  let π : E →L[ℝ] (Fin d → ℝ) := (e.toLinearMap ∘ₗ p).toContinuousLinearMap
  have hπ : ∀ x : LinearMap.ker L, π x = e x := fun x => congrArg e (hp' x)
  let q : E → F × (Fin d → ℝ) := fun x => (f x, π x)
  have hq : AnalyticAt ℝ q 0 := hf.prod (π.analyticAt 0)
  have hq' : HasFDerivAt q (f'.prod π) 0 := hf'.prodMk π.hasFDerivAt
  have hq0 : q 0 = 0 := by simp [q, h0]
  have hbij : Function.Bijective (f'.prod π) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : f' x = 0 := congrArg Prod.fst hx
      have h2 : π x = 0 := congrArg Prod.snd hx
      have h3 : e ⟨x, h1⟩ = 0 := by rw [← hπ]; exact h2
      exact congrArg Subtype.val (e.map_eq_zero_iff.mp h3)
    · rintro ⟨y, t⟩
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x + (e.symm (t - π x) : LinearMap.ker L), ?_⟩
      have h1 : f' (e.symm (t - π x) : LinearMap.ker L) = 0 := (e.symm (t - π x)).2
      ext1
      · simp
      · simp [hπ]
  obtain ⟨k, hk, hk0, hl, hr⟩ := exists_local_inverse hq hq' hbij
  rw [hq0] at hk hk0 hr
  have hi : AnalyticAt ℝ (fun t : Fin d → ℝ => ((0 : F), t)) 0 := analyticAt_const.prod analyticAt_id
  refine ⟨fun t => k (0, t), π, AnalyticAt.comp (g := k) (f := fun t => ((0 : F), t)) hk hi, hk0, ?_, ?_⟩
  · have h1 : Tendsto (fun t : Fin d → ℝ => ((0 : F), t)) (𝓝 0) (𝓝 0) := hi.continuousAt.tendsto
    filter_upwards [h1.eventually hr] with t ht
    exact ⟨congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  · filter_upwards [hl] with x hx h1
    exact (congrArg k (Prod.ext h1.symm rfl : ((0 : F), π x) = q x)).trans hx

omit [FiniteDimensional ℝ F] in
/-- Linear coordinates on the kernel of a surjective linear map. -/
theorem exists_ker_param (S : E →ₗ[ℝ] F) (hS : Function.Surjective S) :
    ∃ (e : ℕ) (ι : (Fin e → ℝ) →L[ℝ] E), Module.finrank ℝ E = Module.finrank ℝ F + e ∧
      (∀ y, ι y = 0 → y = 0) ∧ (∀ y, S (ι y) = 0) ∧ ∀ z, S z = 0 → ∃ y, ι y = z := by
  have hdim := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hS, finrank_top] at hdim
  let eq : (Fin (Module.finrank ℝ (LinearMap.ker S)) → ℝ) ≃ₗ[ℝ] LinearMap.ker S :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun])
  refine ⟨_, LinearMap.toContinuousLinearMap ((LinearMap.ker S).subtype ∘ₗ eq.toLinearMap), hdim.symm,
    fun y hy => eq.map_eq_zero_iff.mp (Subtype.ext hy), fun y => (eq y).2, fun z hz => ?_⟩
  exact ⟨eq.symm ⟨z, hz⟩, congrArg Subtype.val (eq.apply_symm_apply ⟨z, hz⟩)⟩

end Inverse

section Null

/-- Near a point where the derivative is onto, preimages of null sets are null. -/
theorem null_preimage {m d : ℕ} {σ : (Fin m → ℝ) → (Fin d → ℝ)} {t : Fin m → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ)} (hσ : AnalyticAt ℝ σ t) (hσ' : HasFDerivAt σ L t)
    (hsurj : Function.Surjective L) :
    ∃ U ∈ 𝓝 t, ∀ N : Set (Fin d → ℝ), volume N = 0 → volume (U ∩ σ ⁻¹' N) = 0 := by
  obtain ⟨M, hM⟩ := L.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hM' : ∀ y, L (M y) = y := fun y => LinearMap.congr_fun hM y
  let M' : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) := M.toContinuousLinearMap
  let χ : (Fin m → ℝ) → (Fin m → ℝ) := fun s => s + M' (σ s - L s)
  have hLχ : ∀ s, L (χ s) = σ s := fun s => by
    have h1 : L (M' (σ s - L s)) = σ s - L s := hM' _
    simp only [χ, map_add, h1]; abel
  have hχ : AnalyticAt ℝ χ t :=
    analyticAt_id.add ((M'.analyticAt _).comp (hσ.sub (L.analyticAt _)))
  have hχ' : HasFDerivAt χ (ContinuousLinearMap.id ℝ _) t := by
    have h1 : HasFDerivAt χ (ContinuousLinearMap.id ℝ _ + M'.comp (L - L)) t :=
      (hasFDerivAt_id t).add (M'.hasFDerivAt.comp t (hσ'.sub L.hasFDerivAt))
    simpa using h1
  obtain ⟨k, hk, -, hl, -⟩ := exists_local_inverse hχ hχ' Function.bijective_id
  have hd : ∀ᶠ z in 𝓝 (χ t), DifferentiableAt ℝ k z :=
    hk.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  refine ⟨_, hl.and (hχ.continuousAt.eventually hd), fun N hN => ?_⟩
  -- the preimage under the linear map is null
  have h1 : volume (L ⁻¹' N) = 0 := by
    have h2 := (ae_comp_linearMap_mem_iff (L := L.toLinearMap) volume volume hsurj
      (measurableSet_toMeasurable volume N).compl).mpr (by
        rw [ae_iff]; simpa using hN)
    rw [ae_iff] at h2
    refine measure_mono_null (fun s hs => ?_) h2
    simpa using subset_toMeasurable volume N hs
  let D : Set (Fin m → ℝ) := {z | DifferentiableAt ℝ k z}
  have h3 : volume (k '' (D ∩ L ⁻¹' N)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => hz.1.differentiableWithinAt) (measure_mono_null inter_subset_right h1)
  refine measure_mono_null ?_ h3
  rintro s ⟨⟨h4, h5⟩, h6⟩
  exact ⟨χ s, ⟨h5, by rw [mem_preimage, hLχ]; exact h6⟩, h4⟩

end Null

end GoldmanDenseOrbits.Chart
