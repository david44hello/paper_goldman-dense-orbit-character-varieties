-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.TorusParam
public import GoldmanDenseOrbits.Span.LocalConj
public import GoldmanDenseOrbits.Span.AlgMatrix

/-!
# Families of twisting elements

Let `M t` be an analytic algebraic family in `G` which is generic at `t₀`. Near `t₀` there is an analytic
algebraic family `Z (t, u)` of elements commuting with `M t`. For every generic `M t` the values
`Z (t, u)` which are powers of `M t` occur for a dense set of `u`, and every power of `M t` is a limit of
values `Z (t, u)`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem dense_cos_ne_zero : Dense {x : ℝ | Real.cos (x / 2) ≠ 0} := by
  have h1 : {x : ℝ | Real.cos (x / 2) ≠ 0} = (Set.range fun k : ℤ => (2 * k + 1) * Real.pi)ᶜ := by
    ext x
    rw [mem_ofPred_eq, mem_compl_iff, not_iff_not, Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by simp only; linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by simp only at hk; linarith⟩
  rw [h1]
  exact (Set.countable_range _).dense_compl ℝ

theorem dense_cos_ne_zero' {J : Type} [Fintype J] : Dense {θ : J → ℝ | ∀ j, Real.cos (θ j / 2) ≠ 0} := by
  have h1 := dense_pi (univ : Set J) (s := fun _ => {x : ℝ | Real.cos (x / 2) ≠ 0})
    fun j _ => dense_cos_ne_zero
  convert h1 using 1
  ext θ
  simp

section Param

variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J]

/-- Combinations of the integral vectors, as exponentials. -/
theorem SpecDec.exp_sum_weight {A : Mat n} (S : SpecDec A W) (m : J → W → ℤ) (θ : J → ℝ) :
    NormedSpace.exp (∑ j, θ j • S.weight m j) =
      S.comb fun w => ∏ j, Complex.exp (θ j * Complex.I) ^ m j w := by
  have h1 : ∑ j, θ j • S.weight m j = S.comb fun w => ∑ j, (m j w : ℂ) * (θ j * Complex.I) := by
    have h2 : (fun w => ∑ j, (m j w : ℂ) * (θ j * Complex.I)) =
        ∑ j, (θ j : ℂ) • fun w => (m j w : ℂ) * Complex.I := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact (Complex.coe_smul (θ j) (S.weight m j)).symm
  rw [h1, S.exp_comb]
  congr 1
  funext w
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => Complex.exp_int_mul _ _

/-- The rational parametrization of the torus. -/
def SpecDec.torusMat {A : Mat n} (S : SpecDec A W) (m : J → W → ℤ) (u : J → ℝ) : Mat n :=
  S.comb fun w => ∏ j, zeta (u j) ^ m j w

theorem SpecDec.torusMat_tan {A : Mat n} (S : SpecDec A W) (m : J → W → ℤ) {θ : J → ℝ}
    (h : ∀ j, Real.cos (θ j / 2) ≠ 0) :
    S.torusMat m (fun j => Real.tan (θ j / 2)) = NormedSpace.exp (∑ j, θ j • S.weight m j) := by
  rw [S.exp_sum_weight, torusMat]
  congr 1
  funext w
  exact Finset.prod_congr rfl fun j _ => by rw [zeta_tan (h j)]

theorem SpecDec.torusMat_eq_exp {A : Mat n} (S : SpecDec A W) (m : J → W → ℤ) (u : J → ℝ) :
    S.torusMat m u = NormedSpace.exp (∑ j, (2 * Real.arctan (u j)) • S.weight m j) := by
  have h : ∀ j, 2 * Real.arctan (u j) / 2 = Real.arctan (u j) := fun j => by ring
  rw [← S.torusMat_tan m (fun j => by rw [h]; exact (Real.cos_arctan_pos _).ne')]
  congr 1
  funext j
  rw [h, Real.tan_arctan]

variable {h : G} (S : SpecDec (toMat h) W) {m : J → W → ℤ}
    (hm : Submodule.span ℝ (Set.range (S.weight m)) = fixAlg h)

include hm

theorem sum_weight_mem (θ : J → ℝ) : ∑ j, θ j • S.weight m j ∈ fixAlg h := by
  rw [← hm]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The coordinates on the fixed Lie space. -/
def coordLie : (J → ℝ) →ₗ[ℝ] fixAlg h :=
  (Fintype.linearCombination ℝ (S.weight m)).codRestrict (fixAlg h) fun θ => by
    rw [Fintype.linearCombination_apply]
    exact sum_weight_mem S hm θ

theorem coordLie_coe (θ : J → ℝ) : (coordLie S hm θ : Mat n) = ∑ j, θ j • S.weight m j := rfl

theorem coordLie_surjective : Function.Surjective (coordLie S hm) := by
  rintro ⟨X, hX⟩
  have h1 : X ∈ LinearMap.range (Fintype.linearCombination ℝ (S.weight m)) := by
    rw [Fintype.range_linearCombination, hm]
    exact hX
  obtain ⟨θ, hθ⟩ := h1
  exact ⟨θ, Subtype.ext hθ⟩

theorem exists_torusElt (hg : IsGenericElt h) (u : J → ℝ) :
    ∃ k ∈ cyc h, toMat k = S.torusMat m u := by
  rw [S.torusMat_eq_exp]
  exact hg.exists_exp (sum_weight_mem S hm _)

/-- If `s` generates a dense subgroup of the torus, then its powers occur for a dense set of
parameters. -/
theorem dense_param_powers (hL : LieFacts G) (hg : IsGenericElt h) {E : (J → ℝ) → G}
    (hE : ∀ u, toMat (E u) = S.torusMat m u) (hEm : ∀ u, E u ∈ cyc h) {s : G} (hs : s ∈ cyc h)
    (hsd : cyc h ≤ cyc s) : Dense {u | E u ∈ Subgroup.zpowers s} := by
  intro u₀
  rw [mem_closure_iff_nhds]
  intro O hO
  let θ₀ : J → ℝ := fun j => 2 * Real.arctan (u₀ j)
  have hθ : ∀ j, θ₀ j / 2 = Real.arctan (u₀ j) := fun j => by simp only [θ₀]; ring
  have hcos : ∀ j, Real.cos (θ₀ j / 2) ≠ 0 := fun j => by
    rw [hθ]; exact (Real.cos_arctan_pos _).ne'
  let τ : (J → ℝ) → J → ℝ := fun δ j => (θ₀ j + δ j) / 2
  have hτ : Continuous τ := continuous_pi fun j =>
    (continuous_const.add (continuous_apply j)).div_const 2
  have hτ0 : ∀ j, τ 0 j = θ₀ j / 2 := fun j => by simp [τ]
  have hN1 : ∀ᶠ δ in 𝓝 (0 : J → ℝ), (fun j => Real.tan (τ δ j)) ∈ O := by
    have h1 : ContinuousAt (fun δ : J → ℝ => fun j => Real.tan (τ δ j)) 0 := by
      refine continuousAt_pi.mpr fun j => ?_
      refine ContinuousAt.comp (g := Real.tan) (f := fun δ : J → ℝ => τ δ j) ?_
        ((continuous_apply j).comp hτ).continuousAt
      exact Real.continuousAt_tan.mpr (by rw [hτ0]; exact hcos j)
    refine h1.eventually_mem ?_
    have h2 : (fun j => Real.tan (τ 0 j)) = u₀ := by
      funext j
      rw [hτ0, hθ, Real.tan_arctan]
    rwa [h2]
  have hN2 : ∀ᶠ δ in 𝓝 (0 : J → ℝ), ∀ j, Real.cos (τ δ j) ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    have h1 : Continuous fun δ : J → ℝ => Real.cos (τ δ j) :=
      Real.continuous_cos.comp ((continuous_apply j).comp hτ)
    exact h1.continuousAt.eventually_ne (by rw [hτ0]; exact hcos j)
  have hopen : IsOpenMap (coordLie S hm) :=
    (coordLie S hm).isOpenMap_of_finiteDimensional (coordLie_surjective S hm)
  have h1 := hopen.image_mem_nhds (hN1.and hN2)
  rw [map_zero, nhds_subtype_eq_comap, mem_comap] at h1
  obtain ⟨U, hU, hsub⟩ := h1
  obtain ⟨V, hV, hV'⟩ := exists_log_near_one hL h hU
  have h2 : {g : G | (E u₀)⁻¹ * g ∈ V} ∈ 𝓝 (E u₀) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨g, hgV, hgs⟩ := mem_closure_iff_nhds.mp (hsd (hEm u₀)) _ h2
  have hgh : g ∈ cyc h := (Subgroup.zpowers_le.mpr hs) hgs
  obtain ⟨X, hX, hXU, hXe⟩ := hV' _ hgV
    (cyc_comm (self_mem_cyc h) (mul_mem (inv_mem (hEm u₀)) hgh))
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ⟩ := hsub (show (⟨X, hX⟩ : fixAlg h) ∈ _ from hXU)
  refine ⟨fun j => Real.tan (τ δ j), hδ1, ?_⟩
  have h3 : E (fun j => Real.tan (τ δ j)) = g := by
    apply toMat_injective
    have h4 : g = E u₀ * ((E u₀)⁻¹ * g) := by group
    have h5 : X = ∑ j, δ j • S.weight m j := (congrArg Subtype.val hδ).symm
    rw [h4, toMat_mul, hXe, hE, hE, S.torusMat_eq_exp m u₀,
      ← exp_add_of_mul_eq (hg.fixAlg_comm (sum_weight_mem S hm _) hX), h5]
    refine (S.torusMat_tan m (θ := fun j => θ₀ j + δ j) hδ2).trans ?_
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
  change E _ ∈ Subgroup.zpowers s
  rw [h3]
  exact hgs

/-- The parametrization has dense image in the torus. -/
theorem cyc_subset_closure_range (hL : LieFacts G) (hg : IsGenericElt h) {E : (J → ℝ) → G}
    (hE : ∀ u, toMat (E u) = S.torusMat m u) : (cyc h : Set G) ⊆ closure (Set.range E) := by
  intro k hk
  obtain ⟨X, hX, hXe⟩ := hg.exists_log hL hk
  obtain ⟨θ₁, hθ₁⟩ := coordLie_surjective S hm ⟨X, hX⟩
  choose Φ hΦ hΦe using fun θ : J → ℝ => hg.exists_exp (sum_weight_mem S hm θ)
  have hcont : Continuous Φ := by
    rw [isEmbedding_toMat.continuous_iff]
    have h1 : toMat ∘ Φ = fun θ => NormedSpace.exp (∑ j, θ j • S.weight m j) := funext hΦe
    rw [h1]
    exact NormedSpace.exp_continuous.comp (by fun_prop)
  have h1 : Φ θ₁ = k := by
    apply toMat_injective
    rw [hΦe, hXe]
    exact congrArg NormedSpace.exp (congrArg Subtype.val hθ₁)
  rw [← h1]
  refine map_mem_closure hcont (dense_cos_ne_zero' θ₁) fun θ hθ => ?_
  refine ⟨fun j => Real.tan (θ j / 2), toMat_injective ?_⟩
  rw [hE, hΦe, S.torusMat_tan m hθ]

end Param

/-- Matrices of the form `A P A*` have analytic entries when `A` has. -/
theorem analyticAt_conj_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Mat n}
    {x : E} (hA : AnalyticAt ℝ A x) (P : Mat n) :
    AnalyticAt ℝ (fun y => A y * P * star (A y)) x := by
  have h1 : AnalyticAt ℝ (fun y => star (A y)) x := by
    rw [analyticAt_matrix_iff]
    intro i j
    exact (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (analyticAt_matrix_iff.mp hA j i)
  exact (hA.mul analyticAt_const).mul h1

/-- The entries of the twisting family are analytic and algebraic. -/
theorem isAlgAnalytic_twist_family {ι J W : Type} [Fintype ι] [Fintype J] [Fintype W] [DecidableEq W]
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hc : Convex ℝ U) {M : (ι → ℝ) → G}
    (hM : ∀ i j, IsAlgAnalytic U fun t => toMat (M t) i j) {t₀ : ι → ℝ} (ht₀ : t₀ ∈ U)
    (S : SpecDec (toMat (M t₀)) W) {κ σ : Mat n → Mat n}
    (hκ : ∀ t ∈ U, AnalyticAt ℝ κ (toMat (M t))) (hσ : ∀ t ∈ U, AnalyticAt ℝ σ (toMat (M t)))
    (hκ₀ : κ (toMat (M t₀)) = 1) (hσ₀ : σ (toMat (M t₀)) = toMat (M t₀))
    {K s : (ι → ℝ) → G} (hK : ∀ t ∈ U, toMat (K t) = κ (toMat (M t)))
    (hs : ∀ t ∈ U, toMat (s t) = σ (toMat (M t))) (hsm : ∀ t ∈ U, s t ∈ cyc (M t₀))
    (hdec : ∀ t ∈ U, M t = K t * s t * (K t)⁻¹) (m : J → W → ℤ) {E : (J → ℝ) → G}
    (hE : ∀ u, toMat (E u) = S.torusMat m u) (i j : Fin n) :
    IsAlgAnalytic {x : ι ⊕ J → ℝ | x ∘ Sum.inl ∈ U} fun x =>
      toMat (K (x ∘ Sum.inl) * E (x ∘ Sum.inr) * (K (x ∘ Sum.inl))⁻¹) i j := by
  set U' : Set (ι ⊕ J → ℝ) := {x | x ∘ Sum.inl ∈ U} with hU'
  let L : (ι ⊕ J → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.funLeft ℝ ℝ Sum.inl
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hU'o : IsOpen U' := hU.preimage hLc
  have hU'c : IsPreconnected U' := (hc.linear_preimage L).isPreconnected
  have hx₀ : (Sum.elim t₀ 0 : ι ⊕ J → ℝ) ∈ U' := by
    change Sum.elim t₀ 0 ∘ Sum.inl ∈ U
    rw [Sum.elim_comp_inl]; exact ht₀
  have hM' : ∀ i j, IsAlgAnalytic U' fun x => toMat (M (x ∘ Sum.inl)) i j := fun i j =>
    (hM i j).comp_embedding Sum.inl Sum.inl_injective fun x hx => hx
  have hMan : ∀ x ∈ U', AnalyticAt ℝ (fun x : ι ⊕ J → ℝ => toMat (M (x ∘ Sum.inl))) x := fun x hx =>
    analyticAt_matrix_iff.mpr fun i j => (hM' i j).1 x hx
  obtain ⟨gg, hgg⟩ := S.comb.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.comb_injective)
  have hgc : ∀ f, gg (S.comb f) = f := fun f => LinearMap.congr_fun hgg f
  let ev : W → (ι ⊕ J → ℝ) → ℂ := fun w x => gg (σ (toMat (M (x ∘ Sum.inl)))) w
  let Pr : W → (ι ⊕ J → ℝ) → Mat n := fun w x =>
    κ (toMat (M (x ∘ Sum.inl))) * S.Pr w * star (κ (toMat (M (x ∘ Sum.inl))))
  have hKs : ∀ x ∈ U', star (κ (toMat (M (x ∘ Sum.inl)))) * κ (toMat (M (x ∘ Sum.inl))) = 1 := by
    intro x hx
    rw [← hK _ hx, star_mul_toMat]
  have hKs' : ∀ x ∈ U', κ (toMat (M (x ∘ Sum.inl))) * star (κ (toMat (M (x ∘ Sum.inl)))) = 1 := by
    intro x hx
    rw [← hK _ hx, toMat_mul_star]
  have hcomb : ∀ x (f : W → ℂ), ∑ w, f w • Pr w x =
      κ (toMat (M (x ∘ Sum.inl))) * S.comb f * star (κ (toMat (M (x ∘ Sum.inl)))) := by
    intro x f
    rw [S.comb_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [mul_smul_comm, smul_mul_assoc]
  have h1 := isAlgAnalytic_twisting_element hU'o hU'c hx₀ (M := fun x => toMat (M (x ∘ Sum.inl)))
    hM' (ev := ev) (Pr := Pr) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (z := fun w x => ∏ j, zeta (x (Sum.inr j)) ^ m j w) ?_ i j
  · refine h1.congr hU'o fun x hx => ?_
    change (∑ w, (∏ j, zeta (x (Sum.inr j)) ^ m j w) • Pr w x) i j = _
    rw [hcomb x fun w => ∏ j, zeta (x (Sum.inr j)) ^ m j w, toMat_mul, toMat_mul, toMat_inv, hK _ hx,
      hE]
    rfl
  · intro w x hx
    have h2 : AnalyticAt ℝ (fun x : ι ⊕ J → ℝ => σ (toMat (M (x ∘ Sum.inl)))) x :=
      AnalyticAt.comp (g := σ) (hσ _ hx) (hMan x hx)
    exact ((((LinearMap.proj w).comp gg).restrictScalars ℝ).toContinuousLinearMap.analyticAt _).comp h2
  · intro w i j x hx
    have h2 : AnalyticAt ℝ (fun x : ι ⊕ J → ℝ => κ (toMat (M (x ∘ Sum.inl)))) x :=
      AnalyticAt.comp (g := κ) (hκ _ hx) (hMan x hx)
    exact analyticAt_matrix_iff.mp (analyticAt_conj_entries h2 (S.Pr w)) i j
  · intro x hx w w'
    have h2 : ∀ k P Q : Mat n, star k * k = 1 → k * P * star k * (k * Q * star k) = k * (P * Q) * star k := by
      intro k P Q hk
      calc _ = k * P * (star k * k) * Q * star k := by simp only [mul_assoc]
        _ = _ := by rw [hk, mul_one]; simp only [mul_assoc]
    change _ * _ = _
    rw [h2 _ _ _ (hKs x hx), S.orth]
    split_ifs
    · rfl
    · rw [mul_zero, zero_mul]
  · intro x hx
    have h2 := hcomb x 1
    simp only [Pi.one_apply, one_smul, map_one, mul_one] at h2
    rw [h2, hKs' x hx]
  · intro x hx
    change _ = ∑ w, ev w x • Pr w x
    rw [hcomb x fun w => ev w x]
    obtain ⟨f, hf⟩ := S.mem_range.mp (S.mem_range_of_mem_cyc (hsm _ hx))
    have h2 : (fun w => ev w x) = f := by
      funext w
      change gg (σ (toMat (M (x ∘ Sum.inl)))) w = f w
      rw [← hs _ hx, ← hf, hgc]
    rw [h2, hf, ← hK _ hx, ← toMat_inv, ← toMat_mul, ← toMat_mul, ← hdec _ hx]
  · intro w
    change κ (toMat (M (Sum.elim t₀ 0 ∘ Sum.inl))) * S.Pr w *
      star (κ (toMat (M (Sum.elim t₀ 0 ∘ Sum.inl)))) ≠ 0
    rw [Sum.elim_comp_inl, hκ₀, star_one, one_mul, mul_one]
    exact S.ne_zero w
  · have h2 : (fun w => ev w (Sum.elim t₀ 0)) = S.ev := by
      funext w
      change gg (σ (toMat (M (Sum.elim t₀ 0 ∘ Sum.inl)))) w = _
      have h3 : gg (toMat (M t₀)) = S.ev := by
        conv_lhs => rw [← S.comb_ev]
        exact hgc _
      rw [Sum.elim_comp_inl, hσ₀, h3]
    rw [h2]
    exact S.ev_inj
  · intro w
    refine IsAlgAnalytic.prod _ fun j _ => ?_
    refine IsAlgAnalytic.zpow ?_ (fun x _ => zeta_ne_zero _) _
    have h2 := IsAlgAnalytic.coord (U := U') (Sum.inr j)
    have h3 := h2.mul IsAlgAnalytic.const_I
    exact ((IsAlgAnalytic.const 1).add h3).mul
      (((IsAlgAnalytic.const 1).sub h3).inv fun x _ => one_sub_ne_zero _)

/-- **Families of twisting elements.** -/
theorem exists_twist_family (hL : LieFacts G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {ι : Type} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {M : (ι → ℝ) → G}
    (hM : ∀ i j, IsAlgAnalytic U fun t => toMat (M t) i j) {t₀ : ι → ℝ} (ht₀ : t₀ ∈ U)
    (hg : IsGenericElt (M t₀)) :
    ∃ (J : Type) (_ : Fintype J) (U₁ : Set (ι → ℝ)) (Z : (ι ⊕ J → ℝ) → G),
      IsOpen U₁ ∧ Convex ℝ U₁ ∧ t₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      (∀ i j, IsAlgAnalytic {x : ι ⊕ J → ℝ | x ∘ Sum.inl ∈ U₁} fun x => toMat (Z x) i j) ∧
      (∀ x : ι ⊕ J → ℝ, x ∘ Sum.inl ∈ U₁ → Z x * M (x ∘ Sum.inl) = M (x ∘ Sum.inl) * Z x) ∧
      ∀ t ∈ U₁, IsGenericElt (M t) →
        Dense {u : J → ℝ | Z (Sum.elim t u) ∈ Subgroup.zpowers (M t)} ∧
        (Subgroup.zpowers (M t) : Set G) ⊆ closure (Set.range fun u : J → ℝ => Z (Sum.elim t u)) := by
  classical
  obtain ⟨κ, σ, hκ, hσ, hκ₀, hσ₀, hev⟩ := exists_local_conj hL hg
  obtain ⟨W, _, _, ⟨S⟩⟩ := exists_specDec (M t₀)
  obtain ⟨J, _, m, hm⟩ := hg.exists_weights hL hG S
  choose E hEm hE using exists_torusElt S hm hg
  have hMc : ContinuousAt (fun t => toMat (M t)) t₀ :=
    (analyticAt_matrix_iff.mpr fun i j => (hM i j).1 t₀ ht₀).continuousAt
  have hMc' : ContinuousAt M t₀ := isEmbedding_toMat.continuousAt_iff.mpr hMc
  have h1 : ∀ᶠ t in 𝓝 t₀, t ∈ U ∧ AnalyticAt ℝ κ (toMat (M t)) ∧ AnalyticAt ℝ σ (toMat (M t)) ∧
      ∃ k : G, ∃ s ∈ cyc (M t₀), toMat k = κ (toMat (M t)) ∧ toMat s = σ (toMat (M t)) ∧
        M t = k * s * k⁻¹ :=
    (hU.eventually_mem ht₀).and ((hMc.eventually hκ.eventually_analyticAt).and
      ((hMc.eventually hσ.eventually_analyticAt).and (hMc'.eventually hev)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
  set U₁ := Metric.ball t₀ ε with hU₁
  have h2 : ∀ t, ∃ k s : G, t ∈ U₁ → s ∈ cyc (M t₀) ∧ toMat k = κ (toMat (M t)) ∧
      toMat s = σ (toMat (M t)) ∧ M t = k * s * k⁻¹ := by
    intro t
    by_cases ht : t ∈ U₁
    · obtain ⟨-, -, -, k, s, h3⟩ := hball t ht
      exact ⟨k, s, fun _ => h3⟩
    · exact ⟨1, 1, fun h => absurd h ht⟩
  choose K s hKs using h2
  refine ⟨J, inferInstance, U₁, fun x => K (x ∘ Sum.inl) * E (x ∘ Sum.inr) * (K (x ∘ Sum.inl))⁻¹,
    Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hε, fun t ht => (hball t ht).1, ?_, ?_, ?_⟩
  · exact isAlgAnalytic_twist_family Metric.isOpen_ball (convex_ball _ _)
      (fun i j => (hM i j).mono fun t ht => (hball t ht).1) (Metric.mem_ball_self hε) S
      (fun t ht => (hball t ht).2.1) (fun t ht => (hball t ht).2.2.1) hκ₀ hσ₀
      (fun t ht => (hKs t ht).2.1) (fun t ht => (hKs t ht).2.2.1) (fun t ht => (hKs t ht).1)
      (fun t ht => (hKs t ht).2.2.2) m hE
  · intro x hx
    obtain ⟨hs, -, -, hdec⟩ := hKs _ hx
    have h3 := cyc_comm (hEm (x ∘ Sum.inr)) hs
    simp only
    rw [hdec]
    calc _ = K (x ∘ Sum.inl) * (E (x ∘ Sum.inr) * s (x ∘ Sum.inl)) * (K (x ∘ Sum.inl))⁻¹ := by group
      _ = _ := by rw [h3]; group
  · intro t ht hgt
    obtain ⟨hs, -, -, hdec⟩ := hKs t ht
    have hsd : cyc (M t₀) ≤ cyc (s t) := hg.cyc_le_of_conj hL hs (k := K t) (by rw [← hdec]; exact hgt)
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    constructor
    · refine (dense_param_powers S hm hL hg hE hEm hs hsd).mono ?_
      intro u hu
      obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp (show E u ∈ Subgroup.zpowers (s t) from hu)
      refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
      rw [hdec, conj_zpow, hq]
    · intro a ha
      obtain ⟨q, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      have h3 := cyc_subset_closure_range S hm hL hg hE (zpow_mem hs q)
      have h4 : Continuous fun a : G => K t * a * (K t)⁻¹ :=
        (continuous_const.mul continuous_id).mul continuous_const
      have h5 := map_mem_closure h4 h3 (t := Set.range fun u : J → ℝ => K t * E u * (K t)⁻¹) (by
        rintro _ ⟨u, rfl⟩
        exact ⟨u, rfl⟩)
      rw [← conj_zpow, ← hdec] at h5
      exact h5

end GoldmanDenseOrbits.Span
