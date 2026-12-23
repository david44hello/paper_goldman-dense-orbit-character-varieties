-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Span

/-!
# The algebra test

The algebra test passes from one point of a component to every point whose orbit is real Zariski dense and
that passes the centralizer test. Linear independence of products of infinitesimal twists is detected by
regular functions, through their matrix coefficients between finite-dimensional spaces.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} [NeZero g] {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem NT_mem_twistAlg (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ) {ψ : mcg g} (h : rT ψ τ ≠ 0) :
    NT hL hO ψ ∈ twistAlg τ :=
  Algebra.subset_adjoin ⟨ψ, (regCoeff_ne_zero_iff _).mp h, isInfTwist_NT hL hO ψ⟩

theorem MT_mem_twistAlg (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ) {l : List (mcg g)}
    (h : ∀ χ ∈ l, rT χ τ ≠ 0) : MT hL hO l ∈ twistAlg τ :=
  list_prod_mem fun N hN => by
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hN
    exact NT_mem_twistAlg hL hO (h χ hχ)

theorem kT_ne_zero {τ : Rep g G} {l : List (mcg g)} (h : ∀ χ ∈ l, rT χ τ ≠ 0) : kT τ l ≠ 0 := by
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨χ, hχ, h1⟩ := List.mem_map.mp h0
  exact neg_ne_zero.mpr (mul_ne_zero (h χ hχ) (h χ hχ)) h1

/-- A basis of the algebra consisting of products of infinitesimal twists. -/
theorem exists_lists (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ) (hnd : Nondeg τ)
    [FiniteDimensional ℝ (H1 τ)] : ∃ l : Fin (finrank ℝ (twistAlg τ)) → List (mcg g),
      (∀ i, ∀ χ ∈ l i, rT χ τ ≠ 0) ∧ LinearIndependent ℝ fun i => MT hL hO (l i) := by
  let S : Set (Module.End ℝ (H1 τ)) := {T | ∃ l : List (mcg g), (∀ χ ∈ l, rT χ τ ≠ 0) ∧ T = MT hL hO l}
  have hS : Submodule.span ℝ S = Subalgebra.toSubmodule (twistAlg τ) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨l, hl, rfl⟩
      exact MT_mem_twistAlg hL hO hl
    · rw [twistAlg, Algebra.adjoin_eq_span]
      refine Submodule.span_mono fun T hT => ?_
      induction hT using Submonoid.closure_induction with
      | mem N hN =>
        obtain ⟨ψ, hψ, hN⟩ := hN
        have h1 : rT ψ τ ≠ 0 := (regCoeff_ne_zero_iff _).mpr hψ
        exact ⟨[ψ], by simpa using h1, by
          rw [eq_NT hL hO hnd hN]; simp [MT]⟩
      | one => exact ⟨[], by simp, by simp [MT]⟩
      | mul x y _ _ hx hy =>
        obtain ⟨l, hl, rfl⟩ := hx
        obtain ⟨l', hl', rfl⟩ := hy
        refine ⟨l ++ l', fun χ hχ => ?_, by simp [MT]⟩
        rcases List.mem_append.mp hχ with h | h
        · exact hl χ h
        · exact hl' χ h
  obtain ⟨v, hv, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hcard : finrank ℝ (Submodule.span ℝ S) = finrank ℝ (twistAlg τ) := by rw [hS]; rfl
  choose l hl hlv using hv
  refine ⟨fun i => l (finCongr hcard.symm i), fun i => hl _, ?_⟩
  have h1 := hind.comp (finCongr hcard.symm) (finCongr hcard.symm).injective
  convert h1 using 1
  ext1 i
  exact (hlv _).symm

/-- The matrix coefficients that detect linear independence. -/
def coeffT (l : List (mcg g)) (τ : Rep g G) (t : mcg g × mcg g × Mat n × Module.Dual ℝ (Mat n)) : ℝ :=
  t.2.2.2 (QT τ t.1 l t.2.1 t.2.2.1)

theorem coeffT_mem (l : List (mcg g)) (t : mcg g × mcg g × Mat n × Module.Dual ℝ (Mat n)) :
    (fun τ : Rep g G => coeffT l τ t) ∈ reg g G :=
  vf_dual (vf_comp (LinearMap.applyₗ t.2.2.1) (vf_QT t.1 l t.2.1)) t.2.2.2

/-- Where the twists span and all holonomies are regular, independent products have independent
coefficients. -/
theorem independent_coeff (hL : LieFacts G) {σ : Rep g G} (hO : OmegaFacts σ) (hnd : Nondeg σ)
    (halg : AlgebraTest σ) (hreg : ∀ ψ : mcg g, rT ψ σ ≠ 0) {N : ℕ} {l : Fin N → List (mcg g)}
    (hind : LinearIndependent ℝ fun i => MT hL hO (l i)) : LinearIndependent ℝ fun i => coeffT (l i) σ := by
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  have h1 : ∑ i, (c i * kT σ (l i)) • MT hL hO (l i) = 0 := by
    refine eq_zero_of_coeff hL hO hnd halg fun ψ' ψ X => ?_
    have h2 : (rT ψ' σ * rT ψ σ) • eT σ ψ' ((∑ i, (c i * kT σ (l i)) • MT hL hO (l i)) (betaT hL hO ψ X)) =
        0 := by
      refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun ℓ => ?_
      have h3 := congrFun hc (ψ', ψ, X, ℓ)
      rw [Finset.sum_apply] at h3
      rw [Pi.zero_apply] at h3
      rw [← h3, LinearMap.sum_apply, map_sum, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, coeffT, QT_apply hL hO, LinearMap.smul_apply, map_smul, smul_eq_mul]
      ring
    exact (smul_eq_zero.mp h2).resolve_left (mul_ne_zero (hreg _) (hreg _))
  intro i
  exact (mul_eq_zero.mp (hind _ h1 i)).resolve_right (kT_ne_zero fun χ _ => hreg χ)

/-- Independent coefficients at a conjugate of a point of the orbit give independent products at the
point. -/
theorem independent_of_coeff (hL : LieFacts G) {ρ : Rep g G} (hO : OmegaFacts ρ) (h : G) (φ : mcg g)
    {N : ℕ} {l : Fin N → List (mcg g)} (hreg : ∀ i, ∀ χ ∈ l i, rT χ (h • φ • ρ) ≠ 0)
    (hind : LinearIndependent ℝ fun i => coeffT (l i) (h • φ • ρ)) :
    (∀ i, ∀ χ ∈ (l i).map (φ⁻¹ * ·), rT χ ρ ≠ 0) ∧
      LinearIndependent ℝ fun i => MT hL hO ((l i).map (φ⁻¹ * ·)) := by
  have hreg' : ∀ i, ∀ χ ∈ (l i).map (φ⁻¹ * ·), rT χ ρ ≠ 0 := by
    intro i χ hχ
    obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
    have h1 := hreg i χ' hχ'
    rwa [rT_conj hL, rT_smul] at h1
  refine ⟨hreg', ?_⟩
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  have h1 : ∑ i, (c i * (kT ρ ((l i).map (φ⁻¹ * ·)))⁻¹) • coeffT (l i) (h • φ • ρ) = 0 := by
    ext ⟨ψ', ψ, X, ℓ⟩
    have h2 : ∀ i, coeffT (l i) (h • φ • ρ) (ψ', ψ, X, ℓ) = ℓ (Ad h ((rT (φ⁻¹ * ψ') ρ *
        kT ρ ((l i).map (φ⁻¹ * ·)) * rT (φ⁻¹ * ψ) ρ) • eT ρ (φ⁻¹ * ψ')
          (MT hL hO ((l i).map (φ⁻¹ * ·)) (betaT hL hO (φ⁻¹ * ψ) (Ad h⁻¹ X))))) := by
      intro i
      rw [← QT_apply hL hO, ← QT_smul, ← QT_conj hL, Ad_Ad_inv]; rfl
    rw [Finset.sum_apply, Pi.zero_apply]
    have h3 : ℓ (Ad h ((rT (φ⁻¹ * ψ') ρ * rT (φ⁻¹ * ψ) ρ) • eT ρ (φ⁻¹ * ψ')
        ((∑ i, c i • MT hL hO ((l i).map (φ⁻¹ * ·))) (betaT hL hO (φ⁻¹ * ψ) (Ad h⁻¹ X))))) = 0 := by
      rw [hc]; simp
    rw [← h3, LinearMap.sum_apply, map_sum, Finset.smul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 := kT_ne_zero (hreg' i)
    rw [Pi.smul_apply, h2, LinearMap.smul_apply]
    simp only [map_smul, smul_eq_mul]
    field_simp
  intro i
  exact (mul_eq_zero.mp (hind _ h1 i)).resolve_right (inv_ne_zero (kT_ne_zero (hreg' i)))

/-- **The algebra test.** -/
theorem algebraTest_of_dense (hL : LieFacts G) [ConnectedSpace G] [CompactSpace G]
    (hO : ∀ τ : Rep g G, OmegaFacts τ) (hnd : NondegenerateFact g G) {Λ : Subgroup (mcg g)}
    {ρ σ : Rep g G} (hgood : IsGoodRep σ) (halg : AlgebraTest σ) (hρ : CentralizerTest ρ)
    (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ))) :
    AlgebraTest ρ := by
  have hfρ' := (hO ρ).finiteDimensional
  have hfσ' := (hO σ).finiteDimensional
  have hfρ : FiniteDimensional ℝ (H1 ρ) := inferInstance
  have hfσ : FiniteDimensional ℝ (H1 σ) := inferInstance
  have hndσ : Nondeg σ := hnd σ hgood.mem_top
  have hndρ : Nondeg ρ := hnd ρ (mem_topStratum_of_centralizerTest hL hρ)
  have hreg : ∀ ψ : mcg g, rT ψ σ ≠ 0 := fun ψ => (regCoeff_ne_zero_iff _).mpr (hgood.pair ψ).left.regular
  -- products of twists that form a basis at `σ`
  obtain ⟨l, hl, hind⟩ := exists_lists hL (hO σ) hndσ
  obtain ⟨f, hf, h0, h1⟩ := exists_indep (𝒜 := reg g G) (fun i τ => coeffT (l i) τ)
    (fun i t => coeffT_mem (l i) t) (independent_coeff hL (hO σ) hndσ halg hreg hind)
  let r : Rep g G → ℝ := ∏ i, fun τ => ((l i).map fun χ => rT χ τ).prod
  have hr : r ∈ reg g G := prod_mem fun i _ => by
    have h2 : (fun τ : Rep g G => ((l i).map fun χ => rT χ τ).prod) =
        ((l i).map fun χ => fun τ : Rep g G => rT χ τ).prod := by
      ext1 τ
      induction l i with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [h2]
    exact list_prod_mem fun x hx => by
      obtain ⟨χ, _, rfl⟩ := List.mem_map.mp hx
      exact rT_mem χ
  have hr0 : ∀ τ, r τ ≠ 0 ↔ ∀ i, ∀ χ ∈ l i, rT χ τ ≠ 0 := by
    intro τ
    have h2 : r τ = ∏ i, ((l i).map fun χ => rT χ τ).prod := Finset.prod_apply _ _ _
    rw [h2, Finset.prod_ne_zero_iff]
    refine ⟨fun h i χ hχ h3 => h i (Finset.mem_univ i) ?_, fun h i _ h3 => ?_⟩
    · exact List.prod_eq_zero (List.mem_map.mpr ⟨χ, hχ, h3⟩)
    · obtain ⟨χ, hχ, h4⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h3)
      exact h i χ hχ h4
  obtain ⟨h, φ, -, h2⟩ := transfer hσ hZ (mul_mem hf hr)
    (mul_ne_zero h0 ((hr0 σ).mpr fun i χ _ => hreg χ))
  have h3 : f (h • φ • ρ) ≠ 0 := left_ne_zero_of_mul h2
  have h4 : r (h • φ • ρ) ≠ 0 := right_ne_zero_of_mul h2
  obtain ⟨h5, h6⟩ := independent_of_coeff hL (hO ρ) h φ ((hr0 _).mp h4) (h1 _ h3)
  -- dimensions
  have hd1 : finrank ℝ (twistAlg σ) ≤ finrank ℝ (twistAlg ρ) := by
    have h7 : LinearIndependent ℝ fun i => (⟨MT hL (hO ρ) ((l i).map (φ⁻¹ * ·)),
        MT_mem_twistAlg hL (hO ρ) (h5 i)⟩ : Subalgebra.toSubmodule (twistAlg ρ)) :=
      LinearIndependent.of_comp (Submodule.subtype _) h6
    have h8 := h7.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h8
  have hσeq : twistAlg σ = blockAlg σ := SetLike.ext halg
  have hd2 : finrank ℝ (blockAlg ρ) ≤ finrank ℝ (blockAlg σ) :=
    finrank_blockAlg_le hL fun W hW => finrank_VW_le hL hO hρ hσ hZ hW
  have hle : Subalgebra.toSubmodule (twistAlg ρ) ≤ Subalgebra.toSubmodule (blockAlg ρ) :=
    twistAlg_le hL (hO ρ) hndρ
  have heq : Subalgebra.toSubmodule (twistAlg ρ) = Subalgebra.toSubmodule (blockAlg ρ) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [hσeq] at hd1
    exact hd2.trans hd1
  intro T
  exact SetLike.ext_iff.mp heq T

end GoldmanDenseOrbits.Necessity
