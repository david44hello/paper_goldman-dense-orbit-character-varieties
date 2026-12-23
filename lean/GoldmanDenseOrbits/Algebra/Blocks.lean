-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Algebra.Limit

/-!
# The simple blocks

In general position the twist vectors of all nonseparating curves in one simple block are connected by
nonzero values of `ω`, and they span the block if the twists span. So the algebra of the infinitesimal
twists contains every operator of the block.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- Two vectors that both pair nontrivially with a subspace do so with a common vector. -/
theorem exists_common {S : Submodule ℝ (Mat n)} {e e' : Mat n} (h : ∃ f ∈ S, ip e f ≠ 0)
    (h' : ∃ f ∈ S, ip e' f ≠ 0) : ∃ f ∈ S, ip e f ≠ 0 ∧ ip e' f ≠ 0 := by
  obtain ⟨f, hf, h1⟩ := h
  obtain ⟨f', hf', h2⟩ := h'
  by_cases h3 : ip e' f = 0
  · by_cases h4 : ip e f' = 0
    · exact ⟨f + f', S.add_mem hf hf', by rw [ip_add_right, h4, add_zero]; exact h1,
        by rw [ip_add_right, h3, zero_add]; exact h2⟩
    · exact ⟨f', hf', h4, h2⟩
  · exact ⟨f, hf, h1, h3⟩

theorem ne_zero_of_ip {e f : Mat n} (h : ip e f ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact h (ip_zero_right e)

variable (ρ : Rep g G)

/-- The nonzero twist vectors along `x` in the block of `W`. -/
def twVectors (W : Submodule ℝ (Mat n)) (x : SurfaceGroup g) : Set (H1 ρ) :=
  {w | ∃ e ∈ W ⊓ fixAlg (ρ.ev x), e ≠ 0 ∧ IsTw ρ x e w}

/-- The nonzero twist vectors of all nonseparating curves in the block of `W`. -/
def allVectors [NeZero g] (W : Submodule ℝ (Mat n)) : Set (H1 ρ) :=
  {w | ∃ ψ : mcg g, w ∈ twVectors ρ W (curve ψ)}

variable {ρ}

theorem twVectors_subset_conj {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (x y : SurfaceGroup g) :
    twVectors ρ W x ⊆ twVectors ρ W (y * x * y⁻¹) := by
  rintro w ⟨e, he, he0, hw⟩
  have hf := mem_fixAlg.mp he.2
  refine ⟨Ad (ρ.ev y) e, ⟨hW.2 _ e he.1, mem_fixAlg.mpr ⟨hW.1 (hW.2 _ e he.1), ?_⟩⟩, ?_, hw.conj hf.2 y⟩
  · rw [← Ad_mul, ← ev_mul, inv_mul_cancel_right, ev_mul, Ad_mul, hf.2]
  · intro h0
    apply he0
    rw [← Ad_inv_Ad (ρ.ev y) e, h0, map_zero]

theorem twVectors_conj {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (x y : SurfaceGroup g) :
    twVectors ρ W (y * x * y⁻¹) = twVectors ρ W x := by
  refine Subset.antisymm ?_ (twVectors_subset_conj hW x y)
  have h := twVectors_subset_conj (ρ := ρ) hW (y * x * y⁻¹) y⁻¹
  have h1 : y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹ = x := by group
  rwa [h1] at h

variable [NeZero g] (hS : SymplecticFacts ρ)

include hS

/-- The twist vectors in a simple block are connected. -/
theorem connected_allVectors (hgen : LickorishGenerate g) (hgood : IsGoodRep ρ)
    {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) : ∀ w ∈ allVectors ρ W, ∀ w' ∈ allVectors ρ W,
      Relation.ReflTransGen (Edge (omegaH ρ) (allVectors ρ W)) w w' := by
  rintro w ⟨ψ, hw⟩ w' ⟨ψ', hw'⟩
  have hB : ∀ (φ : mcg g) (v : H1 ρ), v ∈ twVectors ρ W (curveB φ) → v ∈ allVectors ρ W := by
    intro φ v hv
    rw [← curve_flip] at hv
    exact ⟨_, hv⟩
  refine connected_of_curves hgen (Edge (omegaH ρ) (allVectors ρ W)) ?_ (twVectors ρ W)
    (fun x y => twVectors_conj hW.1 x y) ?_ ?_ ψ ψ' w hw w' hw'
  · rintro a b ⟨ha, hb, hab⟩
    exact ⟨hb, ha, by rw [hS.antisymm]; exact neg_ne_zero.mpr hab⟩
  · rintro φ v ⟨e, he, he0, hv⟩ v' ⟨e', he', he0', hv'⟩
    have hp : ∀ e ∈ W ⊓ fixAlg (ρ.ev (curve φ)), e ≠ 0 →
        ∃ f ∈ W ⊓ fixAlg (ρ.ev (curveB φ)), ip e f ≠ 0 := by
      intro e he he0
      by_contra! hcon
      exact he0 ((hgood.pair φ).pairing_left W hW e he hcon)
    obtain ⟨f, hf, h1, h2⟩ := exists_common (hp e he he0) (hp e' he' he0')
    obtain ⟨u, hu⟩ := exists_isTw hS (curveB φ) hf.2
    have hu' : u ∈ twVectors ρ W (curveB φ) := ⟨f, hf, ne_zero_of_ip h1, hu⟩
    refine ⟨u, hu', ⟨⟨φ, e, he, he0, hv⟩, hB φ u hu', ?_⟩, ⟨⟨φ, e', he', he0', hv'⟩, hB φ u hu', ?_⟩⟩
    · rw [hv.pairing hS hu hf.2]; exact h1
    · rw [hv'.pairing hS hu hf.2]; exact h2
  · rintro φ u ⟨f, hf, hf0, hu⟩
    have hp : ∃ e ∈ W ⊓ fixAlg (ρ.ev (curve φ)), ip e f ≠ 0 := by
      by_contra! hcon
      exact hf0 ((hgood.pair φ).pairing_right W hW f hf hcon)
    obtain ⟨e, he, h1⟩ := hp
    have he0 : e ≠ 0 := by rintro rfl; exact h1 (ip_zero_left f)
    obtain ⟨v, hv⟩ := exists_isTw hS (curve φ) he.2
    refine ⟨v, ⟨e, he, he0, hv⟩, ⟨φ, e, he, he0, hv⟩, hB φ u ⟨f, hf, hf0, hu⟩, ?_⟩
    rw [hv.pairing hS hu hf.2]; exact h1

/-- If the twists span, the twist vectors in a simple block span the block. -/
theorem projH_mem_span (hspan : TwistsSpan ρ) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W)
    (a : H1 ρ) : projH ρ hW a ∈ Submodule.span ℝ (allVectors ρ W) := by
  have := hS.finite
  by_contra hcon
  obtain ⟨f, hfa, hf⟩ := Submodule.exists_le_ker_of_notMem hcon
  obtain ⟨b, hb⟩ := exists_vec hS.nd f
  obtain ⟨u, rfl⟩ := cls_surjective ρ b
  have h1 : projZ ρ hW u ∈ B1 ρ := by
    refine hspan _ fun ψ Y hY => ?_
    have hY' := mem_fixAlg.mp hY
    have he : orthProj W Y ∈ W ⊓ fixAlg (ρ.ev (curve ψ)) :=
      ⟨orthProj_mem W Y, mem_fixAlg.mpr ⟨hW.1 (orthProj_mem W Y), by
        rw [← Ad_orthProj hW.2, hY'.2]⟩⟩
    rw [projZ_apply, ip_orthProj]
    by_cases he0 : orthProj W Y = 0
    · rw [he0, ip_zero_right]
    · obtain ⟨w, hw⟩ := exists_isTw hS (curve ψ) he.2
      have h2 : f w = 0 := hf (Submodule.subset_span ⟨ψ, _, he, he0, hw⟩)
      rw [← hb, hS.antisymm, hw, neg_neg, ip_comm] at h2
      exact h2
  apply hfa
  rw [← hb, ← omegaH_projH hS.omega, projH_cls, (cls_eq_zero ρ).mpr h1, map_zero, LinearMap.zero_apply]

/-- The algebra of the infinitesimal twists contains every operator of a simple block. -/
theorem block_mem_twistAlg [CompactSpace G] (hgen : LickorishGenerate g) (hgood : IsGoodRep ρ)
    (hspan : TwistsSpan ρ) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    (T : Module.End ℝ (H1 ρ))
    (hT : ∀ a, projH ρ hW.1 (T (projH ρ hW.1 a)) = T (projH ρ hW.1 a)) :
    T * projH ρ hW.1 ∈ twistAlg ρ := by
  have := hS.finite
  refine mem_of_block hS.nd (twistAlg ρ).toNonUnitalSubalgebra (W := allVectors ρ W) ?_
    (connected_allVectors hS hgen hgood hW) (projH ρ hW.1) (projH_mem_span hS hspan hW.1)
    (omegaH_projH hS.omega hW.1) (T * projH ρ hW.1) (fun v => ?_) (fun v => ?_)
  · rintro w ⟨ψ, e, he, -, hw⟩
    exact rankOne_mem_twistAlg hS hgood ψ hW he hw
  · rw [Module.End.mul_apply, ← hT]
    exact projH_mem_span hS hspan hW.1 _
  · rw [Module.End.mul_apply, Module.End.mul_apply, projH_projH]

omit hS in
/-- Infinitesimal twists preserve the simple blocks. -/
theorem _root_.GoldmanDenseOrbits.IsInfTwist.block (hS : SymplecticFacts ρ) {x : SurfaceGroup g}
    {N : Module.End ℝ (H1 ρ)} (hN : IsInfTwist ρ x N) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (a : H1 ρ) :
    projH ρ hW (N (projH ρ hW a)) = N (projH ρ hW a) := by
  obtain ⟨u, rfl⟩ := cls_surjective ρ a
  refine hS.ext fun v => ?_
  rw [omegaH_projH hS.omega, projH_cls, projH_cls, hN.form hS.omega, hN.form hS.omega, projZ_apply,
    projZ_apply]
  exact ip_orthProj_right _ (orthProj_fixAlg_mem hW hS.lie.ad_mem _ (orthProj_mem W _))

end GoldmanDenseOrbits.MaximalAlgebra
