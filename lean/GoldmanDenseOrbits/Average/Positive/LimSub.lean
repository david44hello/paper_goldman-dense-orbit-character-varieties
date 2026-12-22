-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Limits of subspaces along an ultrafilter

For a family of subspaces `S t` of a finite-dimensional real vector space, the limits of convergent
families of vectors `v t ∈ S t` form a subspace, and its dimension is the eventual dimension of `S t`.
-/

@[expose] public noncomputable section

open Set Filter Topology Module

namespace GoldmanDenseOrbits.Positive

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

/-- The limits along `𝒰` of vectors in `S t`. -/
def limSub {T : Type*} (𝒰 : Ultrafilter T) (S : T → Submodule ℝ V) : Submodule ℝ V where
  carrier := {v | ∃ f : T → V, (∀ᶠ t in 𝒰, f t ∈ S t) ∧ Tendsto f 𝒰 (𝓝 v)}
  zero_mem' := ⟨0, Eventually.of_forall fun t => (S t).zero_mem, tendsto_const_nhds⟩
  add_mem' := by
    rintro u v ⟨f, hf, hf'⟩ ⟨h, hh, hh'⟩
    exact ⟨fun t => f t + h t, by filter_upwards [hf, hh] with t h1 h2 using (S t).add_mem h1 h2,
      hf'.add hh'⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hf'⟩
    exact ⟨fun t => c • f t, by filter_upwards [hf] with t h1 using (S t).smul_mem c h1,
      hf'.const_smul c⟩

theorem mem_limSub {T : Type*} {𝒰 : Ultrafilter T} {S : T → Submodule ℝ V} {v : V} :
    v ∈ limSub 𝒰 S ↔ ∃ f : T → V, (∀ᶠ t in 𝒰, f t ∈ S t) ∧ Tendsto f 𝒰 (𝓝 v) := Iff.rfl

variable [T2Space V] [FiniteDimensional ℝ V]

/-- In a finite-dimensional space, a family that is bounded for one norm converges along an
ultrafilter. -/
theorem exists_tendsto_of_mem_compact {X T : Type*} [TopologicalSpace X] (𝒰 : Ultrafilter T)
    {K : Set X} (hK : IsCompact K) {f : T → X} (hf : ∀ᶠ t in 𝒰, f t ∈ K) :
    ∃ x ∈ K, Tendsto f 𝒰 (𝓝 x) :=
  hK.ultrafilter_le_nhds (𝒰.map f) (le_principal_iff.mpr hf)

theorem le_finrank_limSub {T : Type*} (𝒰 : Ultrafilter T) (S : T → Submodule ℝ V) (r : ℕ)
    (h : ∀ᶠ t in 𝒰, r ≤ finrank ℝ (S t)) : r ≤ finrank ℝ (limSub 𝒰 S) := by
  let e := toEuclidean (E := V)
  have h1 : ∀ᶠ t in 𝒰, ∃ b : Fin r → EuclideanSpace ℝ (Fin (finrank ℝ V)),
      Orthonormal ℝ b ∧ ∀ i, e.symm (b i) ∈ S t := by
    filter_upwards [h] with t ht
    let S' : Submodule ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))) := (S t).map e.toLinearEquiv.toLinearMap
    have hS' : finrank ℝ S' = finrank ℝ (S t) := LinearEquiv.finrank_map_eq e.toLinearEquiv _
    let b := stdOrthonormalBasis ℝ S'
    have hr : r ≤ finrank ℝ S' := by omega
    refine ⟨fun i => (b (Fin.castLE hr i) : EuclideanSpace ℝ (Fin (finrank ℝ V))), ?_, fun i => ?_⟩
    · exact (b.orthonormal.comp_linearIsometry S'.subtypeₗᵢ).comp _ (Fin.castLE_injective hr)
    · obtain ⟨v, hv, hve⟩ := (b (Fin.castLE hr i)).2
      have h3 : e.symm (b (Fin.castLE hr i) : EuclideanSpace ℝ (Fin (finrank ℝ V))) = v := by
        rw [← hve]; exact e.symm_apply_apply v
      change e.symm (b (Fin.castLE hr i) : EuclideanSpace ℝ (Fin (finrank ℝ V))) ∈ S t
      rw [h3]; exact hv
  have h2 : ∀ t, ∃ b : Fin r → EuclideanSpace ℝ (Fin (finrank ℝ V)),
      (∃ b' : Fin r → EuclideanSpace ℝ (Fin (finrank ℝ V)),
        Orthonormal ℝ b' ∧ ∀ i, e.symm (b' i) ∈ S t) →
      Orthonormal ℝ b ∧ ∀ i, e.symm (b i) ∈ S t := by
    intro t
    by_cases ht : ∃ b' : Fin r → EuclideanSpace ℝ (Fin (finrank ℝ V)),
        Orthonormal ℝ b' ∧ ∀ i, e.symm (b' i) ∈ S t
    · exact ⟨ht.choose, fun _ => ht.choose_spec⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose b hb' using h2
  have hb : ∀ᶠ t in 𝒰, Orthonormal ℝ (b t) ∧ ∀ i, e.symm (b t i) ∈ S t :=
    h1.mono fun t ht => hb' t ht
  have hcpt : ∀ i, ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ V))) 1,
      Tendsto (fun t => b t i) 𝒰 (𝓝 x) := fun i => by
    refine exists_tendsto_of_mem_compact 𝒰 (isCompact_closedBall _ _) ?_
    filter_upwards [hb] with t ht
    simp [ht.1.1 i]
  choose x _ hx using hcpt
  have hxo : Orthonormal ℝ x := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique ((hx i).inner (hx j)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb] with t ht
    exact (orthonormal_iff_ite.mp ht.1 i j).symm
  have hmem : ∀ i, e.symm (x i) ∈ limSub 𝒰 S := fun i =>
    ⟨fun t => e.symm (b t i), hb.mono fun t ht => ht.2 i,
      (e.symm.continuous.tendsto _).comp (hx i)⟩
  have hli : LinearIndependent ℝ fun i => (⟨e.symm (x i), hmem i⟩ : limSub 𝒰 S) := by
    refine LinearIndependent.of_comp (limSub 𝒰 S).subtype ?_
    exact hxo.linearIndependent.map' e.symm.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  simpa using hli.fintype_card_le_finrank

theorem finrank_limSub_le {T : Type*} (𝒰 : Ultrafilter T) (S : T → Submodule ℝ V) (r : ℕ)
    (h : ∀ᶠ t in 𝒰, finrank ℝ (S t) ≤ r) : finrank ℝ (limSub 𝒰 S) ≤ r := by
  let e := toEuclidean (E := V)
  let b := finBasis ℝ (limSub 𝒰 S)
  choose f hf hf' using fun i => (b i).2
  have h1 : LinearIndependent ℝ fun i => e (b i : V) :=
    (b.linearIndependent.map' (limSub 𝒰 S).subtype (Submodule.ker_subtype _)).map'
      e.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  have h2 : Tendsto (fun t i => e (f i t)) 𝒰 (𝓝 fun i => e (b i : V)) :=
    tendsto_pi_nhds.mpr fun i => (e.continuous.tendsto _).comp (hf' i)
  have h3 := h2.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h1)
  obtain ⟨t, ht1, ht2, ht3⟩ := (h3.and ((eventually_all.mpr hf).and h)).exists
  have h4 : LinearIndependent ℝ fun i => (⟨f i t, ht2 i⟩ : S t) := by
    refine LinearIndependent.of_comp ((e.toLinearEquiv.toLinearMap).comp (S t).subtype) ?_
    exact ht1
  have h5 := h4.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h5
  exact h5.trans ht3

end GoldmanDenseOrbits.Positive
