-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Haar
public import GoldmanDenseOrbits.Main.GoodPoint
public import GoldmanDenseOrbits.Main.TwistGroup

/-!
# The averaging kernels

The character space is compact and metrizable, and the averages of the powers of a twist converge
weakly, along every orbit, to the pushforward of a Haar probability under twisting (display (16)).
-/

@[expose] public noncomputable section

open scoped Topology
open MeasureTheory Set Filter ProbabilityTheory TopologicalSpace

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Topology of the character space -/

theorem charSpace_t2 [CompactSpace G] : T2Space (CharSpace g G) := by
  have hq : IsOpenQuotientMap (CharSpace.mk : Rep g G → CharSpace g G) :=
    ⟨CharSpace.mk_surjective, CharSpace.continuous_mk, isOpenMap_mk⟩
  rw [t2_iff_isClosed_diagonal, ← (hq.prodMap hq).isQuotientMap.isClosed_preimage]
  have h1 : Prod.map CharSpace.mk CharSpace.mk ⁻¹' diagonal (CharSpace g G) =
      range fun p : G × Rep g G => (p.1 • p.2, p.2) := by
    ext ⟨a, b⟩
    simp only [mem_preimage, Prod.map_apply, mem_diagonal_iff, mem_range, Prod.mk.injEq, Prod.exists,
      exists_eq_right]
    exact CharSpace.mk_eq_mk
  rw [h1]
  exact (isCompact_range (by fun_prop)).isClosed

theorem charSpace_compact [CompactSpace G] : CompactSpace (CharSpace g G) :=
  CharSpace.mk_surjective.compactSpace CharSpace.continuous_mk

theorem charSpace_metrizable [CompactSpace G] : MetrizableSpace (CharSpace g G) := by
  have := charSpace_t2 (g := g) (G := G)
  have := charSpace_compact (g := g) (G := G)
  exact metrizableSpace_of_t3_secondCountable _

theorem countable_mcg (g : ℕ) : Countable (mcg g) := by
  have h : Function.Injective fun (φ : mcg g) (s : Gen g) =>
      (φ : MulAut (FreeGroup (Gen g))) (.of s) := fun φ ψ h => mcg_ext (congrFun h)
  exact h.countable

/-! ### Twisting by powers of the holonomy -/

section Twist

variable [NeZero g] (ψ : mcg g) (ρ : Rep g G)

/-- The holonomy along the curve, as an element of its centralizer, to the power `-k`. -/
def holInv (k : ℕ) : Subgroup.centralizer {ρ.ev (curve ψ)} :=
  ⟨(ρ.ev (curve ψ))⁻¹ ^ k, Subgroup.mem_centralizer_singleton_iff.mpr
    (((Commute.refl (ρ.ev (curve ψ))).inv_left).pow_left k)⟩

theorem twist_conj (k : ℕ) : twist ψ ^ k = ψ * twist (1 : mcg g) ^ k * ψ⁻¹ := by
  have h1 : twist ψ = ψ * twist (1 : mcg g) * ψ⁻¹ := by simp [twist]
  rw [h1, conj_pow]

theorem twistBy_holInv (k : ℕ) : twistBy ψ ρ (holInv ψ ρ k) = twist ψ ^ k • ρ := by
  rw [twist_conj, mul_smul, mul_smul, twistBy]
  congr 1
  obtain ⟨h1, h2, h3⟩ := twist_pow_val (ψ⁻¹ • ρ) k
  refine Rep.ext ?_
  rintro ⟨j, b⟩
  rcases eq_or_ne j 0 with rfl | hj
  · cases b
    · rw [h1]; simp [insertB]
    · rw [h2, ofHom_ev]; simp [insertB, holInv]
  · rw [h3 j hj b]; simp [insertB, hj]

theorem continuous_twistBy : Continuous fun z => twistBy ψ ρ z := by
  have h1 : Continuous fun z : Subgroup.centralizer {ρ.ev (curve ψ)} => insertB (ψ⁻¹ • ρ) (z : G) (by
      rw [ofHom_ev]; exact (Subgroup.mem_centralizer_singleton_iff.mp z.2)) := by
    refine Rep.continuous_iff.mpr fun s => ?_
    rcases eq_or_ne s (0, true) with rfl | hs
    · simp only [insertB, Function.update_self]
      exact continuous_const.mul continuous_subtype_val
    · simp only [insertB, ne_eq, hs, not_false_eq_true, Function.update_of_ne]
      exact continuous_const
  exact h1.const_smul ψ

/-- The powers of the holonomy and of its inverse have the same closure in the group. -/
theorem image_closure_holInv (k : ℕ) :
    (fun z : Subgroup.centralizer {ρ.ev (curve ψ)} => (z : G)) ''
        closure (Subgroup.zpowers (holInv ψ ρ k) : Set (Subgroup.centralizer {ρ.ev (curve ψ)})) =
      closure (Subgroup.zpowers (ρ.ev (curve ψ) ^ k) : Set G) := by
  have hcl : IsClosed (Subgroup.centralizer {ρ.ev (curve ψ)} : Set G) := Set.isClosed_centralizer _
  refine (hcl.isClosedEmbedding_subtypeVal.closure_image_eq _).symm.trans ?_
  congr 1
  have h1 := (Subgroup.centralizer {ρ.ev (curve ψ)}).subtype.map_zpowers (holInv ψ ρ k)
  have h2 : (Subgroup.centralizer {ρ.ev (curve ψ)}).subtype (holInv ψ ρ k) =
      (ρ.ev (curve ψ) ^ k)⁻¹ := by simp [holInv]
  rw [h2, Subgroup.zpowers_inv] at h1
  exact congrArg SetLike.coe h1

/-- **The averages of the powers of a twist converge.** The limit is the pushforward (16), and it is the
same for all powers whose holonomies generate the same closed group. -/
theorem exists_average [CompactSpace G] (m : ℕ) :
    ∃ P : ProbabilityMeasure (CharSpace g G), twistAverage ψ m ρ (P : Measure (CharSpace g G)) ∧
      ∀ k : ℕ, closure (Subgroup.zpowers (ρ.ev (curve ψ) ^ k) : Set G) =
          closure (Subgroup.zpowers (ρ.ev (curve ψ) ^ m) : Set G) →
        Tendsto (fun N => (empiricalMeasure (twist ψ ^ k • ·) (CharSpace.mk ρ)
          N).toProbabilityMeasure) atTop (𝓝 P) := by
  have := charSpace_t2 (g := g) (G := G)
  let Z := Subgroup.centralizer {ρ.ev (curve ψ)}
  have hcl : IsClosed (Z : Set G) := Set.isClosed_centralizer _
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hcl.isCompact
  let C : Subgroup Z := (Subgroup.zpowers (holInv ψ ρ m)).topologicalClosure
  have hC : IsClosed (C : Set Z) := isClosed_closure
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  have : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨θ, hθ, hinv⟩ := exists_haar (C := C)
  let F : C → CharSpace g G := fun z => CharSpace.mk (twistBy ψ ρ z.1)
  have hF : Continuous F :=
    CharSpace.continuous_mk.comp ((continuous_twistBy ψ ρ).comp continuous_subtype_val)
  refine ⟨θ.toProbabilityMeasure.map F, ⟨C, θ, image_closure_holInv ψ ρ m, hθ, hinv, rfl⟩, ?_⟩
  intro k hk
  -- the `k`-th power generates the same group
  have hset : closure (Subgroup.zpowers (holInv ψ ρ k) : Set Z) = (C : Set Z) := by
    refine (Subtype.val_injective.image_injective) ?_
    exact (image_closure_holInv ψ ρ k).trans (hk.trans (image_closure_holInv ψ ρ m).symm)
  have hmem : holInv ψ ρ k ∈ C := by
    have h1 : holInv ψ ρ k ∈ (C : Set Z) := hset ▸ subset_closure (Subgroup.mem_zpowers _)
    exact h1
  let c : C := ⟨holInv ψ ρ k, hmem⟩
  have hd : Dense (Subgroup.zpowers c : Set C) := by
    rw [Subtype.dense_iff]
    have h1 : ((↑) : C → Z) '' (Subgroup.zpowers c : Set C) = Subgroup.zpowers (holInv ψ ρ k) :=
      congrArg SetLike.coe (C.subtype.map_zpowers c)
    exact hset.symm.subset.trans (closure_mono h1.symm.subset)
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_empirical_haar c hd θ hinv) hF
  refine h2.congr fun N => Subtype.ext ?_
  refine (empirical_map _ _ c hF.measurable (fun j => ?_) N).symm
  have h3 : (c ^ j : C).1 = holInv ψ ρ (k * j) := by
    refine Subtype.ext ?_
    simp [c, holInv, pow_mul]
  change _ = CharSpace.mk (twistBy ψ ρ (c ^ j : C).1)
  rw [h3, twistBy_holInv, smul_iterate_apply, ← pow_mul]
  rfl

end Twist

/-- **The kernels (16).** -/
theorem kernels [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    KernelStmt g G := by
  have := isCompact_group hG
  have hmet := charSpace_metrizable (g := g) (G := G)
  refine ⟨hmet, countable_mcg g, fun m hm => ?_⟩
  choose rep hrep using CharSpace.mk_surjective (g := g) (G := G)
  choose P hPa hPt using fun (ψ : mcg g) (ρ : Rep g G) => exists_average ψ ρ (m ψ)
  -- the limit depends only on the character
  have hP : ∀ ψ ρ, P ψ (rep (CharSpace.mk ρ)) = P ψ ρ := fun ψ ρ => by
    have h1 := hPt ψ (rep (CharSpace.mk ρ)) (m ψ) rfl
    rw [hrep] at h1
    exact tendsto_nhds_unique h1 (hPt ψ ρ (m ψ) rfl)
  have hT : ∀ ψ x, Tendsto (fun N => (empiricalMeasure (twist ψ ^ m ψ • ·) x N).toProbabilityMeasure)
      atTop (𝓝 (P ψ (rep x))) := fun ψ x => by
    have h1 := hPt ψ (rep x) (m ψ) rfl
    rwa [hrep] at h1
  let K : mcg g → Kernel (CharSpace g G) (CharSpace g G) := fun ψ =>
    ⟨fun x => (P ψ (rep x) : Measure (CharSpace g G)),
      measurable_limit (continuous_const_smul (twist ψ ^ m ψ)).measurable _ (hT ψ)⟩
  have hK : ∀ ψ x, K ψ x = (P ψ (rep x) : Measure (CharSpace g G)) := fun _ _ => rfl
  refine ⟨K, fun ψ => ⟨fun x => ?_⟩, fun ψ ρ => ?_, fun ψ x => hT ψ x, fun ψ ρ hgen => ?_⟩
  · rw [hK]; infer_instance
  · rw [hK, hP]; exact hPa ψ ρ
  · have h1 := hPt ψ ρ 1 (by rw [pow_one, closure_zpowers_pow _ hgen.isConnected (hm ψ)])
    simp only [pow_one] at h1
    rw [← hP] at h1
    exact h1

end GoldmanDenseOrbits
