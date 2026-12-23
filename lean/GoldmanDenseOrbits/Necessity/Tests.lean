-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Regular
public import GoldmanDenseOrbits.Necessity.Lie

/-!
# The centralizer test and the abelian test

Both tests pass from one point of a component to every point whose orbit is real Zariski dense.
-/

@[expose] public noncomputable section

open scoped Topology
open Set

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem continuous_of_vf {K F : Type*} [TopologicalSpace K] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : K → F}
    (hf : f ∈ vf (contAlg K) F) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, hc, v, rfl⟩ := h
    exact Continuous.smul hc continuous_const
  | zero => exact continuous_const
  | add f f' _ _ h h' => exact h.add h'
  | smul r f _ h => exact h.const_smul r

/-- A representation in general position has dense image. -/
theorem IsGoodRep.eq_top [NeZero g] {σ : Rep g G} (hσ : IsGoodRep σ) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (h : ∀ x, σ.ev x ∈ K) : K = ⊤ := by
  have h1 : (Subgroup.closure {σ.ev (curve 1), σ.ev (curveB 1)} : Set G) ⊆ K := by
    refine (Subgroup.closure_le K).mpr ?_
    rintro _ (rfl | rfl)
    · exact h _
    · exact h _
  have h2 := (hσ.pair 1).dense.mono h1
  have h3 : (K : Set G) = univ := by rw [← hK.closure_eq, h2.closure_eq]
  exact SetLike.coe_injective (by rw [h3]; rfl)

/-- The projection to a subspace, with values in the subspace. -/
def projTo (W : Submodule ℝ (Mat n)) : Mat n →ₗ[ℝ] W := (orthProj W).codRestrict W (orthProj_mem W)

theorem projTo_coe {W : Submodule ℝ (Mat n)} (X : W) : projTo W X = X :=
  Subtype.ext (orthProj_of_mem X.2)

/-- The commutator of a family of operators with an operator `T` of `W`. -/
def commMap (ι : Type*) (W : Submodule ℝ (Mat n)) :
    (ι → Module.End ℝ (Mat n)) →ₗ[ℝ] (W →ₗ[ℝ] W) →ₗ[ℝ] (ι → W →ₗ[ℝ] Mat n) :=
  LinearMap.mk₂ ℝ
    (fun D T s => D s ∘ₗ W.subtype ∘ₗ T - W.subtype ∘ₗ T ∘ₗ projTo W ∘ₗ D s ∘ₗ W.subtype)
    (fun D D' T => by ext; simp; abel)
    (fun r D T => by ext; simp [mul_sub])
    (fun D T T' => by ext; simp; abel)
    (fun r D T => by ext; simp [mul_sub])

theorem commMap_eq_zero {ι : Type*} {W : Submodule ℝ (Mat n)} {k : ι → G}
    (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {T : W →ₗ[ℝ] W} :
    commMap ι W (fun s => Ad (k s)) T = 0 ↔
      ∀ s, ∀ X : W, Ad (k s) (T X) = T ⟨Ad (k s) X, hW _ _ X.2⟩ := by
  have h1 : ∀ s (X : W), commMap ι W (fun s => Ad (k s)) T s X =
      Ad (k s) (T X) - T ⟨Ad (k s) X, hW _ _ X.2⟩ := by
    intro s X
    change Ad (k s) (T X) - (T (projTo W (Ad (k s) X)) : Mat n) = _
    rw [show projTo W (Ad (k s) X) = ⟨Ad (k s) X, hW _ _ X.2⟩ from
      projTo_coe ⟨Ad (k s) X, hW _ _ X.2⟩]
  constructor
  · intro h s X
    have h2 := h1 s X
    rw [h] at h2
    exact sub_eq_zero.mp h2.symm
  · intro h
    ext1 s
    refine LinearMap.ext fun X => ?_
    rw [h1, h, sub_self]; rfl

theorem two_le_finrank_ker_of {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup F] [Module ℝ F] (A : V →ₗ[ℝ] F) {a b : V} (ha : A a = 0) (hb : A b = 0)
    (h : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) : 2 ≤ Module.finrank ℝ (LinearMap.ker A) := by
  have h1 : LinearIndependent ℝ ![(⟨a, ha⟩ : LinearMap.ker A), ⟨b, hb⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    exact h s t (congrArg Subtype.val hst)
  simpa using h1.fintype_card_le_finrank

theorem finrank_ker_le_one_of {V F : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup F] [Module ℝ F] (A : V →ₗ[ℝ] F) {a : V} (h : ∀ v, A v = 0 → ∃ c : ℝ, c • a = v) :
    Module.finrank ℝ (LinearMap.ker A) ≤ 1 := by
  have h1 : LinearMap.ker A ≤ Submodule.span ℝ {a} := fun v hv =>
    Submodule.mem_span_singleton.mpr (h v hv)
  exact (Submodule.finrank_mono h1).trans ((finrank_span_le_card {a}).trans (by simp))

/-- The commutators of an operator `T` of `W` with the values of a representation on the generators. -/
def commRep (W : Submodule ℝ (Mat n)) (τ : Rep g G) : (W →ₗ[ℝ] W) →ₗ[ℝ] (Gen g → W →ₗ[ℝ] Mat n) :=
  commMap (Gen g) W fun s => Ad (τ.val s)

theorem vf_commRep (W : Submodule ℝ (Mat n)) :
    (commRep W : Rep g G → _) ∈ vf (reg g G) ((W →ₗ[ℝ] W) →ₗ[ℝ] (Gen g → W →ₗ[ℝ] Mat n)) := by
  have h1 : (fun (τ : Rep g G) (s : Gen g) => Ad (τ.val s)) ∈
      vf (reg g G) (Gen g → Module.End ℝ (Mat n)) := vf_pi fun s => vf_Ad_of (vf_val s)
  exact vf_comp (F' := (W →ₗ[ℝ] W) →ₗ[ℝ] (Gen g → W →ₗ[ℝ] Mat n)) (commMap (Gen g) W) h1

theorem commRep_eq_zero {W : Submodule ℝ (Mat n)} (hst : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {τ : Rep g G}
    {T : W →ₗ[ℝ] W} : commRep W τ T = 0 ↔
      ∀ s, ∀ X : W, Ad (τ.val s) (T X) = T ⟨Ad (τ.val s) X, hst _ _ X.2⟩ := commMap_eq_zero hst

/-- At a representation in general position only the scalars commute with the image. -/
theorem scalar_of_commRep [NeZero g] (hL : LieFacts G) {σ : Rep g G} (hgood : IsGoodRep σ)
    {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) (T : W →ₗ[ℝ] W) (hT : commRep W σ T = 0) :
    ∃ c : ℝ, c • LinearMap.id = T := by
  have hst := hW.1.2
  have h4 := (commRep_eq_zero hst).mp hT
  let T' : Module.End ℝ (Mat n) := W.subtype ∘ₗ T ∘ₗ projTo W
  have hT' : ∀ Y : W, T' Y = T Y := fun Y => by
    change (T (projTo W Y) : Mat n) = _; rw [projTo_coe]
  let K : Subgroup G :=
    { carrier := {h | ∀ Y ∈ W, T' (Ad h Y) = Ad h (T' Y)}
      one_mem' := fun Y _ => by simp
      mul_mem' := fun {a b} ha hb Y hY => by
        rw [Ad_mul, ha _ (hst b Y hY), hb Y hY, Ad_mul]
      inv_mem' := fun {a} ha Y hY => by
        have h5 := ha _ (hst a⁻¹ Y hY)
        rw [Ad_Ad_inv] at h5
        rw [h5, Ad_inv_Ad] }
  have hKc : IsClosed (K : Set G) := by
    have h5 : (K : Set G) = ⋂ Y ∈ W, {h : G | T' (Ad h Y) = Ad h (T' Y)} := by
      ext h; simp [K]
    rw [h5]
    refine isClosed_biInter fun Y _ => isClosed_eq ?_ ?_
    · exact continuous_of_vf (vf_comp (T' ∘ₗ LinearMap.applyₗ Y) vf_Ad)
    · exact continuous_of_vf (vf_comp (LinearMap.applyₗ (T' Y)) vf_Ad)
  have hK : K = ⊤ := IsGoodRep.eq_top hgood hKc (Rep.ev_mem σ K fun s Y hY => by
    have h5 := h4 s ⟨Y, hY⟩
    rw [hT' ⟨Y, hY⟩, h5]
    exact hT' ⟨_, hst _ Y hY⟩)
  obtain ⟨c, hc⟩ := hL.scalar W hW T' (fun Y hY => by rw [hT' ⟨Y, hY⟩]; exact (T ⟨Y, hY⟩).2)
    fun h Y hY => (hK ▸ Subgroup.mem_top h : h ∈ K) Y hY
  refine ⟨c, LinearMap.ext fun Y => Subtype.ext ?_⟩
  rw [← hT', hc Y Y.2]
  rfl

/-- An element that acts nontrivially on a simple ideal is not a scalar there. -/
theorem independent_of_ne (hL : LieFacts G) [ConnectedSpace G] {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) {k : G} {X : Mat n} (hX : X ∈ W) (hne : Ad k X ≠ X) {a b : ℝ}
    (h5 : ∀ Y ∈ W, a • Y + b • Ad k Y = 0) : a = 0 ∧ b = 0 := by
  have hX0 : X ≠ 0 := by rintro rfl; simp at hne
  have hb : b = 0 := by
    by_contra hb
    have h6 : ∀ Y ∈ W, Ad k Y = (-(b⁻¹ * a)) • Y := fun Y hY => by
      have h7 := congrArg (b⁻¹ • ·) (h5 Y hY)
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hb, one_smul, smul_zero] at h7
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h7
    exact hne (Ad_eq_of_scalar hL hW h6 X hX)
  refine ⟨?_, hb⟩
  have h6 := h5 X hX
  rw [hb, zero_smul, add_zero] at h6
  exact (smul_eq_zero.mp h6).resolve_right hX0

/-- The operator of an element of `G` on a stable subspace. -/
def AdOn {W : Submodule ℝ (Mat n)} (hst : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (k : G) : W →ₗ[ℝ] W :=
  (Ad k).restrict fun Y hY => hst k Y hY

theorem AdOn_coe {W : Submodule ℝ (Mat n)} (hst : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (k : G) (Y : W) :
    (AdOn hst k Y : Mat n) = Ad k Y := rfl

/-- **The centralizer test.** -/
theorem centralizerTest_of_dense [NeZero g] (hL : LieFacts G) [ConnectedSpace G] [CompactSpace G]
    {Λ : Subgroup (mcg g)} {ρ σ : Rep g G} (hgood : IsGoodRep σ)
    (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ))) :
    CentralizerTest ρ := by
  intro W hW k hk X hX
  by_contra hne
  have hst := hW.1.2
  obtain ⟨f, hf, h0, h1⟩ :=
    exists_finrank_ker_le (E := W →ₗ[ℝ] W) (F := Gen g → W →ₗ[ℝ] Mat n) (vf_commRep W) σ
  obtain ⟨h, φ, -, h2⟩ := transfer hσ hZ hf h0
  have h3 := h1 _ h2
  have h4 := finrank_ker_le_one_of (V := W →ₗ[ℝ] W) (F := Gen g → W →ₗ[ℝ] Mat n) (commRep W σ)
    (scalar_of_commRep hL hgood hW)
  have hval : ∀ s, ∃ x, (h • φ • ρ).val s = h * ρ.ev x * h⁻¹ := fun s =>
    ⟨PresentedGroup.mk _ (((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)), by
      rw [Rep.conj_apply, ← Rep.hom_of (φ • ρ), Rep.hom_mcg, ← Rep.ev_mk]⟩
  have h5 : commRep W (h • φ • ρ) (AdOn hst (h * k * h⁻¹)) = 0 := by
    refine (commRep_eq_zero hst).mpr fun s Y => ?_
    obtain ⟨x, hx⟩ := hval s
    rw [AdOn_coe, AdOn_coe, hx]
    simp only [Ad_mul, Ad_inv_Ad]
    rw [hk x _ (hst _ _ Y.2)]
  have h6 : commRep W (h • φ • ρ) LinearMap.id = 0 := (commRep_eq_zero hst).mpr fun s Y => rfl
  have h7 : Ad (h * k * h⁻¹) (Ad h X) ≠ Ad h X := fun h7 => hne (by
    simp only [Ad_mul, Ad_inv_Ad] at h7
    simpa using congrArg (Ad h⁻¹) h7)
  have h8 := two_le_finrank_ker_of (V := W →ₗ[ℝ] W) (F := Gen g → W →ₗ[ℝ] Mat n)
    (commRep W (h • φ • ρ)) h6 h5 fun a b hab => independent_of_ne hL hW (hst h X hX) h7 fun Y hY => by
      have h9 := congrArg (fun S : W →ₗ[ℝ] W => (S ⟨Y, hY⟩ : Mat n)) hab
      exact h9
  exact absurd ((h8.trans h3).trans h4) (by norm_num)

/-- **The abelian test.** -/
theorem abelianTest_of_dense [NeZero g] (hP : PolynomialFacts g G) [CompactSpace G]
    {Λ : Subgroup (mcg g)} {ρ σ : Rep g G} (hab : AbelianTest σ)
    (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ))) :
    AbelianTest ρ := by
  let q : G →* TopologicalAbelianization G := QuotientGroup.mk' _
  have hq : Continuous q := continuous_quot_mk
  let R : Subgroup (TopologicalAbelianization G) := (q.comp ρ.toSurfaceGroupHom).range
  by_contra hcon
  let H : Subgroup G := R.topologicalClosure.comap q
  have hH : IsClosed (H : Set G) := R.isClosed_topologicalClosure.preimage hq
  have hHn : H.Normal := inferInstance
  have hmem : ∀ x, ρ.ev x ∈ H := fun x => R.le_topologicalClosure ⟨x, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, σ.ev x ∉ H := by
    by_contra h
    push Not at h
    refine hcon fun a => ?_
    have h1 : closure (range fun x => (QuotientGroup.mk (σ.ev x) : TopologicalAbelianization G)) ⊆
        closure (range fun x => (QuotientGroup.mk (ρ.ev x) : TopologicalAbelianization G)) := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨x, rfl⟩
      have h2 : q (σ.ev x) ∈ (R.topologicalClosure : Set _) := h x
      rw [Subgroup.topologicalClosure_coe] at h2
      exact h2
    exact h1 (hab a)
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hP.normal H hHn hH _ hx
  let f : Rep g G → ℝ := fun τ => MvPolynomial.eval (matCoords (toMat (τ.hom w))) Q
  have hf : f ∈ reg g G := eval_mem (fun i => by
    simp_rw [matCoords_eq]; exact vf_dual (vf_hom w) _) Q
  obtain ⟨h, φ, -, h1⟩ := transfer hσ hZ hf (by rw [Rep.ev_mk] at hQ1; exact hQ1)
  refine h1 (hQ0 _ ?_)
  rw [Rep.hom_conj, Rep.hom_mcg, ← Rep.ev_mk]
  exact hHn.conj_mem _ (hmem _) h

end GoldmanDenseOrbits.Necessity
