-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Twist

/-!
# The algebra of block operators

* `blockAlg τ`: the block operators form an algebra, and the infinitesimal twists lie in it.
* `finrank_blockAlg_le`: its dimension at `ρ` is at most its dimension at `σ`, if the same holds for every
  block with values in a simple ideal.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The algebra -/

/-- Homomorphisms from the surface group to the real numbers. -/
abbrev RealHom (g : ℕ) := Additive (SurfaceGroup g) →+ ℝ

theorem ev_centre (τ : Rep g G) (x : SurfaceGroup g) {X : Mat n} (hX : X ∈ centreAlg G) :
    Ad (τ.ev x) X = X := (mem_centreAlg.mp hX).2 _

/-- The cocycle `x ↦ θ(x) X` for a central vector `X`. -/
def cenC (τ : Rep g G) (θ : RealHom g) : centreAlg G →ₗ[ℝ] Z1 τ where
  toFun X := ⟨fun x => θ (Additive.ofMul x) • (X : Mat n), fun x =>
    Submodule.smul_mem _ _ (centreAlg_le X.2), fun x y => by
      change θ (Additive.ofMul (x * y)) • (X : Mat n) = θ (Additive.ofMul x) • (X : Mat n) +
        Ad (τ.ev x) (θ (Additive.ofMul y) • (X : Mat n))
      rw [map_smul, ev_centre τ x X.2, ofMul_mul, map_add, add_smul]⟩
  map_add' X Y := Subtype.ext (funext fun x => smul_add _ _ _)
  map_smul' r X := Subtype.ext (funext fun x => smul_comm _ _ _)

theorem cenC_apply (τ : Rep g G) (θ : RealHom g) (X : centreAlg G) (x : SurfaceGroup g) :
    (cenC τ θ X).1 x = θ (Additive.ofMul x) • (X : Mat n) := rfl

/-- The block operators form an algebra. -/
def blockAlg (τ : Rep g G) : Subalgebra ℝ (Module.End ℝ (H1 τ)) where
  carrier := {T | IsBlockOperator τ T}
  algebraMap_mem' r := by
    refine ⟨fun W _ u hu => ⟨r • u, fun x => W.smul_mem r (hu x), by simp [Module.algebraMap_end_apply]⟩,
      r • 1, fun θ X _ u v hu hv => ?_⟩
    have h1 : v = r • u := Subtype.ext (funext fun x => by
      rw [hv]
      change (r * θ _) • X = r • u.1 x
      rw [hu, smul_smul])
    rw [h1]; simp [Module.algebraMap_end_apply]
  mul_mem' := by
    rintro T T' ⟨h1, S, h2⟩ ⟨h1', S', h2'⟩
    refine ⟨fun W hW u hu => ?_, S * S', fun θ X hX u v hu hv => ?_⟩
    · obtain ⟨a, ha, ha'⟩ := h1' W hW u hu
      obtain ⟨b, hb, hb'⟩ := h1 W hW a ha
      exact ⟨b, hb, by rw [Module.End.mul_apply, ha', hb']⟩
    · rw [Module.End.mul_apply, h2' θ X hX u (cenC τ (S' θ) ⟨X, hX⟩) hu fun x => rfl]
      exact h2 (S' θ) X hX _ v (fun x => rfl) hv
  add_mem' := by
    rintro T T' ⟨h1, S, h2⟩ ⟨h1', S', h2'⟩
    refine ⟨fun W hW u hu => ?_, S + S', fun θ X hX u v hu hv => ?_⟩
    · obtain ⟨a, ha, ha'⟩ := h1' W hW u hu
      obtain ⟨b, hb, hb'⟩ := h1 W hW u hu
      exact ⟨b + a, fun x => W.add_mem (hb x) (ha x), by rw [LinearMap.add_apply, ha', hb', map_add]⟩
    · have h3 : v = cenC τ (S θ) ⟨X, hX⟩ + cenC τ (S' θ) ⟨X, hX⟩ := Subtype.ext (funext fun x => by
        rw [hv]
        change (S θ _ + S' θ _) • X = S θ _ • X + S' θ _ • X
        rw [add_smul])
      rw [h3, map_add, LinearMap.add_apply, h2 θ X hX u (cenC τ (S θ) ⟨X, hX⟩) hu fun x => rfl,
        h2' θ X hX u (cenC τ (S' θ) ⟨X, hX⟩) hu fun x => rfl]

theorem mem_blockAlg {τ : Rep g G} {T : Module.End ℝ (H1 τ)} : T ∈ blockAlg τ ↔ IsBlockOperator τ T := Iff.rfl

/-! ### Infinitesimal twists are block operators -/

section Twists

variable [NeZero g]

/-- The homomorphism that is `1` on `b_1` and `0` on the other generators. -/
def etaHom₀ (g : ℕ) [NeZero g] : SurfaceGroup g →* Multiplicative ℝ :=
  PresentedGroup.toGroup
    (f := fun s => Multiplicative.ofAdd (if s = ((0, true) : Gen g) then (1 : ℝ) else 0)) (by
      rintro r rfl
      rw [lift_relator]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      rw [commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _)

/-- The homomorphism that is `1` on `ψ(b_1)` and `0` on the other generators `ψ(s)`. -/
def etaHom (ψ : mcg g) : RealHom g :=
  MonoidHom.toAdditiveLeft ((etaHom₀ g).comp (mcgAct ψ⁻¹))

omit [NeZero g] in
theorem mcgAct_word (φ : mcg g) (w : FreeGroup (Gen g)) :
    mcgAct φ (word w) = word ((φ : MulAut (FreeGroup (Gen g))) w) := by
  have h1 : (mcgAct φ).comp (PresentedGroup.mk {relator g}) =
      (PresentedGroup.mk {relator g}).comp (φ : MulAut (FreeGroup (Gen g))).toMonoidHom := by
    ext s
    change mcgAct φ (PresentedGroup.of s) = _
    unfold mcgAct
    rw [PresentedGroup.toGroup.of]
    rfl
  exact DFunLike.congr_fun h1 w

theorem etaHom_gen (ψ : mcg g) (s : Gen g) :
    etaHom ψ (Additive.ofMul (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)))) =
      if s = (0, true) then 1 else 0 := by
  change Multiplicative.toAdd (etaHom₀ g (mcgAct ψ⁻¹ (word _))) = _
  rw [mcgAct_word]
  have h1 : ((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)) =
      FreeGroup.of s := (ψ : MulAut (FreeGroup (Gen g))).symm_apply_apply _
  rw [h1]
  exact congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)

variable (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ)

omit [NeZero g] in
/-- The projection to a fixed Lie space preserves the stable subspaces. -/
theorem orthProj_fix_mem {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (h : G) {X : Mat n} (hX : X ∈ W) :
    orthProj (fixAlg h) X ∈ W := by
  have h1 : orthProj (fixAlg h) X = orthProj W (orthProj (fixAlg h) X) := by
    have hfix : ∀ Z ∈ fixAlg h, orthProj W Z ∈ fixAlg h := fun Z hZ =>
      mem_fixAlg.mpr ⟨hW.1 (orthProj_mem _ _), by rw [← orthProj_Ad hW.2, (mem_fixAlg.mp hZ).2]⟩
    refine orthProj_unique (hfix _ (orthProj_mem _ _)) fun Z hZ => ?_
    rw [ip_sub_left, ip_orthProj_comm, ip_orthProj_left _ _ (hfix Z hZ), ← ip_orthProj_comm,
      orthProj_of_mem hX, sub_self]
  rw [h1]; exact orthProj_mem _ _

omit [NeZero g] in
theorem orthProj_fix_centre (h : G) {X : Mat n} (hX : X ∈ centreAlg G) : orthProj (fixAlg h) X = X :=
  orthProj_of_mem (mem_fixAlg.mpr ⟨centreAlg_le hX, (mem_centreAlg.mp hX).2 h⟩)

theorem twC_mem (ψ : mcg g) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W)
    {X : fixAlg (τ.ev (curve ψ))} (hX : (X : Mat n) ∈ W) : twC hL hO ψ X ∈ Z1W τ W := by
  intro x
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  rw [show PresentedGroup.mk _ w = word w from rfl, twC_word]
  refine fox_mem _ hW.2 (fun s => ?_) _
  rw [twVal]
  rcases eq_or_ne s (0, true) with rfl | hs
  · rw [Pi.single_eq_same]; exact hW.2 _ _ hX
  · rw [Pi.single_eq_of_ne hs]; exact W.zero_mem

theorem twC_centre (ψ : mcg g) (X : fixAlg (τ.ev (curve ψ))) (hX : (X : Mat n) ∈ centreAlg G) :
    twC hL hO ψ X = cenC τ (etaHom ψ) ⟨X, hX⟩ := by
  refine Z1.ext_gen ψ fun s => ?_
  rw [twC_gen, cenC_apply, etaHom_gen, twVal]
  rcases eq_or_ne s (0, true) with rfl | hs
  · rw [Pi.single_eq_same, ite_eq_left rfl, one_smul]
    exact (mem_centreAlg.mp hX).2 _
  · rw [Pi.single_eq_of_ne hs, ite_eq_right hs, zero_smul]

/-- The infinitesimal twists are block operators. -/
theorem NT_mem_blockAlg (ψ : mcg g) : NT hL hO ψ ∈ blockAlg τ := by
  refine ⟨fun W hW u hu => ?_, ?_⟩
  · refine ⟨-twC hL hO ψ (projTo _ (u.1 (curve ψ))), ?_, by rw [NT_mk, map_neg]⟩
    exact (Z1W τ W).neg_mem (twC_mem hL hO ψ hW.1 (orthProj_fix_mem hW.1 _ (hu _)))
  · let S : Module.End ℝ (RealHom g) :=
      { toFun := fun θ => -(θ (Additive.ofMul (curve ψ)) • etaHom ψ)
        map_add' := fun θ θ' => by rw [AddMonoidHom.add_apply, add_smul, neg_add]
        map_smul' := fun r θ => by
          change -((r * θ _) • etaHom ψ) = r • -(θ _ • etaHom ψ)
          rw [mul_smul, smul_neg] }
    refine ⟨S, fun θ X hX u v hu hv => ?_⟩
    rw [NT_mk, ← map_neg]
    congr 1
    have h1 : ((projTo (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ)) : fixAlg (τ.ev (curve ψ))) : Mat n) =
        θ (Additive.ofMul (curve ψ)) • X := by
      change orthProj _ _ = _
      rw [hu, map_smul, orthProj_fix_centre _ hX]
    set Y : fixAlg (τ.ev (curve ψ)) := projTo (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ))
    have h2 : (Y : Mat n) ∈ centreAlg G := by
      rw [h1]; exact Submodule.smul_mem _ _ hX
    rw [twC_centre hL hO ψ _ h2]
    refine Subtype.ext (funext fun x => ?_)
    rw [hv]
    change -(etaHom ψ (Additive.ofMul x) • (Y : Mat n)) =
      (-(θ (Additive.ofMul (curve ψ)) * etaHom ψ (Additive.ofMul x))) • X
    rw [h1, smul_smul, neg_smul, mul_comm]

include hL hO in
/-- Where `ω` is nondegenerate, the algebra of the infinitesimal twists consists of block operators. -/
theorem twistAlg_le (hnd : Nondeg τ) : twistAlg τ ≤ blockAlg τ := by
  refine Algebra.adjoin_le ?_
  rintro N ⟨ψ, -, hN⟩
  rw [eq_NT hL hO hnd hN]
  exact NT_mem_blockAlg hL hO ψ

end Twists

/-! ### Comparing the algebras at two representations -/

/-- Two finite-dimensional subspaces, the second of larger dimension. -/
theorem exists_inj_pair {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (S : Submodule ℝ V) (S' : Submodule ℝ V')
    (h : finrank ℝ S ≤ finrank ℝ S') : ∃ (I : V →ₗ[ℝ] V') (P : V' →ₗ[ℝ] V),
      (∀ v, I v ∈ S') ∧ (∀ v, P v ∈ S) ∧ ∀ v ∈ S, P (I v) = v := by
  obtain ⟨j, hj⟩ : ∃ j : S →ₗ[ℝ] S', Function.Injective j := by
    let b := Module.finBasis ℝ S
    let b' := Module.finBasis ℝ S'
    refine ⟨b.constr ℝ (b' ∘ Fin.castLE h), ?_⟩
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot_of_injective ?_
    exact (b.injective_constr_of_linearIndependent
      (b'.linearIndependent.comp _ (Fin.castLE_injective h)))
  obtain ⟨q, hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  obtain ⟨p', hp'⟩ := S'.subtype.exists_leftInverse_of_injective S'.ker_subtype
  refine ⟨S'.subtype ∘ₗ j ∘ₗ p, S.subtype ∘ₗ q ∘ₗ p', fun v => (j (p v)).2, fun v => (q (p' v)).2,
    fun v hv => ?_⟩
  have h1 : p v = ⟨v, hv⟩ := LinearMap.congr_fun hp ⟨v, hv⟩
  have h2 : p' (j ⟨v, hv⟩ : V') = j ⟨v, hv⟩ := LinearMap.congr_fun hp' (j ⟨v, hv⟩)
  have h3 : q (j ⟨v, hv⟩) = ⟨v, hv⟩ := LinearMap.congr_fun hq ⟨v, hv⟩
  change (q (p' (j (p v) : V')) : V) = v
  rw [h1, h2, h3]

/-- The map between the cohomologies that is given on every block by a linear map and is the identity on the
central block. -/
def blockMap (hL : LieFacts G) (τ σ : Rep g G) (I : ideals hL → H1 τ →ₗ[ℝ] H1 σ) : H1 τ →ₗ[ℝ] H1 σ :=
  (B1 τ).liftQ ((B1 σ).mkQ ∘ₗ cenZ τ σ +
    ∑ W : ideals hL, I W ∘ₗ (B1 τ).mkQ ∘ₗ projZ τ (mem_ideals.mp W.2).1) fun u hu => by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.sum_apply]
      simp only [LinearMap.comp_apply]
      rw [cenZ_B1 σ hu, map_zero, zero_add]
      refine Finset.sum_eq_zero fun W _ => ?_
      rw [(Submodule.Quotient.mk_eq_zero (B1 τ)).mpr (projZ_B1 (mem_ideals.mp W.2).1 hu) |>
        (show (B1 τ).mkQ _ = _ from ·), map_zero]

theorem blockMap_mk (hL : LieFacts G) (τ σ : Rep g G) (I : ideals hL → H1 τ →ₗ[ℝ] H1 σ) (u : Z1 τ) :
    blockMap hL τ σ I ((B1 τ).mkQ u) = (B1 σ).mkQ (cenZ τ σ u) +
      ∑ W : ideals hL, I W ((B1 τ).mkQ (projZ τ (mem_ideals.mp W.2).1 u)) := by
  change ((B1 σ).mkQ ∘ₗ cenZ τ σ + ∑ W : ideals hL, _) u = _
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  rfl

theorem blockMap_ideal (hL : LieFacts G) (τ σ : Rep g G) (I : ideals hL → H1 τ →ₗ[ℝ] H1 σ)
    (W : ideals hL) {u : Z1 τ} (hu : u ∈ Z1W τ W) :
    blockMap hL τ σ I ((B1 τ).mkQ u) = I W ((B1 τ).mkQ u) := by
  classical
  have hW := mem_ideals.mp W.2
  rw [blockMap_mk, cenZ_eq_zero hL σ hW hu, map_zero, zero_add,
    Finset.sum_eq_single_of_mem W (Finset.mem_univ _), projZ_of_mem hW.1 hu]
  intro W' _ hne
  rw [projZ_eq_zero hL hW (mem_ideals.mp W'.2) (fun h => hne (Subtype.ext h.symm)) hu, map_zero, map_zero]

theorem blockMap_centre (hL : LieFacts G) (τ σ : Rep g G) (I : ideals hL → H1 τ →ₗ[ℝ] H1 σ)
    {u : Z1 τ} (hu : ∀ x, u.1 x ∈ centreAlg G) {v : Z1 σ} (hv : v.1 = u.1) :
    blockMap hL τ σ I ((B1 τ).mkQ u) = (B1 σ).mkQ v := by
  have h1 : cenZ τ σ u = v := Subtype.ext (funext fun x => by
    rw [cenZ_apply, orthProj_of_mem (hu x), hv])
  rw [blockMap_mk, h1, Finset.sum_eq_zero, add_zero]
  intro W _
  rw [projZ_centre_eq_zero hL (mem_ideals.mp W.2) hu, map_zero, map_zero]

/-- **Comparison.** If every block at `ρ` has at most the dimension of the block at `σ`, the same holds for
the algebras of block operators. -/
theorem finrank_blockAlg_le (hL : LieFacts G) {ρ σ : Rep g G} [FiniteDimensional ℝ (H1 ρ)]
    [FiniteDimensional ℝ (H1 σ)] (h : ∀ W, IsSimpleIdeal G W → finrank ℝ (VW ρ W) ≤ finrank ℝ (VW σ W)) :
    finrank ℝ (blockAlg ρ) ≤ finrank ℝ (blockAlg σ) := by
  have h1 := fun W : ideals hL => exists_inj_pair (VW ρ W) (VW σ W) (h W (mem_ideals.mp W.2))
  choose I P hI hP hPI using h1
  let i := blockMap hL ρ σ I
  let p := blockMap hL σ ρ P
  -- the maps respect the blocks
  have hi : ∀ W : ideals hL, ∀ u ∈ Z1W ρ W, ∃ v ∈ Z1W σ W, i ((B1 ρ).mkQ u) = (B1 σ).mkQ v := by
    intro W u hu
    obtain ⟨v, hv, h2⟩ := hI W ((B1 ρ).mkQ u)
    exact ⟨v, hv, by rw [h2]; exact blockMap_ideal hL ρ σ I W hu⟩
  have hp : ∀ W : ideals hL, ∀ u ∈ Z1W σ W, ∃ v ∈ Z1W ρ W, p ((B1 σ).mkQ u) = (B1 ρ).mkQ v := by
    intro W u hu
    obtain ⟨v, hv, h2⟩ := hP W ((B1 σ).mkQ u)
    exact ⟨v, hv, by rw [h2]; exact blockMap_ideal hL σ ρ P W hu⟩
  -- the composition is the identity
  have hpi : ∀ x, p (i x) = x := by
    intro x
    obtain ⟨u, rfl⟩ := (B1 ρ).mkQ_surjective x
    have hW : ∀ W : ideals hL, ∀ u ∈ Z1W ρ W, p (i ((B1 ρ).mkQ u)) = (B1 ρ).mkQ u := by
      intro W u hu
      have h2 : i ((B1 ρ).mkQ u) = I W ((B1 ρ).mkQ u) := blockMap_ideal hL ρ σ I W hu
      obtain ⟨v, hv, h3⟩ := hI W ((B1 ρ).mkQ u)
      rw [h2, ← h3, show p ((B1 σ).mkQ v) = P W ((B1 σ).mkQ v) from blockMap_ideal hL σ ρ P W hv, h3]
      exact hPI W _ ⟨u, hu, rfl⟩
    have hc : p (i ((B1 ρ).mkQ (cenZ ρ ρ u))) = (B1 ρ).mkQ (cenZ ρ ρ u) := by
      have hcm : ∀ x, (cenZ ρ ρ u).1 x ∈ centreAlg G := fun x => orthProj_mem _ _
      have h2 : i ((B1 ρ).mkQ (cenZ ρ ρ u)) = (B1 σ).mkQ (cenZ ρ σ u) :=
        blockMap_centre hL ρ σ I hcm rfl
      rw [h2]
      exact blockMap_centre hL σ ρ P (fun x => orthProj_mem _ _) rfl
    rw [cocycle_decomposition hL ρ u, map_add, map_sum, map_add, map_sum, map_add, map_sum, hc]
    congr 1
    exact Finset.sum_congr rfl fun W _ => hW W _ (projZ_mem ρ _ u)
  -- transport of block operators
  let Φ : Module.End ℝ (H1 ρ) →ₗ[ℝ] Module.End ℝ (H1 σ) :=
    { toFun := fun T => i ∘ₗ T ∘ₗ p
      map_add' := fun T T' => LinearMap.ext fun x => map_add i _ _
      map_smul' := fun r T => LinearMap.ext fun x => map_smul i r _ }
  have hΦ : ∀ T ∈ blockAlg ρ, Φ T ∈ blockAlg σ := by
    rintro T ⟨h2, S, h3⟩
    refine ⟨fun W hW u hu => ?_, S, fun θ X hX u v hu hv => ?_⟩
    · obtain ⟨a, ha, ha'⟩ := hp ⟨W, mem_ideals.mpr hW⟩ u hu
      obtain ⟨b, hb, hb'⟩ := h2 W hW a ha
      obtain ⟨c, hc, hc'⟩ := hi ⟨W, mem_ideals.mpr hW⟩ b hb
      exact ⟨c, hc, by change i (T (p _)) = _; rw [ha', hb', hc']⟩
    · have hum : ∀ x, u.1 x ∈ centreAlg G := fun x => by rw [hu]; exact Submodule.smul_mem _ _ hX
      have hu' : (cenC ρ θ ⟨X, hX⟩).1 = u.1 := funext fun x => (hu x).symm
      have h4 : p ((B1 σ).mkQ u) = (B1 ρ).mkQ (cenC ρ θ ⟨X, hX⟩) := blockMap_centre hL σ ρ P hum hu'
      change i (T (p _)) = _
      rw [h4, h3 θ X hX _ (cenC ρ (S θ) ⟨X, hX⟩) (fun x => rfl) fun x => rfl]
      exact blockMap_centre hL ρ σ I (fun x => Submodule.smul_mem _ _ hX) (funext fun x => hv x)
  have hinj : Function.Injective Φ := by
    intro T T' hT
    refine LinearMap.ext fun x => ?_
    have h2 := congrArg p (LinearMap.congr_fun hT (i x))
    change p (i (T (p (i x)))) = p (i (T' (p (i x)))) at h2
    rwa [hpi, hpi, hpi] at h2
  let Φ' : Subalgebra.toSubmodule (blockAlg ρ) →ₗ[ℝ] Subalgebra.toSubmodule (blockAlg σ) :=
    Φ.restrict hΦ
  refine LinearMap.finrank_le_finrank_of_injective (f := Φ') ?_
  intro T T' hT
  exact Subtype.ext (hinj (congrArg Subtype.val hT))

end GoldmanDenseOrbits.Necessity
