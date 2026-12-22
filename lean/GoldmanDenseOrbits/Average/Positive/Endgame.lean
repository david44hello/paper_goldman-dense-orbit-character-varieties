-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Motion

/-!
# A space of cocycles stable under twists is everything

Let `S` be a space of cocycles at a representation that passes the four tests. If `S` contains the
coboundaries, is stable under the infinitesimal twists at regular holonomies, and contains the twist
cocycles in the directions of the Lie algebras of the cyclic closures, then `S` contains all cocycles.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} [NeZero g] {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

section Stable

variable {ρ : Rep g G} {S : Submodule ℝ (Z1 ρ)}

/-- Stability under infinitesimal twists at regular holonomies. -/
def TwistStable (S : Submodule ℝ (Z1 ρ)) : Prop :=
  ∀ ψ : mcg g, IsRegularElt (ρ.ev (curve ψ)) → ∀ u ∈ S, ∀ P ∈ fixAlg (ρ.ev (curve ψ)),
    (∀ Y ∈ fixAlg (ρ.ev (curve ψ)), ip (u.1 (curve ψ) - P) Y = 0) →
      ∀ u' : Z1 ρ, (∀ v ∈ Z1 ρ, omega ρ u'.1 v = ip P (v (curve ψ))) → u' ∈ S

/-- The algebra of infinitesimal twists preserves `S`. -/
theorem twistAlg_stable (hB : B1 ρ ≤ S) (hS : TwistStable S) {T : Module.End ℝ (H1 ρ)}
    (hT : T ∈ twistAlg ρ) {u u' : Z1 ρ} (hu : u ∈ S) (huu' : (B1 ρ).mkQ u' = T ((B1 ρ).mkQ u)) :
    u' ∈ S := by
  let Sb : Submodule ℝ (H1 ρ) := S.map (B1 ρ).mkQ
  have hSb : ∀ v : Z1 ρ, (B1 ρ).mkQ v ∈ Sb → v ∈ S := by
    intro v hv
    have h1 : v ∈ Sb.comap (B1 ρ).mkQ := hv
    rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr hB] at h1
  let St : Subalgebra ℝ (Module.End ℝ (H1 ρ)) :=
    { carrier := {T | ∀ q ∈ Sb, T q ∈ Sb}
      mul_mem' := fun ha hb q hq => ha _ (hb q hq)
      add_mem' := fun ha hb q hq => Sb.add_mem (ha q hq) (hb q hq)
      algebraMap_mem' := fun r q hq => by
        rw [Module.algebraMap_end_apply]; exact Sb.smul_mem r hq }
  have h1 : twistAlg ρ ≤ St := by
    refine Algebra.adjoin_le ?_
    rintro N ⟨ψ, hreg, hN⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨v', hv'⟩ := (B1 ρ).mkQ_surjective (N ((B1 ρ).mkQ v))
    rw [← hv']
    refine ⟨v', hS ψ hreg v hv (orthProj (fixAlg (ρ.ev (curve ψ))) (v.1 (curve ψ))) (orthProj_mem _ _)
      (fun Y hY => ip_sub_orthProj _ _ hY) v' fun w hw => ?_, rfl⟩
    exact hN v v' ⟨w, hw⟩ hv' _ (orthProj_mem _ _) fun Y hY => ip_sub_orthProj _ _ hY
  refine hSb u' ?_
  rw [huu']
  exact h1 hT _ ⟨u, hu, rfl⟩

/-- `ω (·, v)` as a linear form on cocycles. -/
def omegaForm (ρ : Rep g G) (v : SurfaceGroup g → Mat n) : Z1 ρ →ₗ[ℝ] ℝ where
  toFun u := omega ρ u.1 v
  map_add' u u' := omega_add_left ρ u.1 u'.1 v
  map_smul' r u := omega_smul_left ρ r u.1 v

/-- **Simple blocks.** The rank one operators `u ↦ ω (u, w') w` of a simple block preserve `S`. -/
theorem simple_transfer (hL : LieFacts G) (hO : OmegaFacts ρ) (halg : AlgebraTest ρ) (hB : B1 ρ ≤ S)
    (hS : TwistStable S) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) {w w' : Z1 ρ}
    (hw : ∀ x, w.1 x ∈ W) (hw' : ∀ x, w'.1 x ∈ W) {u : Z1 ρ} (hu : u ∈ S) :
    omega ρ u.1 w'.1 • w ∈ S := by
  have hvan : B1 ρ ≤ LinearMap.ker (omegaForm ρ w'.1) := fun b hb => hO.left b hb w'
  let T : Module.End ℝ (H1 ρ) := ((B1 ρ).liftQ (omegaForm ρ w'.1) hvan).smulRight ((B1 ρ).mkQ w)
  have hT : ∀ v : Z1 ρ, T ((B1 ρ).mkQ v) = (B1 ρ).mkQ (omega ρ v.1 w'.1 • w) := fun v => rfl
  have hblock : IsBlockOperator ρ T := by
    refine ⟨fun W' hW' v hv => ?_, 0, fun θ X hX v v' hv hv' => ?_⟩
    · refine ⟨omega ρ v.1 w'.1 • w, fun x => ?_, hT v⟩
      rcases eq_or_ne W' W with rfl | hne
      · exact W'.smul_mem _ (hw x)
      · rw [omega_eq_zero ρ fun x y z => hL.orth W' W hW' hW hne _ (hv x) _ (hW.1.2 _ _ (hw' z)),
          zero_smul]
        exact W'.zero_mem
    · rw [hT, omega_eq_zero ρ fun x y z => ?_, zero_smul]
      · congr 1
        refine Subtype.ext (funext fun x => ?_)
        rw [hv']; simp
      · rw [hv, ip_comm]
        exact hL.orth_centre W hW _ (hW.1.2 _ _ (hw' z)) _ (Submodule.smul_mem _ _ hX)
  exact twistAlg_stable hB hS ((halg T).mpr hblock) hu (hT u).symm

/-! ### The central block -/

/-- The cocycle `θ ⊗ Z` for a central `Z`. -/
def centreCocycle (ρ : Rep g G) (θ : Additive (SurfaceGroup g) →+ ℝ) : centreAlg G →ₗ[ℝ] Z1 ρ where
  toFun Z := ⟨fun x => θ (Additive.ofMul x) • (Z : Mat n),
    fun x => (lieAlg G).smul_mem _ Z.2.1, fun x y => by
      change θ (Additive.ofMul (x * y)) • (Z : Mat n) = θ (Additive.ofMul x) • (Z : Mat n) +
        Ad (ρ.ev x) (θ (Additive.ofMul y) • (Z : Mat n))
      rw [map_smul, (mem_centreAlg.mp Z.2).2, ofMul_mul, map_add, add_smul]⟩
  map_add' Z Z' := Subtype.ext (funext fun x => smul_add _ _ _)
  map_smul' r Z := Subtype.ext (funext fun x => smul_comm _ _ _)

omit [NeZero g] in
theorem centreCocycle_apply (ρ : Rep g G) (θ : Additive (SurfaceGroup g) →+ ℝ) (Z : centreAlg G)
    (x : SurfaceGroup g) : (centreCocycle ρ θ Z).1 x = θ (Additive.ofMul x) • (Z : Mat n) := rfl

/-- The sum that computes `ω (u, θ ⊗ Z)` as `⟨·, Z⟩`. -/
def centreSum (θ : Additive (SurfaceGroup g) →+ ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : SurfaceGroup g → V) : V :=
  (∑ k : Fin (relatorLetters g).length, θ (Additive.ofMul ((relatorLetters g).get k)) •
      u ((relatorLetters g).take k).prod) -
    ∑ s : Gen g, θ (Additive.ofMul (PresentedGroup.of s)⁻¹) • u (PresentedGroup.of s)

omit [NeZero g] in
theorem omega_centreCocycle (ρ : Rep g G) (θ : Additive (SurfaceGroup g) →+ ℝ) (Z : centreAlg G)
    (u : SurfaceGroup g → Mat n) :
    omega ρ u (centreCocycle ρ θ Z).1 = ip (centreSum θ u) Z := by
  simp only [omega, centreSum, centreCocycle_apply, map_smul, (mem_centreAlg.mp Z.2).2, ip_sub_left,
    ip_sum_left, ip_smul_left, ip_smul_right]

/-- The central vector `Φ` with `ω (u, θ ⊗ Z) = ⟨Φ u, Z⟩`. -/
def centreVec (ρ : Rep g G) (θ : Additive (SurfaceGroup g) →+ ℝ) : Z1 ρ →ₗ[ℝ] centreAlg G where
  toFun u := ⟨orthProj (centreAlg G) (centreSum θ u.1), orthProj_mem _ _⟩
  map_add' u u' := by
    refine Subtype.ext ?_
    change orthProj (centreAlg G) (centreSum θ (u.1 + u'.1)) =
      orthProj (centreAlg G) (centreSum θ u.1) + orthProj (centreAlg G) (centreSum θ u'.1)
    rw [← map_add]
    congr 1
    simp only [centreSum, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    refine Subtype.ext ?_
    change orthProj (centreAlg G) (centreSum θ (r • u.1)) = r • orthProj (centreAlg G) (centreSum θ u.1)
    rw [← map_smul]
    congr 1
    simp only [centreSum, Pi.smul_apply, smul_sub, Finset.smul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [NeZero g] in
theorem ip_centreVec (ρ : Rep g G) (θ : Additive (SurfaceGroup g) →+ ℝ) (u : Z1 ρ) (Z : centreAlg G) :
    ip (centreVec ρ θ u : Mat n) (Z : Mat n) = omega ρ u.1 (centreCocycle ρ θ Z).1 := by
  rw [omega_centreCocycle]
  exact ip_orthProj _ Z.2

omit [NeZero g] in
theorem centreVec_eq {ρ : Rep g G} {θ : Additive (SurfaceGroup g) →+ ℝ} {u : Z1 ρ} {Y : centreAlg G}
    (h : ∀ Z : centreAlg G, omega ρ u.1 (centreCocycle ρ θ Z).1 = ip (Y : Mat n) (Z : Mat n)) :
    centreVec ρ θ u = Y := by
  refine Subtype.ext (sub_eq_zero.mp (ip_self_eq_zero.mp ?_))
  have h1 := h (centreVec ρ θ u - Y)
  rw [← ip_centreVec, Submodule.coe_sub] at h1
  rw [ip_sub_left, h1, sub_self]

/-- **The central block.** The operators `u ↦ θ ⊗ Φ u` preserve `S`. -/
theorem centre_transfer (hL : LieFacts G) (hO : OmegaFacts ρ) (halg : AlgebraTest ρ) (hB : B1 ρ ≤ S)
    (hS : TwistStable S) (θ θ' : Additive (SurfaceGroup g) →+ ℝ) {u : Z1 ρ} (hu : u ∈ S) :
    centreCocycle ρ θ (centreVec ρ θ' u) ∈ S := by
  have hvan : B1 ρ ≤ LinearMap.ker (centreVec ρ θ') := fun b hb => by
    rw [LinearMap.mem_ker]
    exact centreVec_eq fun Z => by rw [hO.left b hb]; simp
  let T : Module.End ℝ (H1 ρ) :=
    ((B1 ρ).mkQ ∘ₗ centreCocycle ρ θ) ∘ₗ (B1 ρ).liftQ (centreVec ρ θ') hvan
  have hT : ∀ v : Z1 ρ, T ((B1 ρ).mkQ v) = (B1 ρ).mkQ (centreCocycle ρ θ (centreVec ρ θ' v)) :=
    fun v => rfl
  let c : (Additive (SurfaceGroup g) →+ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun η => centreSum θ' fun x => η (Additive.ofMul x)
      map_add' := fun η η' => by
        simp only [centreSum, AddMonoidHom.add_apply, smul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r η => by
        simp only [centreSum, AddMonoidHom.smul_apply, RingHom.id_apply, smul_sub, Finset.smul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
  have hblock : IsBlockOperator ρ T := by
    refine ⟨fun W hW v hv => ⟨0, fun x => W.zero_mem, ?_⟩, c.smulRight θ, fun η X hX v v' hv hv' => ?_⟩
    · have h1 : centreVec ρ θ' v = 0 := centreVec_eq fun Z => by
        rw [omega_eq_zero ρ fun x y z => ?_]
        · simp
        · rw [centreCocycle_apply, map_smul, (mem_centreAlg.mp Z.2).2, ip_smul_right,
            hL.orth_centre W hW _ (hv x) _ Z.2, mul_zero]
      rw [hT, h1, map_zero]
    · have h1 : centreVec ρ θ' v = c η • ⟨X, hX⟩ := by
        refine Subtype.ext ?_
        have h2 : centreSum θ' v.1 = c η • X := by
          simp only [c, centreSum, LinearMap.coe_mk, AddHom.coe_mk, sub_smul, Finset.sum_smul, hv,
            smul_smul, smul_eq_mul]
        change orthProj _ _ = c η • X
        rw [h2]
        exact orthProj_of_mem (Submodule.smul_mem _ _ hX)
      rw [hT, h1]
      congr 1
      refine Subtype.ext (funext fun x => ?_)
      rw [centreCocycle_apply, hv']
      simp only [LinearMap.smulRight_apply, AddMonoidHom.smul_apply, Submodule.coe_smul, smul_eq_mul]
      rw [smul_smul, mul_comm]
  exact twistAlg_stable hB hS ((halg T).mpr hblock) hu (hT u).symm

/-- For every curve some homomorphism to `ℝ` takes the value `1` on it. -/
theorem exists_hom_curve (ψ : mcg g) :
    ∃ θ : Additive (SurfaceGroup g) →+ ℝ, θ (Additive.ofMul (curve ψ)) = 1 := by
  classical
  let f : FreeGroup (Gen g) →* Multiplicative ℝ :=
    FreeGroup.lift fun s => if s = (0, false) then Multiplicative.ofAdd 1 else 1
  let f' : FreeGroup (Gen g) →* Multiplicative ℝ :=
    f.comp ((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))).toMonoidHom
  have hf' : f' (relator g) = 1 := by
    rw [relator, map_list_prod, List.map_map]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    simp only [Function.comp, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hrel : ∀ r ∈ ({relator g} : Set (FreeGroup (Gen g))),
      FreeGroup.lift (fun s => f' (FreeGroup.of s)) r = 1 := by
    rintro r rfl
    have h1 : FreeGroup.lift (fun s => f' (FreeGroup.of s)) = f' := by ext s; simp
    rw [h1, hf']
  let F : SurfaceGroup g →* Multiplicative ℝ := PresentedGroup.toGroup hrel
  have hF : ∀ y, F (PresentedGroup.mk {relator g} y) = f' y := by
    intro y
    have h1 : F.comp (PresentedGroup.mk {relator g}) = f' := by
      ext s
      exact PresentedGroup.toGroup.of hrel
    exact DFunLike.congr_fun h1 y
  refine ⟨MonoidHom.toAdditiveLeft F, ?_⟩
  change Multiplicative.toAdd (F (curve ψ)) = 1
  have h2 : ((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) ((ψ : MulAut (FreeGroup (Gen g))) (genA 0)) =
      genA 0 := (ψ : MulAut (FreeGroup (Gen g))).symm_apply_apply _
  rw [curve, hF]
  change Multiplicative.toAdd (f (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
    ((ψ : MulAut (FreeGroup (Gen g))) (genA 0)))) = 1
  rw [h2]
  simp [f, genA]

end Stable

/-- **The end of the proof of Proposition 9.1.** -/
theorem stable_eq_top (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hL : LieFacts G) (hnd : NondegenerateFact g G) {ρ : Rep g G}
    (hO : OmegaFacts ρ) (hcent : CentralizerTest ρ) (hab : AbelianTest ρ) (halg : AlgebraTest ρ)
    (hmot : MotionTest ρ) {m : mcg g → ℕ} (hm : ∀ ψ, 0 < m ψ) {S : Submodule ℝ (Z1 ρ)}
    (hB : B1 ρ ≤ S) (hS : TwistStable S)
    (hS' : ∀ ψ, ∀ X ∈ Lz (ρ.ev (curve ψ) ^ m ψ), ∀ u : Z1 ρ,
      (∀ v ∈ Z1 ρ, omega ρ u.1 v = -ip X (v (curve ψ))) → u ∈ S) : S = ⊤ := by
  classical
  have htop := mem_top_of_centralizerTest hconn hL hcent
  -- the simple blocks
  have hsimple : ∀ W, IsSimpleIdeal G W → ∀ w : Z1 ρ, (∀ x, w.1 x ∈ W) → w ∈ S := by
    intro W hW w hw
    obtain ⟨ψ, hψ⟩ := hmot W hW
    obtain ⟨X, hX, w', hw'Z, hw', hne⟩ := exists_effective hG hL hO hnd htop hW hψ (hm ψ)
    obtain ⟨u, hu, -, huω, -⟩ := exists_twist_cocycle hL hO ψ (Lz_pow_le_fixAlg hX)
    have h1 : (⟨u, hu⟩ : Z1 ρ) ∈ S := hS' ψ X hX _ huω
    have h2 := simple_transfer hL hO halg hB hS hW (w := w) (w' := ⟨w', hw'Z⟩) hw hw' h1
    have h3 : omega ρ u w' ≠ 0 := by rw [huω w' hw'Z]; exact neg_ne_zero.mpr hne
    exact (S.smul_mem_iff h3).mp h2
  -- the central block
  let Z₀ : Submodule ℝ (Mat n) :=
    { carrier := {Z | ∃ hZ : Z ∈ centreAlg G, ∀ θ, centreCocycle ρ θ ⟨Z, hZ⟩ ∈ S}
      zero_mem' := ⟨Submodule.zero_mem _, fun θ => by
        have h1 := (centreCocycle ρ θ).map_zero
        change centreCocycle ρ θ 0 ∈ S
        rw [h1]; exact S.zero_mem⟩
      add_mem' := by
        rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
        refine ⟨Submodule.add_mem _ hA hB, fun θ => ?_⟩
        have h1 := (centreCocycle ρ θ).map_add ⟨A, hA⟩ ⟨B, hB⟩
        change centreCocycle ρ θ (⟨A, hA⟩ + ⟨B, hB⟩) ∈ S
        rw [h1]; exact S.add_mem (hA' θ) (hB' θ)
      smul_mem' := by
        rintro r A ⟨hA, hA'⟩
        refine ⟨Submodule.smul_mem _ r hA, fun θ => ?_⟩
        have h1 := (centreCocycle ρ θ).map_smul r ⟨A, hA⟩
        change centreCocycle ρ θ (r • ⟨A, hA⟩) ∈ S
        rw [h1]; exact S.smul_mem r (hA' θ) }
  have hZ₀ : ∀ ψ, ∀ X ∈ Lz (ρ.ev (curve ψ) ^ m ψ), orthProj (centreAlg G) X ∈ Z₀ := by
    intro ψ X hX
    refine ⟨orthProj_mem _ _, fun θ => ?_⟩
    obtain ⟨u, hu, -, huω, -⟩ := exists_twist_cocycle hL hO ψ (Lz_pow_le_fixAlg hX)
    have h1 : (⟨u, hu⟩ : Z1 ρ) ∈ S := hS' ψ X hX _ huω
    obtain ⟨θ', hθ'⟩ := exists_hom_curve ψ
    have h2 := centre_transfer hL hO halg hB hS θ θ' h1
    have h3 : centreVec ρ θ' ⟨u, hu⟩ = -⟨orthProj (centreAlg G) X, orthProj_mem _ _⟩ := by
      refine centreVec_eq fun Z => ?_
      rw [huω _ (centreCocycle ρ θ' Z).2, centreCocycle_apply, hθ', one_smul, Submodule.coe_neg,
        ip_neg_left, ip_orthProj X Z.2]
    rw [h3, map_neg] at h2
    exact S.neg_mem_iff.mp h2
  have hcentre : ∀ Z, ∀ hZ : Z ∈ centreAlg G, ∀ θ, centreCocycle ρ θ ⟨Z, hZ⟩ ∈ S := fun Z hZ θ =>
    (centre_le_of_dense hG hL hab hm (Z₀ := Z₀) (fun Z hZ => hZ.1) hZ₀ hZ).2 θ
  -- every cocycle is a sum of cocycles in the blocks
  refine Submodule.eq_top_iff'.mpr fun u => ?_
  let uc : Z1 ρ := ⟨_, proj_mem_Z1 centreAlg_stable u.2⟩
  let uW : Submodule ℝ (Mat n) → Z1 ρ := fun W =>
    if hW : IsAdStable G W then ⟨_, proj_mem_Z1 hW u.2⟩ else 0
  have huW : ∀ W, IsSimpleIdeal G W → ∀ x, (uW W).1 x = orthProj W (u.1 x) := by
    intro W hW x
    simp only [uW, dite_eq_left hW.1]
  have h1 : u = uc + ∑ W ∈ ideals hL, uW W := by
    refine Subtype.ext (funext fun x => ?_)
    have h2 := lie_decomp hL (z1_mem u.2 x)
    rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_sum, Finset.sum_apply]
    conv_lhs => rw [h2]
    congr 1
    exact Finset.sum_congr rfl fun W hW => (huW W (mem_ideals.mp hW) x).symm
  have h2 : uc ∈ S := by
    let b := Module.finBasis ℝ (centreAlg G)
    let ucx : SurfaceGroup g → centreAlg G := fun x => ⟨uc.1 x, orthProj_mem _ _⟩
    have hadd : ∀ x y, ucx (x * y) = ucx x + ucx y := fun x y => by
      refine Subtype.ext ?_
      change uc.1 (x * y) = uc.1 x + uc.1 y
      rw [z1_mul uc.2, (mem_centreAlg.mp (ucx y).2).2]
    let θ : Fin (Module.finrank ℝ (centreAlg G)) → Additive (SurfaceGroup g) →+ ℝ := fun k =>
      AddMonoidHom.mk' (fun x => b.repr (ucx x.toMul) k) fun x y => by
        rw [toMul_add, hadd, map_add]; rfl
    have h3 : uc = ∑ k, centreCocycle ρ (θ k) (b k) := by
      refine Subtype.ext (funext fun x => ?_)
      have h4 := congrArg (Subtype.val) (b.sum_repr (ucx x))
      rw [Submodule.coe_sum] at h4
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact h4.symm
    rw [h3]
    exact S.sum_mem fun k _ => hcentre _ (b k).2 _
  rw [h1]
  refine S.add_mem h2 (S.sum_mem fun W hW => ?_)
  have hW' := mem_ideals.mp hW
  exact hsimple W hW' _ fun x => by rw [huW W hW']; exact orthProj_mem _ _

end GoldmanDenseOrbits.Positive
