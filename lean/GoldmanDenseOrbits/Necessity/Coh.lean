-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Fox
public import GoldmanDenseOrbits.Necessity.Tests

/-!
# Cohomology with values in a simple ideal

* The form `ω` is bilinear, and blocks with values in orthogonal subspaces are orthogonal.
* Projections commuting with the adjoint action act on cocycles.
* `finrank_VW_le`: along a real Zariski dense orbit of a representation passing the centralizer test, the
  dimension of the block `V_W` is at most its dimension at any other point of the component.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The form `ω` -/

section Omega

variable (τ : Rep g G)

theorem omega_add_left (u u' v : SurfaceGroup g → Mat n) :
    omega τ (u + u') v = omega τ u v + omega τ u' v := by
  simp only [omega, Pi.add_apply, ip_add_left, Finset.sum_add_distrib]
  ring

theorem omega_smul_left (r : ℝ) (u v : SurfaceGroup g → Mat n) : omega τ (r • u) v = r * omega τ u v := by
  simp only [omega, Pi.smul_apply, ip_smul_left, mul_sub, Finset.mul_sum]

theorem omega_add_right (u v v' : SurfaceGroup g → Mat n) :
    omega τ u (v + v') = omega τ u v + omega τ u v' := by
  simp only [omega, Pi.add_apply, map_add, ip_add_right, Finset.sum_add_distrib]
  ring

theorem omega_smul_right (r : ℝ) (u v : SurfaceGroup g → Mat n) : omega τ u (r • v) = r * omega τ u v := by
  simp only [omega, Pi.smul_apply, map_smul, ip_smul_right, mul_sub, Finset.mul_sum]

/-- The form `ω` on cocycles. -/
def omegaForm : Z1 τ →ₗ[ℝ] Z1 τ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => omega τ u.1 v.1) (fun _ _ _ => omega_add_left τ _ _ _)
    (fun _ _ _ => omega_smul_left τ _ _ _) (fun _ _ _ => omega_add_right τ _ _ _)
    (fun _ _ _ => omega_smul_right τ _ _ _)

theorem omegaForm_apply (u v : Z1 τ) : omegaForm τ u v = omega τ u.1 v.1 := rfl

variable {τ}

/-- Functions with values in orthogonal subspaces pair to zero. -/
theorem omega_eq_zero_of_perp {u v : SurfaceGroup g → Mat n} (h : ∀ x y, ∀ k : G, ip (u x) (Ad k (v y)) = 0) :
    omega τ u v = 0 := by
  simp only [omega, h, Finset.sum_const_zero, sub_zero]

variable [NeZero g] (hO : OmegaFacts τ)
include hO

theorem omega_self (u : Z1 τ) : omega τ u.1 u.1 = 0 := by
  have := hO.antisymm u u
  linarith

theorem omega_right_eq_zero {u v : Z1 τ} (hv : v ∈ B1 τ) : omega τ u.1 v.1 = 0 := by
  rw [hO.antisymm, hO.left v hv, neg_zero]

/-- The functional `ω(u, ·)` on cohomology. -/
def omegaR (u : Z1 τ) : H1 τ →ₗ[ℝ] ℝ :=
  (B1 τ).liftQ (omegaForm τ u) fun _ hv => omega_right_eq_zero hO hv

omit hO in
theorem omegaR_mk (hO : OmegaFacts τ) (u v : Z1 τ) : omegaR hO u ((B1 τ).mkQ v) = omega τ u.1 v.1 := rfl

end Omega

/-- `ω` is nondegenerate at `τ`. -/
def Nondeg (τ : Rep g G) : Prop := ∀ u : Z1 τ, (∀ v : Z1 τ, omega τ u.1 v.1 = 0) → u ∈ B1 τ

/-! ### Projections of cocycles -/

/-- Transport of cocycles by an operator that commutes with the values. -/
def pushZ (τ σ : Rep g G) (P : Mat n →ₗ[ℝ] Mat n) (hP : ∀ X, P X ∈ lieAlg G)
    (hc : ∀ x X, P (Ad (τ.ev x) X) = Ad (σ.ev x) (P X)) : Z1 τ →ₗ[ℝ] Z1 σ where
  toFun u := ⟨fun x => P (u.1 x), fun x => hP _, fun x y => by
    change P (u.1 (x * y)) = P (u.1 x) + Ad (σ.ev x) (P (u.1 y))
    rw [Z1.mul, map_add, hc]⟩
  map_add' u v := Subtype.ext (funext fun x => map_add P _ _)
  map_smul' r u := Subtype.ext (funext fun x => map_smul P r _)

theorem pushZ_apply {τ σ : Rep g G} {P : Mat n →ₗ[ℝ] Mat n} (hP hc) (u : Z1 τ) (x : SurfaceGroup g) :
    (pushZ τ σ P hP hc u).1 x = P (u.1 x) := rfl

/-- The projection of a cocycle to a stable subspace. -/
def projZ (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) : Z1 τ →ₗ[ℝ] Z1 τ :=
  pushZ τ τ (orthProj W) (fun X => hW.1 (orthProj_mem W X)) fun _ _ => orthProj_Ad hW.2 _ _

theorem projZ_apply (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (u : Z1 τ)
    (x : SurfaceGroup g) : (projZ τ hW u).1 x = orthProj W (u.1 x) := rfl

theorem isAdStable_centre : IsAdStable G (centreAlg G) := ⟨centreAlg_le, centreAlg_stable⟩

theorem orthProj_centre_Ad (h : G) (X : Mat n) :
    orthProj (centreAlg G) (Ad h X) = orthProj (centreAlg G) X := by
  rw [orthProj_Ad centreAlg_stable, (mem_centreAlg.mp (orthProj_mem _ X)).2]

/-- The central part of a cocycle, as a cocycle for another representation. -/
def cenZ (τ σ : Rep g G) : Z1 τ →ₗ[ℝ] Z1 σ :=
  pushZ τ σ (orthProj (centreAlg G)) (fun X => centreAlg_le (orthProj_mem _ X)) fun x X => by
    rw [orthProj_centre_Ad, (mem_centreAlg.mp (orthProj_mem _ X)).2]

theorem cenZ_apply (τ σ : Rep g G) (u : Z1 τ) (x : SurfaceGroup g) :
    (cenZ τ σ u).1 x = orthProj (centreAlg G) (u.1 x) := rfl

/-- A cocycle is the sum of its central part and its parts in the simple ideals. -/
theorem cocycle_decomposition (hL : LieFacts G) (τ : Rep g G) (u : Z1 τ) :
    u = cenZ τ τ u + ∑ W : ideals hL, projZ τ (mem_ideals.mp W.2).1 u := by
  refine Subtype.ext (funext fun x => ?_)
  conv_lhs => rw [← decomposition hL (Z1.mem u x)]
  have h1 : ∀ s : Finset (ideals hL), (∑ W ∈ s, projZ τ (mem_ideals.mp W.2).1 u : Z1 τ).1 x =
      ∑ W ∈ s, orthProj (W : Submodule ℝ (Mat n)) (u.1 x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, Pi.add_apply, ih]; rfl
  rw [Submodule.coe_add, Pi.add_apply, h1, cenZ_apply, Finset.sum_coe_sort (ideals hL)
    (fun W => orthProj W (u.1 x))]

/-- The cocycles with values in `W`. -/
def Z1W (τ : Rep g G) (W : Submodule ℝ (Mat n)) : Submodule ℝ (Z1 τ) where
  carrier := {u | ∀ x, u.1 x ∈ W}
  zero_mem' _ := W.zero_mem
  add_mem' h h' x := W.add_mem (h x) (h' x)
  smul_mem' r _ h x := W.smul_mem r (h x)

theorem mem_Z1W {τ : Rep g G} {W : Submodule ℝ (Mat n)} {u : Z1 τ} : u ∈ Z1W τ W ↔ ∀ x, u.1 x ∈ W := Iff.rfl

/-- The block `V_W` of the cohomology. -/
def VW (τ : Rep g G) (W : Submodule ℝ (Mat n)) : Submodule ℝ (H1 τ) := (Z1W τ W).map (B1 τ).mkQ

theorem projZ_mem (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (u : Z1 τ) :
    projZ τ hW u ∈ Z1W τ W := fun _ => orthProj_mem _ _

theorem projZ_of_mem {τ : Rep g G} {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {u : Z1 τ}
    (hu : u ∈ Z1W τ W) : projZ τ hW u = u :=
  Subtype.ext (funext fun x => orthProj_of_mem (hu x))

theorem projZ_B1 {τ : Rep g G} {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {u : Z1 τ}
    (hu : u ∈ B1 τ) : projZ τ hW u ∈ B1 τ := by
  obtain ⟨X, -, h⟩ := hu
  exact ⟨orthProj W X, hW.1 (orthProj_mem _ _), fun x => by
    rw [projZ_apply, h, map_sub, orthProj_Ad hW.2]⟩

theorem cenZ_B1 {τ : Rep g G} (σ : Rep g G) {u : Z1 τ} (hu : u ∈ B1 τ) : cenZ τ σ u = 0 := by
  obtain ⟨X, -, h⟩ := hu
  refine Subtype.ext (funext fun x => ?_)
  rw [cenZ_apply, h, map_sub, orthProj_centre_Ad, sub_self]; rfl

theorem projZ_eq_zero (hL : LieFacts G) {τ : Rep g G} {W W' : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (hW' : IsSimpleIdeal G W') (hne : W ≠ W') {u : Z1 τ} (hu : u ∈ Z1W τ W) :
    projZ τ hW'.1 u = 0 :=
  Subtype.ext (funext fun x => orthProj_ideal_ideal hL hW hW' hne (hu x))

theorem cenZ_eq_zero (hL : LieFacts G) {τ : Rep g G} (σ : Rep g G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) {u : Z1 τ} (hu : u ∈ Z1W τ W) : cenZ τ σ u = 0 :=
  Subtype.ext (funext fun x => orthProj_centre_ideal hL hW (hu x))

theorem projZ_centre_eq_zero (hL : LieFacts G) {τ : Rep g G} {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) {u : Z1 τ} (hu : ∀ x, u.1 x ∈ centreAlg G) : projZ τ hW.1 u = 0 :=
  Subtype.ext (funext fun x => orthProj_ideal_centre hL hW (hu x))

/-! ### Dimensions -/

/-- The equations for a cocycle with values in `W`, in terms of its values on the generators. -/
def relMap (W : Submodule ℝ (Mat n)) (τ : Rep g G) : (Gen g → W) →ₗ[ℝ] Mat n :=
  fox τ (relator g) ∘ₗ LinearMap.pi fun s => W.subtype ∘ₗ LinearMap.proj s

theorem relMap_apply (W : Submodule ℝ (Mat n)) (τ : Rep g G) (ξ : Gen g → W) :
    relMap W τ ξ = fox τ (relator g) fun s => (ξ s : Mat n) := rfl

theorem vf_relMap (W : Submodule ℝ (Mat n)) :
    (relMap W : Rep g G → _) ∈ vf (reg g G) ((Gen g → W) →ₗ[ℝ] Mat n) :=
  vf_bilin (compBilin (Gen g → W) (Gen g → Mat n) (Mat n)) (vf_fox (relator g)) (vf_const _)

theorem finrank_ker_relMap_le [NeZero g] {σ : Rep g G} (hO : OmegaFacts σ) {W : Submodule ℝ (Mat n)}
    (hW : IsAdStable G W) : finrank ℝ (LinearMap.ker (relMap W σ)) ≤ finrank ℝ (Z1W σ W) := by
  have := hO.finiteDimensional
  let R : Z1W σ W →ₗ[ℝ] (Gen g → W) := LinearMap.pi fun s =>
    { toFun := fun u => ⟨u.1.1 (word (FreeGroup.of s)), u.2 _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : LinearMap.ker (relMap W σ) ≤ LinearMap.range R := by
    intro ξ hξ
    obtain ⟨u, hu, h2⟩ := exists_cocycle σ hW.1 hW.2 (ξ := fun s => (ξ s : Mat n)) (fun s => (ξ s).2)
      (LinearMap.mem_ker.mp hξ)
    refine ⟨⟨u, hu⟩, funext fun s => Subtype.ext ?_⟩
    change u.1 (word (FreeGroup.of s)) = ξ s
    rw [h2, fox_of]; rfl
  exact (Submodule.finrank_mono h1).trans (LinearMap.finrank_range_le R)

theorem finrank_Z1W_le_ker {ρ : Rep g G} {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (h : G)
    (φ : mcg g) : finrank ℝ (Z1W ρ W) ≤ finrank ℝ (LinearMap.ker (relMap W (h • φ • ρ))) := by
  let φ' : MulAut (FreeGroup (Gen g)) := ((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
  let R : Z1W ρ W →ₗ[ℝ] (Gen g → W) := LinearMap.pi fun s =>
    { toFun := fun u => ⟨Ad h (u.1.1 (word (φ' (FreeGroup.of s)))), hW.2 _ _ (u.2 _)⟩
      map_add' := fun u v => Subtype.ext (map_add (Ad h) _ _)
      map_smul' := fun r u => Subtype.ext (map_smul (Ad h) r _) }
  have hfox : ∀ (u : Z1W ρ W) (w : FreeGroup (Gen g)),
      fox (h • φ • ρ) w (fun s => (R u s : Mat n)) = Ad h (u.1.1 (word (φ' w))) := by
    intro u w
    refine (fox_unique (h • φ • ρ) (U := fun w => Ad h (u.1.1 (word (φ' w)))) (fun x y => ?_) w).symm
    rw [Rep.hom_conj, Rep.hom_mcg, map_mul, word, map_mul, Z1.mul, map_add, Rep.ev_mk, Ad_mul, Ad_mul,
      Ad_inv_Ad]
  have hker : ∀ u, R u ∈ LinearMap.ker (relMap W (h • φ • ρ)) := by
    intro u
    rw [LinearMap.mem_ker, relMap_apply, hfox]
    have h1 : word (φ' (relator g)) = (1 : SurfaceGroup g) := by
      have h2 := (PresentedGroup.mk {relator g}).map_isConj (φ⁻¹ : mcg g).2
      have h3 : PresentedGroup.mk {relator g} (relator g) = 1 :=
        PresentedGroup.one_of_mem (mem_singleton _)
      rw [h3] at h2
      exact isConj_one_right.mp h2
    rw [h1, Z1.one, map_zero]
  refine LinearMap.finrank_le_finrank_of_injective (f := R.codRestrict _ hker) ?_
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : R u = 0 := congrArg Subtype.val hu
  refine Subtype.ext (Subtype.ext (funext fun x => ?_))
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  obtain ⟨w', rfl⟩ := φ'.surjective w
  have h2 := hfox u w'
  rw [h1] at h2
  have h3 : fox (h • φ • ρ) w' (fun s => ((0 : Gen g → W) s : Mat n)) = 0 := map_zero _
  rw [h3] at h2
  have h4 := congrArg (Ad h⁻¹) h2
  rw [map_zero, Ad_inv_Ad] at h4
  exact h4.symm

/-- The coboundary map on `W`. -/
def dMap (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) : W →ₗ[ℝ] Z1W τ W where
  toFun X := ⟨⟨fun x => Ad (τ.ev x) X - X, fun x => hW.1 (W.sub_mem (hW.2 _ _ X.2) X.2), fun x y => by
    simp only [Rep.ev, map_mul, Ad_mul, map_sub]; abel⟩, fun x => W.sub_mem (hW.2 _ _ X.2) X.2⟩
  map_add' X Y := Subtype.ext (Subtype.ext (funext fun x => by
    change Ad (τ.ev x) (X + Y : Mat n) - (X + Y) = (Ad (τ.ev x) X - X) + (Ad (τ.ev x) Y - Y)
    rw [map_add]; abel))
  map_smul' r X := Subtype.ext (Subtype.ext (funext fun x => by
    change Ad (τ.ev x) (r • X : Mat n) - r • (X : Mat n) = r • (Ad (τ.ev x) X - X)
    rw [map_smul, smul_sub]))

theorem dMap_apply (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (X : W)
    (x : SurfaceGroup g) : (dMap τ hW X).1.1 x = Ad (τ.ev x) X - X := rfl

/-- The class map on the cocycles with values in `W`. -/
def clW (τ : Rep g G) (W : Submodule ℝ (Mat n)) : Z1W τ W →ₗ[ℝ] H1 τ := (B1 τ).mkQ ∘ₗ (Z1W τ W).subtype

theorem range_clW (τ : Rep g G) (W : Submodule ℝ (Mat n)) : LinearMap.range (clW τ W) = VW τ W := by
  rw [clW, LinearMap.range_comp, Submodule.range_subtype]; rfl

theorem dMap_mem_ker (τ : Rep g G) {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (X : W) :
    dMap τ hW X ∈ LinearMap.ker (clW τ W) := by
  rw [LinearMap.mem_ker]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨X, hW.1 X.2, fun x => rfl⟩

theorem rank_nullity {V V' : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup V'] [Module ℝ V'] (f : V →ₗ[ℝ] V') :
    finrank ℝ (LinearMap.range f) + finrank ℝ (LinearMap.ker f) = finrank ℝ V :=
  LinearMap.finrank_range_add_finrank_ker f

/-- **Dimensions of the blocks.** -/
theorem finrank_VW_le [NeZero g] (hL : LieFacts G) [ConnectedSpace G] [CompactSpace G]
    (hO : ∀ τ : Rep g G, OmegaFacts τ) {Λ : Subgroup (mcg g)} {ρ σ : Rep g G} (hρ : CentralizerTest ρ)
    (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ)))
    {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) :
    finrank ℝ (VW ρ W) ≤ finrank ℝ (VW σ W) := by
  have hfρ := (hO ρ).finiteDimensional
  have hfσ := (hO σ).finiteDimensional
  have h1 : finrank ℝ (Z1W ρ W) ≤ finrank ℝ (Z1W σ W) := by
    obtain ⟨f, hf, h0, h1⟩ := exists_finrank_ker_le (E := Gen g → W) (F := Mat n) (vf_relMap W) σ
    obtain ⟨h, φ, -, h2⟩ := transfer hσ hZ hf h0
    exact ((finrank_Z1W_le_ker hW.1 h φ).trans (h1 _ h2)).trans (finrank_ker_relMap_le (hO σ) hW.1)
  have h2 : finrank ℝ W ≤ finrank ℝ (LinearMap.ker (clW ρ W)) := by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (dMap ρ hW.1).codRestrict _ (dMap_mem_ker ρ hW.1)) ?_
    rw [injective_iff_map_eq_zero]
    intro X hX
    have h3 : dMap ρ hW.1 X = 0 := congrArg Subtype.val hX
    refine Subtype.ext (eq_zero_of_invariant hL hρ hW X.2 fun x => ?_)
    have h4 := congrArg (fun u : Z1W ρ W => u.1.1 x) h3
    exact sub_eq_zero.mp h4
  have h3 : finrank ℝ (LinearMap.ker (clW σ W)) ≤ finrank ℝ W := by
    have h4 : LinearMap.ker (clW σ W) ≤ LinearMap.range (dMap σ hW.1) := by
      intro u hu
      obtain ⟨X, -, hX⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hu)
      refine ⟨⟨orthProj W X, orthProj_mem _ _⟩, Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
      rw [dMap_apply, ← orthProj_Ad hW.1.2, ← map_sub, ← hX x]
      exact orthProj_of_mem (u.2 x)
    exact (Submodule.finrank_mono h4).trans (LinearMap.finrank_range_le _)
  have h4 := rank_nullity (V := Z1W ρ W) (V' := H1 ρ) (clW ρ W)
  have h5 := rank_nullity (V := Z1W σ W) (V' := H1 σ) (clW σ W)
  rw [range_clW] at h4 h5
  omega

end GoldmanDenseOrbits.Necessity
