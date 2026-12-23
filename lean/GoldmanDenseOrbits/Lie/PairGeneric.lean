-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairFrame

/-!
# Generic elements

* The fixed algebra of a generic element is its own centralizer, and a unitary matrix diagonalizes it.
* The zero set of a polynomial on the connected group is everything or nowhere dense, so generic elements
  exist by Baire's theorem.
* The fixed algebras of two generic elements are conjugate: a maximum of `g ↦ ⟨Ad g y, x⟩` makes `Ad g y`
  commute with `x`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The closure of the powers of an element -/

/-- The elements fixing a vector. -/
def fixer (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (X : Mat n) : Subgroup G where
  carrier := {h | Ad h X = X}
  one_mem' := Ad_one X
  mul_mem' := fun {a b} ha hb => by
    change Ad (a * b) X = X
    rw [Ad_mul, show Ad b X = X from hb, show Ad a X = X from ha]
  inv_mem' := fun {a} ha => by
    change Ad a⁻¹ X = X
    conv_lhs => rw [← show Ad a X = X from ha, Ad_inv_Ad]

theorem mem_fixer {X : Mat n} {h : G} : h ∈ fixer G X ↔ Ad h X = X := Iff.rfl

theorem isClosed_fixer (X : Mat n) : IsClosed (fixer G X : Set G) :=
  isClosed_eq (continuous_Ad X) continuous_const

theorem closure_le {A : G} {S : Subgroup G} (hS : IsClosed (S : Set G)) (hA : A ∈ S) {k : G}
    (hk : k ∈ closure (Subgroup.zpowers A : Set G)) : k ∈ S :=
  closure_minimal (SetLike.coe_subset_coe.mpr (Subgroup.zpowers_le.mpr hA)) hS hk

theorem Ad_of_mem_closure {A k : G} (hk : k ∈ closure (Subgroup.zpowers A : Set G)) {X : Mat n}
    (hX : X ∈ fixAlg A) : Ad k X = X :=
  closure_le (isClosed_fixer X) (mem_fixAlg.mp hX).2 hk

theorem commute_of_mem_closure {A k : G} (hk : k ∈ closure (Subgroup.zpowers A : Set G)) : k * A = A * k := by
  have h1 : IsClosed {k : G | k * A = A * k} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine closure_minimal ?_ h1 hk
  rintro _ ⟨m, rfl⟩
  exact (Commute.zpow_left (Commute.refl A) m).eq

section Facts

variable (hL : LieFacts G)
include hL

theorem gexp_mem_closure {A : G} (hA : IsGenericElt A) {X : Mat n} (hX : X ∈ fixAlg A) :
    gexp G X ∈ closure (Subgroup.zpowers A : Set G) := by
  obtain ⟨k, hk, h1⟩ := hA.exp_mem X hX
  have h2 : gexp G X = k := toMat_injective (by rw [toMat_gexp hL (mem_fixAlg.mp hX).1, h1])
  rwa [h2]

theorem lie_fixAlg {A : G} (hA : IsGenericElt A) {X Y : Mat n} (hX : X ∈ fixAlg A) (hY : Y ∈ fixAlg A) :
    ⁅X, Y⁆ = 0 := by
  have h1 := tendsto_Ad_line hL (mem_fixAlg.mp hX).1 Y
  refine tendsto_nhds_unique h1 ((tendsto_const_nhds (x := (0 : Mat n))).congr fun s => ?_)
  rw [Ad_of_mem_closure (gexp_mem_closure hL hA (Submodule.smul_mem _ s hX)) hY, sub_self, smul_zero]

/-- The fixed algebra of a generic element is its own centralizer. -/
theorem mem_fixAlg_of_lie {A : G} (hA : IsGenericElt A) {V : Mat n} (hV : V ∈ lieAlg G)
    (h : ∀ x ∈ fixAlg A, ⁅x, V⁆ = 0) : V ∈ fixAlg A := by
  refine mem_fixAlg.mpr ⟨hV, ?_⟩
  set T : Subgroup G := (Subgroup.zpowers A).topologicalClosure with hT
  have hTc : (T : Set G) = closure (Subgroup.zpowers A : Set G) := Subgroup.topologicalClosure_coe
  have : PreconnectedSpace T := by
    apply Subtype.preconnectedSpace
    rw [hTc]
    exact hA.isConnected.isPreconnected
  obtain ⟨U₀, hU₀, hinj⟩ := exists_injOn_exp (n := n)
  have hU : U₀ ∩ (Ad A) ⁻¹' U₀ ∈ 𝓝 (0 : Mat n) := by
    refine inter_mem hU₀ ((continuous_op (Ad A)).continuousAt.preimage_mem_nhds ?_)
    rwa [map_zero]
  obtain ⟨N, hN, h1⟩ := hL.exp_nhds _ hU
  have h2 : ∀ k ∈ N, k ∈ T → Ad k V = V := by
    intro k hk hkT
    obtain ⟨X, hX, hXU, hkX⟩ := h1 k hk
    have h3 : k = gexp G X := toMat_injective (by rw [toMat_gexp hL hX, hkX])
    have hkc : k ∈ closure (Subgroup.zpowers A : Set G) := by rw [← hTc]; exact hkT
    have h4 : A * k * A⁻¹ = k := by
      rw [← commute_of_mem_closure hkc, mul_inv_cancel_right]
    have h5 : NormedSpace.exp (Ad A X) = NormedSpace.exp X := by
      rw [exp_Ad, ← hkX, ← toMat_inv, ← toMat_mul, ← toMat_mul, h4]
    have h6 : Ad A X = X := hinj hXU.2 hXU.1 h5
    rw [h3]
    exact Ad_gexp_of_lie hL hX (h X (mem_fixAlg.mpr ⟨hX, h6⟩))
  set S : Subgroup T := (fixer G V).subgroupOf T with hS
  have h3 : (S : Set T) ∈ 𝓝 (1 : T) := by
    have h4 : (Subtype.val : T → G) ⁻¹' N ∈ 𝓝 (1 : T) := continuous_subtype_val.continuousAt.preimage_mem_nhds hN
    exact mem_of_superset h4 fun k hk => Subgroup.mem_subgroupOf.mpr (h2 k.1 hk k.2)
  have h4 : IsOpen (S : Set T) := S.isOpen_of_mem_nhds h3
  have h5 : IsClopen (S : Set T) := ⟨S.isClosed_of_isOpen h4, h4⟩
  have h6 : (S : Set T) = univ := h5.eq_univ ⟨1, S.one_mem⟩
  have hAT : A ∈ T := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers A)
  have h7 : (⟨A, hAT⟩ : T) ∈ (S : Set T) := h6 ▸ mem_univ _
  exact Subgroup.mem_subgroupOf.mp h7

/-- A generic element gives a frame. -/
theorem exists_frame {A : G} (hA : IsGenericElt A) : ∃ U, Frame G (fixAlg A) U := by
  obtain ⟨U, hU, d, hd⟩ := diagonalize_unitary (A := toMat A) (A : Matrix.unitaryGroup (Fin n) ℂ).2
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hmul : ∀ X Y, ent U (X * Y) = ent U X * ent U Y := fun X Y => by
    calc star U * (X * Y) * U = star U * X * 1 * Y * U := by noncomm_ring
      _ = star U * X * (U * star U) * Y * U := by rw [hU2]
      _ = _ := by simp only [ent]; noncomm_ring
  let D : Submodule ℝ (Mat n) := ⨅ p : {p : Fin n × Fin n // p.1 ≠ p.2}, LinearMap.ker (entL U p.1.1 p.1.2)
  have hD : ∀ M, M ∈ D ↔ ∀ j k, j ≠ k → ent U M j k = 0 := fun M => by
    simp only [D, Submodule.mem_iInf, LinearMap.mem_ker]
    exact ⟨fun h j k hjk => h ⟨(j, k), hjk⟩, fun h p => h _ _ p.2⟩
  have hdiag : ∀ M ∈ D, ent U M = Matrix.diagonal fun i => ent U M i i := fun M hM => by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [(hD M).mp hM a b hab, Matrix.diagonal_apply_ne _ hab]
  let S : Subgroup G :=
    { carrier := {k | toMat k ∈ D}
      one_mem' := (hD _).mpr fun j k hjk => by
        rw [toMat_one, ent, mul_one, hU1, Matrix.one_apply_ne hjk]
      mul_mem' := fun {a b} ha hb => (hD _).mpr fun j k hjk => by
        rw [toMat_mul, hmul, hdiag _ ha, hdiag _ hb, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_ne _ hjk]
      inv_mem' := fun {a} ha => (hD _).mpr fun j k hjk => by
        rw [toMat_inv, star_ent, Matrix.star_apply, (hD _).mp ha k j (Ne.symm hjk), star_zero] }
  have hSc : IsClosed (S : Set G) :=
    (Submodule.closed_of_finiteDimensional D).preimage continuous_toMat
  have hAS : A ∈ S := (hD _).mpr fun j k hjk => by
    rw [ent, hd, Matrix.diagonal_apply_ne _ hjk]
  refine ⟨U, fun X hX => (mem_fixAlg.mp hX).1, hU1, hU2, fun x hx => (hD x).mp ?_, fun V hV h => ?_⟩
  · refine (Submodule.closed_of_finiteDimensional D).mem_of_tendsto (tendsto_exp_line x)
      (Eventually.of_forall fun s => D.smul_mem _ (D.sub_mem ?_ S.one_mem))
    have h1 := closure_le hSc hAS (gexp_mem_closure hL hA (Submodule.smul_mem _ s hx))
    have h2 : toMat (gexp G (s • x)) ∈ D := h1
    rwa [toMat_gexp hL (Submodule.smul_mem _ s (mem_fixAlg.mp hx).1)] at h2
  · exact mem_fixAlg_of_lie hL hA hV h

end Facts

/-! ### Compactness and polynomials on the group -/

theorem compactSpace_unitary : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := by
  have h1 : IsClosed ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) := by
    have h : ((Matrix.unitaryGroup (Fin n) ℂ : Submonoid (Mat n)) : Set (Mat n)) =
        {A : Mat n | A * star A = 1} := by
      ext A
      exact Matrix.mem_unitaryGroup_iff
    rw [h]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have h2 : IsCompact (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine isCompact_iff_compactSpace.mp (h2.of_isClosed_subset h1 fun A hA => ?_)
  refine mem_univ_pi.mpr fun i => mem_univ_pi.mpr fun j => ?_
  rw [mem_closedBall_zero_iff]
  exact entry_norm_bound_of_unitary hA i j

theorem compactSpace_of_isClosed (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    CompactSpace G := by
  have := compactSpace_unitary (n := n)
  exact isCompact_iff_compactSpace.mp hG.isCompact

open scoped Matrix.Norms.Operator in
theorem analytic_entry (A X : Mat n) (φ : Mat n →ₗ[ℝ] ℝ) :
    AnalyticOnNhd ℝ (fun s : ℝ => φ (A * NormedSpace.exp (s • X))) univ := by
  intro s _
  have h1 : AnalyticAt ℝ (NormedSpace.exp : Mat n → Mat n) (s • X) := NormedSpace.exp_analytic (𝕂 := ℝ) (s • X)
  have h2 : AnalyticAt ℝ (fun s : ℝ => s • X) s := (analyticAt_id).smul analyticAt_const
  have h3 : AnalyticAt ℝ (fun s : ℝ => A * NormedSpace.exp (s • X)) s :=
    analyticAt_const.mul (h1.comp_of_eq h2 rfl)
  let ψ : Mat n →L[ℝ] ℝ := ⟨φ, continuous_functional φ⟩
  exact (ψ.analyticAt _).comp h3

/-- A polynomial that vanishes near a point of an exponential line vanishes on the line. -/
theorem eval_line_eq_zero {p : MvPolynomial (Fin n × Fin n × Bool) ℝ} {A X : Mat n}
    (h : ∀ᶠ s : ℝ in 𝓝 0, MvPolynomial.eval (matCoords (A * NormedSpace.exp (s • X))) p = 0) (s : ℝ) :
    MvPolynomial.eval (matCoords (A * NormedSpace.exp (s • X))) p = 0 := by
  have h1 : ∀ v, AnalyticOnNhd ℝ (fun s : ℝ => matCoords (A * NormedSpace.exp (s • X)) v) univ := by
    rintro ⟨i, j, _ | _⟩
    · exact analytic_entry A X
        { toFun := fun M => (M i j).re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }
    · exact analytic_entry A X
        { toFun := fun M => (M i j).im, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => by simp }
  have h2 : AnalyticOnNhd ℝ
      (fun s : ℝ => MvPolynomial.eval (matCoords (A * NormedSpace.exp (s • X))) p) univ := by
    have h3 := AnalyticOnNhd.aeval_mvPolynomial h1 p
    exact h3
  have h3 := h2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const h
  exact congrFun h3 s

/-- The nonzero set of a polynomial on the connected group is dense or empty. -/
theorem dense_eval_ne_zero (hL : LieFacts G) [ConnectedSpace G] (p : MvPolynomial (Fin n × Fin n × Bool) ℝ)
    (hp : ∃ h : G, MvPolynomial.eval (matCoords (toMat h)) p ≠ 0) :
    Dense {h : G | MvPolynomial.eval (matCoords (toMat h)) p ≠ 0} := by
  set Z : Set G := {h : G | MvPolynomial.eval (matCoords (toMat h)) p = 0} with hZ
  have h1 : interior Z = ∅ := by
    obtain ⟨N, hN, h2⟩ := hL.exp_nhds univ univ_mem
    have h3 : IsClosed (interior Z) := by
      refine isClosed_of_closure_subset fun h hh => ?_
      have h4 : {k : G | k⁻¹ * h ∈ interior N} ∈ 𝓝 h := by
        refine (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds ?_
        change interior N ∈ 𝓝 (h⁻¹ * h)
        rw [inv_mul_cancel]
        exact interior_mem_nhds.mpr hN
      obtain ⟨k, hk1, hk2⟩ := mem_closure_iff_nhds.mp hh _ h4
      have h5 : {h' : G | k⁻¹ * h' ∈ interior N} ⊆ Z := by
        intro h' hh'
        obtain ⟨X, hX, -, h6⟩ := h2 _ (interior_subset hh')
        have h7 : toMat h' = toMat k * NormedSpace.exp ((1 : ℝ) • X) := by
          rw [one_smul, ← h6, ← toMat_mul, mul_inv_cancel_left]
        change MvPolynomial.eval (matCoords (toMat h')) p = 0
        rw [h7]
        refine eval_line_eq_zero ?_ 1
        have h8 : Tendsto (fun s : ℝ => k * gexp G (s • X)) (𝓝 0) (𝓝 k) := by
          have h9 : Continuous fun s : ℝ => k * gexp G (s • X) :=
            continuous_const.mul (continuous_gexp_line hL hX)
          have h10 := h9.tendsto 0
          rwa [zero_smul, gexp_zero hL, mul_one] at h10
        filter_upwards [h8 (mem_interior_iff_mem_nhds.mp hk2)] with s hs
        have h9 : MvPolynomial.eval (matCoords (toMat (k * gexp G (s • X)))) p = 0 := hs
        rwa [toMat_mul, toMat_gexp hL (Submodule.smul_mem _ s hX)] at h9
      refine mem_interior.mpr ⟨{h' : G | k⁻¹ * h' ∈ interior N}, h5, ?_, hk1⟩
      exact isOpen_interior.preimage (continuous_const.mul continuous_id)
    rcases isClopen_iff.mp ⟨h3, isOpen_interior⟩ with h4 | h4
    · exact h4
    · obtain ⟨h, hh⟩ := hp
      exact absurd (interior_subset (h4 ▸ mem_univ h : h ∈ interior Z)) hh
  exact interior_eq_empty_iff_dense_compl.mp h1

/-- Generic elements exist. -/
theorem exists_generic (hL : LieFacts G) [ConnectedSpace G] [CompactSpace G] (hgen : GenericStmt G) :
    ∃ A : G, IsGenericElt A := by
  obtain ⟨q, -, h1, h2⟩ := hgen
  have h3 : ∀ k, IsOpen {h : G | MvPolynomial.eval (matCoords (toMat h)) (q k) ≠ 0} := fun k => by
    refine isOpen_ne.preimage ((MvPolynomial.continuous_eval (q k)).comp (continuous_pi ?_))
    rintro ⟨i, j, _ | _⟩
    · exact Complex.continuous_re.comp ((continuous_apply_apply i j).comp continuous_toMat)
    · exact Complex.continuous_im.comp ((continuous_apply_apply i j).comp continuous_toMat)
  obtain ⟨A, hA⟩ := (dense_iInter_of_isOpen_nat h3 fun k => dense_eval_ne_zero hL (q k) (h1 k)).nonempty
  exact ⟨A, h2 A fun k => mem_iInter.mp hA k⟩

/-! ### Conjugacy of the fixed algebras -/

theorem Ad_lie (h : G) (X Y : Mat n) : Ad h ⁅X, Y⁆ = ⁅Ad h X, Ad h Y⁆ := by
  have h1 : ∀ X Y : Mat n, Ad h (X * Y) = Ad h X * Ad h Y := fun X Y => by
    simp only [Ad_apply]
    calc _ = toMat h * X * 1 * Y * star (toMat h) := by noncomm_ring
      _ = toMat h * X * (star (toMat h) * toMat h) * Y * star (toMat h) := by rw [star_mul_toMat]
      _ = _ := by noncomm_ring
  rw [Ring.lie_def, Ring.lie_def, map_sub, h1, h1]

/-- A frame contains a vector whose centralizer in the Lie algebra is `𝔱`. -/
theorem Frame.exists_regular {T : Submodule ℝ (Mat n)} {U : Mat n} (hF : Frame G T U) (hL : LieFacts G) :
    ∃ y ∈ T, ∀ V ∈ lieAlg G, ⁅y, V⁆ = 0 → V ∈ T := by
  obtain ⟨y, hy, h1⟩ := Frame.exists_sep (T := T)
    (fun p : {p : Fin n × Fin n // wt T U p.1 p.2 ≠ 0} => wt T U p.1.1 p.1.2) (fun p => wt_mem _ _ _ _)
    (fun p => p.2)
  refine ⟨y, hy, fun V hV h2 => hF.mem_of_wt hL hV fun j k h3 => ?_⟩
  by_contra h4
  have h5 := hF.ent_lie hL hy V j k
  rw [h2, ent_zero] at h5
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (h1 ⟨(j, k), h4⟩))) h3 h5.symm

/-- The fixed algebra of a generic element can be conjugated into any other one. -/
theorem exists_conj (hL : LieFacts G) [CompactSpace G] {A A' : G} (hA : IsGenericElt A)
    (hA' : IsGenericElt A') : ∃ g : G, ∀ X ∈ fixAlg A, Ad g X ∈ fixAlg A' := by
  obtain ⟨U, hU⟩ := exists_frame hL hA
  obtain ⟨U', hU'⟩ := exists_frame hL hA'
  obtain ⟨x, hx, hx1⟩ := hU.exists_regular hL
  obtain ⟨y, hy, hy1⟩ := hU'.exists_regular hL
  have hyG := hU'.le hy
  have hf : Continuous fun g : G => ip (Ad g y) x :=
    (continuous_functional ((ipForm n).flip x)).comp (continuous_Ad y)
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  set v := Ad g y with hv
  have hvG : v ∈ lieAlg G := hL.ad_mem g y hyG
  have h1 : ∀ Y ∈ lieAlg G, ip ⁅Y, v⁆ x = 0 := by
    intro Y hY
    have h2 : HasDerivAt (fun s : ℝ => ip (Ad (gexp G (s • Y)) v) x) (ip ⁅Y, v⁆ x) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h3 := ((continuous_functional ((ipForm n).flip x)).tendsto _).comp (tendsto_Ad_line hL hY v)
      refine h3.congr fun s => ?_
      simp only [Function.comp_apply, map_smul, map_sub, zero_add, zero_smul, gexp_zero hL, Ad_one]
      rfl
    refine IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun s => ?_) h2
    simp only [zero_smul, gexp_zero hL, Ad_one]
    rw [hv, ← Ad_mul]
    exact hg (mem_univ _)
  have h2 : ⁅v, x⁆ = 0 := by
    have h3 := h1 _ (lie_mem_lieAlg hL hvG (hU.le hx))
    rwa [lie_mid hL hvG, ip_self_eq_zero] at h3
  have h3 : v ∈ fixAlg A := hx1 v hvG (by rw [← lie_skew, h2, neg_zero])
  refine ⟨g⁻¹, fun X hX => hy1 _ (hL.ad_mem _ _ (hU.le hX)) ?_⟩
  have h4 : y = Ad g⁻¹ v := by rw [hv, Ad_inv_Ad]
  rw [h4, ← Ad_lie, lie_fixAlg hL hA h3 hX, map_zero]

end GoldmanDenseOrbits.PairPos
