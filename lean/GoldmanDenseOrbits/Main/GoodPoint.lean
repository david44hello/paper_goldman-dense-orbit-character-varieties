-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.Basic
public import GoldmanDenseOrbits.Main.Volume
public import GoldmanDenseOrbits.Proofs.Measure

/-!
# Almost every character passes the tests

For almost every character all pairs of curves meeting once are in general position. Such a
representation passes the centralizer test, the abelian test and the motion test. As the orbit under the
full mapping class group is dense for almost every character, the algebra test holds as well.
-/

@[expose] public noncomputable section

open scoped commutatorElement Topology
open MeasureTheory Set Filter

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Words are polynomials in the coordinates -/

/-- The matrix coordinates of the value of a word are polynomials in the coordinates of the
representation. -/
theorem exists_word_poly (w : FreeGroup (Gen g)) (i j : Fin n) :
    ∃ P Q : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ, ∀ ρ : Rep g G,
      (toMat (ρ.hom w) i j).re = MvPolynomial.eval (coords ρ) P ∧
      (toMat (ρ.hom w) i j).im = MvPolynomial.eval (coords ρ) Q := by
  induction w using FreeGroup.induction_on generalizing i j with
  | one =>
    refine ⟨MvPolynomial.C ((1 : Mat n) i j).re, MvPolynomial.C ((1 : Mat n) i j).im, fun ρ => ?_⟩
    simp
  | of s =>
    exact ⟨MvPolynomial.X (s, i, j, false), MvPolynomial.X (s, i, j, true), fun ρ => by simp [coords]⟩
  | inv_of s ih =>
    obtain ⟨P, Q, h⟩ := ih j i
    refine ⟨P, -Q, fun ρ => ?_⟩
    rw [map_inv, toMat_inv, Matrix.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im,
      (h ρ).1, (h ρ).2, map_neg]
    exact ⟨rfl, rfl⟩
  | mul u v hu hv =>
    choose P Q h using hu
    choose P' Q' h' using hv
    refine ⟨∑ k, (P i k * P' k j - Q i k * Q' k j), ∑ k, (P i k * Q' k j + Q i k * P' k j), fun ρ => ?_⟩
    simp only [map_mul, toMat_mul, Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, map_sum, map_sub, map_add, (h _ _ ρ).1, (h _ _ ρ).2, (h' _ _ ρ).1, (h' _ _ ρ).2,
      and_self]

/-- A polynomial in the coordinates of two words is a polynomial in the coordinates of the
representation. -/
theorem exists_pair_poly (u v : FreeGroup (Gen g)) (q : MvPolynomial (Bool × Fin n × Fin n × Bool) ℝ) :
    ∃ p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ, ∀ ρ : Rep g G,
      MvPolynomial.eval (coords ρ) p =
        MvPolynomial.eval (pairCoords (toMat (ρ.hom u)) (toMat (ρ.hom v))) q := by
  choose P Q h using fun i j => exists_word_poly (G := G) u i j
  choose P' Q' h' using fun i j => exists_word_poly (G := G) v i j
  let f : Bool × Fin n × Fin n × Bool → MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ
    | (false, i, j, false) => P i j
    | (false, i, j, true) => Q i j
    | (true, i, j, false) => P' i j
    | (true, i, j, true) => Q' i j
  refine ⟨MvPolynomial.bind₁ f q, fun ρ => ?_⟩
  have h1 : (fun s => MvPolynomial.eval (coords ρ) (f s)) =
      pairCoords (toMat (ρ.hom u)) (toMat (ρ.hom v)) := by
    funext ⟨b, i, j, c⟩
    cases b <;> cases c <;>
      simp [f, pairCoords, matCoords, (h i j ρ).1, (h i j ρ).2, (h' i j ρ).1, (h' i j ρ).2]
  rw [← h1]
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

/-! ### Almost every representation is in general position -/

theorem ev_curve [NeZero g] (ψ : mcg g) (ρ : Rep g G) :
    (ψ • ρ).ev (curve ψ) = ρ.val (0, false) ∧ (ψ • ρ).ev (curveB ψ) = ρ.val (0, true) := by
  constructor
  · have h := (ψ • ρ).toSurfaceGroupHom_mk ((ψ : MulAut (FreeGroup (Gen g))) (genA 0))
    refine h.trans ?_
    rw [Rep.hom_mcg]
    change ρ.hom ((ψ : MulAut (FreeGroup (Gen g))).symm _) = _
    rw [MulEquiv.symm_apply_apply]
    exact Rep.hom_of _ _
  · have h := (ψ • ρ).toSurfaceGroupHom_mk ((ψ : MulAut (FreeGroup (Gen g))) (genB 0))
    refine h.trans ?_
    rw [Rep.hom_mcg]
    change ρ.hom ((ψ : MulAut (FreeGroup (Gen g))).symm _) = _
    rw [MulEquiv.symm_apply_apply]
    exact Rep.hom_of _ _

/-- Almost every character of a component is represented by representations in general position only. -/
theorem ae_isGoodRep [NeZero g] [Countable (mcg g)] (hgp : GoodPairStmt G) (hC : ComponentFacts g G)
    {ν : Measure (CharSpace g G)} (hV : VolumeFacts g G ν) (x : CharSpace g G) :
    ∀ᵐ y ∂ν.restrict (connectedComponent x), ∀ ρ : Rep g G, CharSpace.mk ρ = y → IsGoodRep ρ := by
  obtain ⟨q, hinv, hne, hgood⟩ := hgp
  choose p hp using fun (ψ : mcg g) (k : ℕ) => exists_pair_poly (G := G)
    ((ψ : MulAut (FreeGroup (Gen g))) (genA 0)) ((ψ : MulAut (FreeGroup (Gen g))) (genB 0)) (q k)
  have hpinv : ∀ ψ k, IsInvariantPoly (g := g) G (p ψ k) := fun ψ k h ρ => by
    rw [hp, hp, Rep.hom_conj, Rep.hom_conj, hinv]
  have hall : ∀ᵐ y ∂ν.restrict (connectedComponent x), ∀ ψ k, y ∉ zeroSet (G := G) (p ψ k) := by
    refine ae_all_iff.mpr fun ψ => ae_all_iff.mpr fun k => ?_
    rw [ae_iff]
    simp only [not_not]
    have hm : MeasurableSet (zeroSet (G := G) (p ψ k)) := (isClosed_zeroSet (hpinv ψ k)).measurableSet
    change ν.restrict (connectedComponent x) (zeroSet (G := G) (p ψ k)) = 0
    rw [Measure.restrict_apply hm, inter_comm]
    refine hV.null_zeroSet x _ (hpinv ψ k) fun hcon => ?_
    obtain ⟨A, B, hAB⟩ := hne k
    obtain ⟨ρ₀, rfl⟩ := CharSpace.mk_surjective x
    obtain ⟨σ, hσX, hσA, hσB⟩ := hC.free_pair ρ₀ 0 A B
    have h1 : CharSpace.mk (ψ • σ) ∈ connectedComponent (CharSpace.mk ρ₀) := by
      rw [← CharSpace.smul_mk, connectedComponent_eq hσX]
      exact hC.mcg_mem ψ _
    have h2 := (mk_mem_zeroSet (hpinv ψ k) _).mp (hcon h1)
    rw [hp] at h2
    have h3 := ev_curve ψ σ
    have h4 : (ψ • σ).hom ((ψ : MulAut (FreeGroup (Gen g))) (genA 0)) = A := by
      rw [← hσA, ← h3.1]; exact ((ψ • σ).toSurfaceGroupHom_mk _).symm
    have h5 : (ψ • σ).hom ((ψ : MulAut (FreeGroup (Gen g))) (genB 0)) = B := by
      rw [← hσB, ← h3.2]; exact ((ψ • σ).toSurfaceGroupHom_mk _).symm
    rw [h4, h5] at h2
    exact hAB h2
  filter_upwards [hall] with y hy
  rintro ρ rfl
  have hpair : ∀ ψ : mcg g, IsGoodPair (ρ.ev (curve ψ)) (ρ.ev (curveB ψ)) := by
    intro ψ
    refine hgood _ _ fun k hk => hy ψ k ?_
    rw [mk_mem_zeroSet (hpinv ψ k), hp]
    have h4 : ρ.hom ((ψ : MulAut (FreeGroup (Gen g))) (genA 0)) = ρ.ev (curve ψ) :=
      (ρ.toSurfaceGroupHom_mk _).symm
    have h5 : ρ.hom ((ψ : MulAut (FreeGroup (Gen g))) (genB 0)) = ρ.ev (curveB ψ) :=
      (ρ.toSurfaceGroupHom_mk _).symm
    rw [h4, h5]
    exact hk
  refine ⟨mem_top_of_dense ρ 0 ?_, hpair⟩
  have h6 := ev_curve (1 : mcg g) ρ
  rw [one_smul] at h6
  rw [← h6.1, ← h6.2]
  exact (hpair 1).dense

/-! ### The elementary tests -/

/-- The image of a representation in general position is dense. -/
theorem IsGoodRep.denseRange [NeZero g] {ρ : Rep g G} (h : IsGoodRep ρ) : DenseRange ρ.ev := by
  refine (h.pair 1).dense.mono ?_
  have h1 : Subgroup.closure {ρ.ev (curve 1), ρ.ev (curveB 1)} ≤ ρ.toSurfaceGroupHom.range := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  exact h1

theorem IsGoodRep.abelianTest [NeZero g] {ρ : Rep g G} (h : IsGoodRep ρ) : AbelianTest ρ :=
  (QuotientGroup.mk_surjective.denseRange).comp h.denseRange continuous_quotient_mk'

/-- An element acting as a scalar on a simple ideal acts trivially. -/
theorem Ad_trivial_of_scalar (hF : AdjointFacts G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (h : G) (c : ℝ) (hc : ∀ X ∈ W, Ad h X = c • X) : ∀ X ∈ W, Ad h X = X := by
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.ne_bot
  have hc2 : c * c = 1 := by
    have h1 := ip_Ad h X X
    rw [hc X hX, ip_smul_left, ip_smul_right] at h1
    have h2 : ip X X ≠ 0 := fun h0 => hX0 (ip_self_eq_zero.mp h0)
    have h3 : (c * c - 1) * ip X X = 0 := by linear_combination h1
    linarith [(mul_eq_zero.mp h3).resolve_right h2]
  rcases mul_self_eq_one_iff.mp hc2 with h1 | h1
  · intro Y hY; rw [hc Y hY, h1, one_smul]
  · exfalso
    apply hW.ne_bot
    refine (hW.eq_of_brackets hF bot_le (fun k Y hY => ?_) fun Y hY Z hZ => ?_).symm
    · rw [Submodule.mem_bot] at hY ⊢; rw [hY, map_zero]
    · have hb : Y * Z - Z * Y ∈ W := hF.bracket_mem W hW.1.2 Y (hW.1.1 hY) Z hZ
      have h2 := hc _ hb
      have h3 : Ad h (Y * Z - Z * Y) = Ad h Y * Ad h Z - Ad h Z * Ad h Y := by
        have h4 : ∀ P Q : Mat n, Ad h (P * Q) = Ad h P * Ad h Q := by
          intro P Q
          simp only [Ad_apply]
          calc _ = toMat h * P * 1 * Q * star (toMat h) := by simp [mul_assoc]
            _ = _ := by rw [← star_mul_toMat h]; simp only [mul_assoc]
        rw [map_sub, h4, h4]
      rw [h3, hc Y hY, hc Z hZ, h1] at h2
      simp only [neg_smul, one_smul, neg_mul_neg] at h2
      rw [Submodule.mem_bot]
      have h5 : (2 : ℝ) • (Y * Z - Z * Y) = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; simp
      exact (smul_eq_zero.mp h5).resolve_left two_ne_zero

theorem Ad_inv_Ad (a : G) (X : Mat n) : Ad a⁻¹ (Ad a X) = X := by
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

theorem Ad_Ad_inv (a : G) (X : Mat n) : Ad a (Ad a⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

theorem continuous_Ad_apply (X : Mat n) : Continuous fun k : G => Ad k X :=
  ((continuous_toMat.mul continuous_const).mul (continuous_star.comp continuous_toMat))

/-- An element commuting on a simple ideal with a dense set acts trivially. -/
theorem Ad_trivial_of_commute (hL : LieFacts G) (hF : AdjointFacts G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) {S : Set G} (hS : Dense S) (h : G)
    (hc : ∀ k ∈ S, ∀ X ∈ W, Ad h (Ad k X) = Ad k (Ad h X)) : ∀ X ∈ W, Ad h X = X := by
  have hall : ∀ k : G, ∀ X ∈ W, Ad h (Ad k X) = Ad k (Ad h X) := by
    intro k X hX
    have h1 : Continuous fun k : G => Ad h (Ad k X) := by
      have h2 : Continuous fun Y : Mat n => Ad h Y :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact h2.comp (continuous_Ad_apply X)
    exact closure_minimal (t := {k : G | Ad h (Ad k X) = Ad k (Ad h X)}) (fun k hk => hc k hk X hX)
      (isClosed_eq h1 (continuous_Ad_apply _)) (hS k)
  obtain ⟨c, hc'⟩ := hL.scalar W hW (Ad h) (hW.1.2 h) hall
  exact Ad_trivial_of_scalar hF hW h c hc'

theorem IsGoodRep.centralizerTest [NeZero g] (hL : LieFacts G) (hF : AdjointFacts G) {ρ : Rep g G}
    (h : IsGoodRep ρ) : CentralizerTest ρ := by
  intro W hW k hk
  refine Ad_trivial_of_commute hL hF hW h.denseRange k ?_
  rintro _ ⟨x, rfl⟩ X hX
  exact hk x X hX

/-- The closure of a cyclic group, if connected, does not shrink for powers. -/
theorem closure_zpowers_pow {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (h : H)
    (hc : IsConnected (closure (Subgroup.zpowers h : Set H))) {k : ℕ} (hk : 0 < k) :
    closure (Subgroup.zpowers (h ^ k) : Set H) = closure (Subgroup.zpowers h : Set H) := by
  let D : Subgroup H := (Subgroup.zpowers (h ^ k)).topologicalClosure
  have hD : (D : Set H) = closure (Subgroup.zpowers (h ^ k) : Set H) := rfl
  have hDc : IsClosed (D : Set H) := isClosed_closure
  have hle : Subgroup.zpowers (h ^ k) ≤ Subgroup.zpowers h :=
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers h) k)
  refine Subset.antisymm (closure_mono hle) ?_
  rw [← hD]
  -- the other cosets
  let E : Set H := ⋃ j ∈ {j : ℕ | j < k ∧ h ^ j ∉ D}, (h ^ j * ·) '' (D : Set H)
  have hEc : IsClosed E := by
    refine Set.Finite.isClosed_biUnion ((Set.finite_lt_nat k).subset fun j hj => hj.1) fun j _ => ?_
    exact (Homeomorph.mulLeft (h ^ j)).isClosedMap _ hDc
  have hcover : closure (Subgroup.zpowers h : Set H) ⊆ D ∪ E := by
    refine closure_minimal ?_ (hDc.union hEc)
    rintro _ ⟨m, rfl⟩
    have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    let j : ℕ := (m % k).toNat
    have hj : (j : ℤ) = m % k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk')
    have hjk : j < k := by
      have := Int.emod_lt_of_pos m (by exact_mod_cast hk : (0 : ℤ) < k)
      omega
    have hm : h ^ m = h ^ j * (h ^ k) ^ (m / k) := by
      rw [← zpow_natCast h j, ← zpow_natCast h k, ← zpow_mul, ← zpow_add, hj, Int.emod_add_mul_ediv]
    have hmem : (h ^ k) ^ (m / (k : ℤ)) ∈ D := subset_closure ⟨_, rfl⟩
    change h ^ m ∈ _
    rw [hm]
    by_cases hjD : h ^ j ∈ D
    · exact Or.inl (D.mul_mem hjD hmem)
    · exact Or.inr (mem_biUnion (show j ∈ {j : ℕ | j < k ∧ h ^ j ∉ D} from ⟨hjk, hjD⟩) ⟨_, hmem, rfl⟩)
  have hdisj : ∀ x ∈ (D : Set H), x ∉ E := by
    intro x hx hxE
    simp only [E, mem_iUnion] at hxE
    obtain ⟨j, hj, y, hy, rfl⟩ := hxE
    exact hj.2 (by simpa using D.mul_mem hx (D.inv_mem hy))
  intro x hx
  by_contra hxD
  have hxE : x ∈ E := (hcover hx).resolve_left hxD
  obtain ⟨y, -, hyD, hyE⟩ := isPreconnected_closed_iff.mp hc.isPreconnected D E hDc hEc hcover
    ⟨1, subset_closure (Subgroup.one_mem _), D.one_mem⟩ ⟨x, hx, hxE⟩
  exact hdisj y hyD hyE

/-! ### The motion test -/

/-- The substitution exchanging the first two handles, up to conjugation. -/
def swapFun [NeZero g] (j : Fin g) : Gen g → FreeGroup (Gen g) := fun s =>
  if s.1 = 0 then .of (j, s.2) else
    if s.1 = j then ⁅genA j, genB j⁆⁻¹ * .of ((0 : Fin g), s.2) * ⁅genA j, genB j⁆ else .of s

/-- The inverse substitution. -/
def swapInvFun [NeZero g] (j : Fin g) : Gen g → FreeGroup (Gen g) := fun s =>
  if s.1 = j then .of ((0 : Fin g), s.2) else
    if s.1 = 0 then ⁅genA (0 : Fin g), genB 0⁆ * .of (j, s.2) * ⁅genA (0 : Fin g), genB 0⁆⁻¹ else .of s

/-- The exchange of the first two handles is a mapping class. -/
def swapHandles [NeZero g] (j : Fin g) (hj : ((0 : Fin g) : ℕ) + 1 = j) : mcg g :=
  have hne : j ≠ 0 := fun h => by rw [h] at hj; omega
  ⟨autOf (swapFun j) (swapInvFun j)
      (by
        rintro ⟨k, b⟩
        by_cases h1 : k = j
        · subst h1; simp [swapFun, swapInvFun]
        · by_cases h2 : k = 0
          · subst h2
            simp [swapFun, swapInvFun, h1, hne, genA, genB, commutatorElement_def]; group
          · simp [swapFun, swapInvFun, h1, h2])
      (by
        rintro ⟨k, b⟩
        by_cases h2 : k = 0
        · subst h2; simp [swapFun, swapInvFun]
        · by_cases h1 : k = j
          · subst h1
            simp [swapFun, swapInvFun, hne, hne.symm, genA, genB, commutatorElement_def]; group
          · simp [swapFun, swapInvFun, h1, h2]),
    mem_mcg_of_fix (lift_relator_of_pair _ 0 j hj
      (fun k h1 h2 => by simp [swapFun, h1, h2, genA, genB])
      (by simp [swapFun, hne, genA, genB, commutatorElement_def]; group))⟩

/-- The values of a power of the twist about `a_1`. -/
theorem twist_pow_val [NeZero g] (ρ : Rep g G) (k : ℕ) :
    (twist (1 : mcg g) ^ k • ρ).val (0, false) = ρ.val (0, false) ∧
    (twist (1 : mcg g) ^ k • ρ).val (0, true) = ρ.val (0, true) * (ρ.val (0, false))⁻¹ ^ k ∧
    ∀ j ≠ 0, ∀ b, (twist (1 : mcg g) ^ k • ρ).val (j, b) = ρ.val (j, b) := by
  have h1 : twist (1 : mcg g) = twistA 0 := by simp [twist]
  have hstep : ∀ σ : Rep g G, (twist (1 : mcg g) • σ).val (0, false) = σ.val (0, false) ∧
      (twist (1 : mcg g) • σ).val (0, true) = σ.val (0, true) * (σ.val (0, false))⁻¹ ∧
      ∀ j ≠ 0, ∀ b, (twist (1 : mcg g) • σ).val (j, b) = σ.val (j, b) := by
    intro σ
    have hval : ∀ s, (twist (1 : mcg g) • σ).val s =
        σ.hom (FreeGroup.lift (Function.update FreeGroup.of (0, true) (genB 0 * (genA 0)⁻¹)) (.of s)) := by
      intro s
      rw [← Rep.hom_of, Rep.hom_mcg, h1]
      rfl
    refine ⟨?_, ?_, fun j hj b => ?_⟩
    · rw [hval]; simp
    · rw [hval]; simp [genA, genB]
    · rw [hval]; simp [hj]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨s1, s2, s3⟩ := hstep (twist (1 : mcg g) ^ k • ρ)
    rw [pow_succ', mul_smul]
    refine ⟨s1.trans i1, ?_, fun j hj b => (s3 j hj b).trans (i3 j hj b)⟩
    rw [s2, i2, i1, pow_succ, mul_assoc]

theorem IsGoodRep.motionTest [NeZero g] (hg : 2 ≤ g) (hL : LieFacts G) (hF : AdjointFacts G)
    {ρ : Rep g G} (h : IsGoodRep ρ) : MotionTest ρ := by
  intro W hW
  refine ⟨1, fun k hk => ?_⟩
  rintro ⟨u, hu⟩
  let j : Fin g := ⟨1, by omega⟩
  have hj : ((0 : Fin g) : ℕ) + 1 = j := by simp [j]
  have hj0 : j ≠ 0 := fun h => by rw [h] at hj; omega
  obtain ⟨t1, t2, t3⟩ := twist_pow_val ρ k
  have hev : ∀ (σ : Rep g G) (s : Gen g), σ.ev (PresentedGroup.mk {relator g} (.of s)) = σ.val s :=
    fun σ s => (σ.toSurfaceGroupHom_mk _).trans (σ.hom_of s)
  -- the conjugating element commutes on `W` with the second handle
  have hsw := h.pair (swapHandles j hj)
  have e1 : ρ.ev (curve (swapHandles j hj)) = ρ.val (j, false) := by
    refine (ρ.toSurfaceGroupHom_mk _).trans ?_
    simp [swapHandles, swapFun, genA]
  have e2 : ρ.ev (curveB (swapHandles j hj)) = ρ.val (j, true) := by
    refine (ρ.toSurfaceGroupHom_mk _).trans ?_
    simp [swapHandles, swapFun, genB]
  rw [e1, e2] at hsw
  have hcomm : ∀ b, ∀ X ∈ W, Ad u (Ad (ρ.val (j, b)) X) = Ad (ρ.val (j, b)) (Ad u X) := by
    intro b X hX
    have h1 := hu (PresentedGroup.mk {relator g} (.of (j, b))) (Ad u X) (hW.1.2 u X hX)
    rw [hev, hev, t3 j hj0, Ad_mul, Ad_mul, ← Ad_mul u⁻¹ u, inv_mul_cancel, Ad_one] at h1
    exact h1
  let S : Subgroup G :=
    { carrier := {k | ∀ X ∈ W, Ad u (Ad k X) = Ad k (Ad u X)}
      one_mem' := fun X _ => by simp
      mul_mem' := fun {a b} ha hb X hX => by
        rw [Ad_mul, ha _ (hW.1.2 b X hX), hb X hX, Ad_mul]
      inv_mem' := fun {a} ha X hX => by
        have h1 := ha (Ad a⁻¹ X) (hW.1.2 _ X hX)
        rw [Ad_Ad_inv] at h1
        rw [h1, Ad_inv_Ad] }
  have hSd : Dense (S : Set G) := hsw.dense.mono ((Subgroup.closure_le S).mpr (by
    rintro x (rfl | rfl)
    · exact hcomm false
    · exact hcomm true))
  have hu1 : ∀ X ∈ W, Ad u X = X := Ad_trivial_of_commute hL hF hW hSd u fun k hk => hk
  -- so a power of the holonomy acts trivially on `W`
  set A := ρ.val (0, false) with hA
  set B := ρ.val (0, true) with hB
  have hpow : ∀ X ∈ W, Ad (A⁻¹ ^ k) X = X := by
    intro X hX
    have h1 := hu (PresentedGroup.mk {relator g} (.of (0, true))) X hX
    have hui : Ad u⁻¹ X = X := by
      have h2 := hu1 _ (hW.1.2 u⁻¹ X hX)
      rw [← Ad_mul, mul_inv_cancel, Ad_one] at h2
      exact h2.symm
    rw [hev, hev, t2, Ad_mul, Ad_mul, hui, hu1 _ (hW.1.2 _ X hX), Ad_mul] at h1
    have h3 := congrArg (Ad B⁻¹) h1
    rwa [Ad_inv_Ad, Ad_inv_Ad] at h3
  -- by general position the holonomy itself acts trivially
  have h0 := h.pair 1
  have h6 := ev_curve (1 : mcg g) ρ
  rw [one_smul] at h6
  rw [h6.1, h6.2] at h0
  let T : Subgroup G :=
    { carrier := {k | ∀ X ∈ W, Ad k X = X}
      one_mem' := fun X _ => by simp
      mul_mem' := fun {a b} ha hb X hX => by rw [Ad_mul, hb X hX, ha X hX]
      inv_mem' := fun {a} ha X hX => by
        have h1 := congrArg (Ad a⁻¹) (ha X hX)
        rw [← Ad_mul, inv_mul_cancel, Ad_one] at h1
        exact h1.symm }
  have hTc : IsClosed (T : Set G) := by
    have : (T : Set G) = ⋂ X ∈ W, {k : G | Ad k X = X} := by ext; simp [T]
    rw [this]
    exact isClosed_biInter fun X _ => isClosed_eq (continuous_Ad_apply X) continuous_const
  have hAT : A ∈ T := by
    have h1 : A ^ k ∈ T := by
      have : A⁻¹ ^ k ∈ T := hpow
      simpa using T.inv_mem this
    have h2 : closure (Subgroup.zpowers (A ^ k) : Set G) ⊆ T :=
      closure_minimal (Subgroup.zpowers_le.mpr h1) hTc
    rw [closure_zpowers_pow A h0.left.isConnected hk] at h2
    exact h2 (subset_closure (Subgroup.mem_zpowers A))
  -- then the dense group generated by the pair acts through a commutative group
  have hBc : ∀ X ∈ W, Ad B X = X := by
    refine Ad_trivial_of_commute hL hF hW h0.dense B fun x hx X hX => ?_
    induction hx using Subgroup.closure_induction generalizing X with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [hAT X hX, hAT _ (hW.1.2 B X hX)]
      · rfl
    | one => simp
    | mul a b _ _ ha hb => rw [Ad_mul, ha _ (hW.1.2 b X hX), hb X hX, Ad_mul]
    | inv a _ ha =>
      have h1 := ha (Ad a⁻¹ X) (hW.1.2 _ X hX)
      rw [Ad_Ad_inv] at h1
      rw [h1, Ad_inv_Ad]
  have hall : ∀ x : G, x ∈ T := by
    intro x
    have h1 : (Subgroup.closure {A, B} : Set G) ⊆ T := (Subgroup.closure_le T).mpr (by
      rintro y (rfl | rfl)
      · exact hAT
      · exact hBc)
    exact closure_minimal h1 hTc (h0.dense x)
  exact hW.2.1 fun X hX => mem_centre (hW.1.1 hX) fun x => hall x X hX

/-! ### The algebra test almost everywhere -/

section AlmostEverywhere

variable {ν : Measure (CharSpace g G)}

/-- The normalized volume of a component. -/
def compMeasure (ν : Measure (CharSpace g G)) (x : CharSpace g G) : Measure (CharSpace g G) :=
  (ν (connectedComponent x))⁻¹ • ν.restrict (connectedComponent x)

theorem compMeasure_isProbability (hV : VolumeFacts g G ν) (hC : ComponentFacts g G)
    (x : CharSpace g G) : IsProbabilityMeasure (compMeasure ν x) := by
  constructor
  have h1 : 0 < ν (connectedComponent x) := by
    simpa using hV.pos x univ isOpen_univ ⟨x, trivial, mem_connectedComponent⟩
  rw [compMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h1.ne' (hV.finite x).ne

theorem compMeasure_ac (ν : Measure (CharSpace g G)) (x : CharSpace g G) :
    compMeasure ν x ≪ ν.restrict (connectedComponent x) := Measure.smul_absolutelyContinuous

theorem ac_compMeasure (hV : VolumeFacts g G ν) (x : CharSpace g G) :
    ν.restrict (connectedComponent x) ≪ compMeasure ν x :=
  Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (hV.finite x).ne)

theorem mcg_preimage_component (hC : ComponentFacts g G) (φ : mcg g) (x : CharSpace g G) :
    (φ • ·) ⁻¹' connectedComponent x = connectedComponent x := by
  ext y
  rw [mem_preimage, ← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
    connectedComponent_eq (hC.mcg_mem φ y)]

/-- The normalized volume is ergodic for the full mapping class group. -/
theorem compMeasure_ergodic [Countable (mcg g)] (hV : VolumeFacts g G ν) (hC : ComponentFacts g G)
    (herg : ErgodicFact g G ν) (x : CharSpace g G) :
    ErgodicSMul (mcg g) (CharSpace g G) (compMeasure ν x) := by
  have hinv : SMulInvariantMeasure (mcg g) (CharSpace g G) (compMeasure ν x) := by
    refine ⟨fun φ E hE => ?_⟩
    have hm : MeasurableSet ((φ • ·) ⁻¹' E : Set (CharSpace g G)) :=
      (continuous_const_smul φ).measurable hE
    rw [compMeasure, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hm,
      Measure.restrict_apply hE]
    congr 1
    conv_lhs => rw [← mcg_preimage_component hC φ x, ← preimage_inter]
    exact herg.1.measure_preimage_smul φ (hE.inter (hC.isOpen x).measurableSet)
  have := hinv
  refine { aeconst_of_forall_preimage_smul_ae_eq := fun {E₀} hE₀ hEae => ?_ }
  -- replace the set by a strictly invariant one
  let E : Set (CharSpace g G) := ⋂ φ : mcg g, (φ • ·) ⁻¹' E₀
  have hE : MeasurableSet E :=
    MeasurableSet.iInter fun φ => (continuous_const_smul φ).measurable hE₀
  have hEinv : ∀ φ : mcg g, (φ • ·) ⁻¹' E = E := by
    intro φ
    ext y
    simp only [E, mem_preimage, mem_iInter, smul_smul]
    exact ⟨fun h θ => by simpa using h (θ * φ⁻¹), fun h θ => h (θ * φ)⟩
  have hEE : E =ᵐ[compMeasure ν x] E₀ := by
    have h1 : ∀ᵐ y ∂compMeasure ν x, ∀ φ : mcg g, (φ • y ∈ E₀ ↔ y ∈ E₀) :=
      ae_all_iff.mpr fun φ => (hEae φ).mono fun y hy => iff_of_eq hy
    filter_upwards [h1] with y hy
    refine propext ⟨fun h => by simpa using mem_iInter.mp h 1, fun h => mem_iInter.mpr fun φ => ?_⟩
    exact (hy φ).mpr h
  refine EventuallyConst.congr ?_ hEE
  rcases herg.2 x E hE hEinv with h | h
  · refine eventuallyConst_set.mpr (Or.inr ?_)
    have h1 : compMeasure ν x E = 0 := compMeasure_ac ν x (by
      rw [Measure.restrict_apply hE, inter_comm]; exact h)
    rw [ae_iff]
    simp only [not_not]
    exact h1
  · refine eventuallyConst_set.mpr (Or.inl ?_)
    have h1 : compMeasure ν x Eᶜ = 0 := compMeasure_ac ν x (by
      rw [Measure.restrict_apply hE.compl, inter_comm]; exact h)
    exact h1

/-- The support of the normalized volume contains the component. -/
theorem component_subset_support (hV : VolumeFacts g G ν) (x : CharSpace g G) :
    connectedComponent x ⊆ (compMeasure ν x).support := by
  intro y hy
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O, hOU, hO, hyO⟩ := mem_nhds_iff.mp hU
  rw [pos_iff_ne_zero]
  intro h0
  have h1 := ac_compMeasure hV x (measure_mono_null hOU h0)
  rw [Measure.restrict_apply hO.measurableSet] at h1
  exact (hV.pos x O hO ⟨y, hyO, hy⟩).ne' h1

/-- **Almost every character is good.** Every representation of almost every character of a component is
in general position and passes the four tests. -/
theorem ae_tests [NeZero g] [Countable (mcg g)] (hg : 2 ≤ g) (hL : LieFacts G) (hF : AdjointFacts G)
    (hgp : GoodPairStmt G) (hC : ComponentFacts g G) (hV : VolumeFacts g G ν)
    (herg : ErgodicFact g G ν) (hTS : TwistSpanStmt g G) (hMA : MaxAlgebraStmt g G)
    (x : CharSpace g G) :
    ∀ᵐ y ∂compMeasure ν x, ∀ ρ : Rep g G, CharSpace.mk ρ = y → IsGoodRep ρ ∧
      CentralizerTest ρ ∧ AbelianTest ρ ∧ AlgebraTest ρ ∧ MotionTest ρ := by
  have := compMeasure_isProbability hV hC x
  have := compMeasure_ergodic hV hC herg x
  have h1 := (compMeasure_ac ν x).ae_le (ae_isGoodRep hgp hC hV x)
  have h2 := ae_support_subset_orbit_closure (mcg g) (μ := compMeasure ν x)
  have h3 : ∀ᵐ y ∂compMeasure ν x, y ∈ connectedComponent x :=
    (compMeasure_ac ν x).ae_le (ae_restrict_mem (hC.isOpen x).measurableSet)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rintro ρ rfl
  have hgood := hy1 ρ rfl
  have hdense : ZariskiDenseIn (MulAction.orbit (mcg g) (CharSpace.mk ρ))
      (connectedComponent (CharSpace.mk ρ)) := by
    intro p hp hsub
    rw [← connectedComponent_eq hy3]
    exact (component_subset_support hV x).trans (hy2.trans (closure_minimal hsub (isClosed_zeroSet hp)))
  exact ⟨hgood, hgood.centralizerTest hL hF, hgood.abelianTest, hMA ρ hgood (hTS ρ hgood hdense),
    hgood.motionTest hg hL hF⟩

end AlmostEverywhere

end GoldmanDenseOrbits
