-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Central

/-!
# The motion test gives an effective twist direction

* The centralizer test puts the character into the top stratum.
* If all infinitesimal twists along `ψ(a_1)` by the Lie algebra of the cyclic closure were trivial in the
  block of a simple ideal `W`, some power of the twist would fix the projected character.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- A subgroup that contains the exponentials of the Lie algebra is everything. -/
theorem eq_top_of_exp (hconn : ConnectedSpace G) (hL : LieFacts G) (H : Subgroup G)
    (h : ∀ k : G, ∀ X ∈ lieAlg G, toMat k = NormedSpace.exp X → k ∈ H) : H = ⊤ := by
  obtain ⟨V, hV, hVX⟩ := hL.exp_nhds univ univ_mem
  have h1 : (H : Set G) ∈ 𝓝 (1 : G) := mem_of_superset hV fun k hk => by
    obtain ⟨X, hX, -, hX'⟩ := hVX k hk
    exact h k X hX hX'
  have h2 : IsOpen (H : Set G) := H.isOpen_of_mem_nhds h1
  have h3 : IsClopen (H : Set G) := ⟨H.isClosed_of_isOpen h2, h2⟩
  rcases isClopen_iff.mp h3 with h4 | h4
  · exact absurd H.one_mem (by rw [← SetLike.mem_coe, h4]; simp)
  · exact SetLike.coe_injective (by rw [h4]; rfl)

/-- The centralizer test puts the character into the top stratum. -/
theorem mem_top_of_centralizerTest (hconn : ConnectedSpace G) (hL : LieFacts G) {ρ : Rep g G}
    (h : CentralizerTest ρ) : CharSpace.mk ρ ∈ topStratum G := by
  refine ⟨ρ, rfl, fun a ha => ?_⟩
  have h1 : ∀ x, a * ρ.ev x = ρ.ev x * a := by
    refine gen_induction (1 : mcg g) (by simp [ev_one]) (fun x y hx hy => ?_) (fun x hx => ?_)
      fun s => ?_
    · rw [ev_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
    · rw [ev_inv]; exact (show Commute a (ρ.ev x) from hx).inv_right
    · rw [gen_one, ev_of]; exact ha s
  have h2 : lieAlg G ≤ LinearMap.ker (Ad a - 1) := by
    rw [← hL.sup]
    refine sup_le (fun Z hZ => ?_) (sSup_le fun W hW X hX => ?_)
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, (mem_centreAlg.mp hZ).2 a, sub_self]
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, h W hW a (fun x Y _ => ?_) X hX,
        sub_self]
      rw [← Ad_mul, ← Ad_mul, h1]
  have h3 : Subgroup.centralizer ({a} : Set G) = ⊤ := by
    refine eq_top_of_exp hconn hL _ fun k X hX hk => ?_
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h4 := h2 hX
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h4
    apply toMat_injective
    rw [toMat_mul, toMat_mul, hk]
    have h5 := mul_exp_comm (Ad_eq_self_iff.mp h4) 1
    rw [one_smul] at h5
    exact h5.symm
  rw [Subgroup.mem_center_iff]
  intro k
  have h6 : k ∈ Subgroup.centralizer ({a} : Set G) := by rw [h3]; trivial
  exact Subgroup.mem_centralizer_singleton_iff.mp h6

/-- Two homomorphisms that act in the same way on a stable subspace on generators act in the same way. -/
theorem Ad_eq_of_gen {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (ψ : mcg g) {σ τ : Rep g G}
    (h : ∀ s, ∀ X ∈ W, Ad (σ.ev (gen ψ s)) X = Ad (τ.ev (gen ψ s)) X) (x : SurfaceGroup g) :
    ∀ X ∈ W, Ad (σ.ev x) X = Ad (τ.ev x) X := by
  refine gen_induction ψ (p := fun x => ∀ X ∈ W, Ad (σ.ev x) X = Ad (τ.ev x) X) ?_ ?_ ?_ h x
  · intro X _; rw [ev_one, ev_one]
  · intro x y hx hy X hX
    rw [ev_mul, ev_mul, Ad_mul, Ad_mul, hy X hX, hx _ (hW.2 _ X hX)]
  · intro x hx X hX
    rw [ev_inv, ev_inv]
    have h1 := hx _ (hW.2 (τ.ev x)⁻¹ X hX)
    rw [Ad_inv_Ad] at h1
    have h2 := congrArg (Ad (σ.ev x)⁻¹) h1
    rw [← Ad_mul, inv_mul_cancel, Ad_one] at h2
    exact h2.symm

theorem exp_add_comm {A B : Mat n} (h : A * B = B * A) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  Matrix.exp_add_of_commute A B h

/-- **An effective twist direction.** -/
theorem exists_effective [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hL : LieFacts G) {ρ : Rep g G} (hO : OmegaFacts ρ) (hnd : NondegenerateFact g G)
    (htop : CharSpace.mk ρ ∈ topStratum G) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    {ψ : mcg g} (hψ : ∀ k : ℕ, 0 < k → ¬ SameCharOn W (twist ψ ^ k • ρ) ρ) {m : ℕ} (hm : 0 < m) :
    ∃ X ∈ Lz (ρ.ev (curve ψ) ^ m), ∃ w ∈ Z1 ρ, (∀ x, w x ∈ W) ∧ ip X (w (curve ψ)) ≠ 0 := by
  by_contra! hcon
  set c := ρ.ev (curve ψ) with hc
  set B := ρ.ev (curveB ψ) with hBdef
  -- a power of the holonomy is an exponential
  obtain ⟨j, hj, X₁, hX₁, hX₁'⟩ := exists_pow_eq_exp hG (c ^ m)
  have hX := Lz_neg hX₁
  set X := -X₁ with hXdef
  have hXfix := mem_fixAlg.mp (Lz_pow_le_fixAlg hX)
  let XW := orthProj W X
  have hXWmem : XW ∈ W := orthProj_mem W X
  have hXWfix : XW ∈ fixAlg c := mem_fixAlg.mpr ⟨hW.1.1 hXWmem, by
    rw [← orthProj_Ad hW.1.2, hXfix.2]⟩
  -- the twist cocycle of the `W`-part is a coboundary
  obtain ⟨u, hu, hugen, huω, -⟩ := exists_twist_cocycle hL hO ψ hXWfix
  have huB : (⟨u, hu⟩ : Z1 ρ) ∈ B1 ρ := by
    refine hnd ρ htop _ fun v => ?_
    rw [huω v.1 v.2, neg_eq_zero]
    have h1 := hcon X hX _ (proj_mem_Z1 hW.1 v.2) fun x => orthProj_mem W _
    rw [ip_comm, ← ip_orthProj _ hXWmem, ip_comm]
    exact (ip_orthProj X (orthProj_mem W _)).trans h1
  obtain ⟨Y₀, hY₀, hY₀u⟩ := huB
  let Y := orthProj W Y₀
  have hYmem : Y ∈ W := orthProj_mem W Y₀
  have hYne : ∀ s, s ≠ (0, true) → Ad (ρ.ev (gen ψ s)) Y = Y := by
    intro s hs
    have h1 := (hugen s).symm.trans (hY₀u (gen ψ s))
    rw [ite_eq_right hs] at h1
    rw [← orthProj_Ad hW.1.2, sub_eq_zero.mp h1.symm]
  have hYB : Ad B Y - Y = Ad B XW := by
    have h1 := (hugen (0, true)).symm.trans (hY₀u (gen ψ (0, true)))
    rw [ite_eq_left rfl] at h1
    have h2 := congrArg (orthProj W) h1
    rw [map_sub, orthProj_Ad hW.1.2, orthProj_Ad hW.1.2, orthProj_of_mem hXWmem] at h2
    exact h2.symm
  have hYc : Y * toMat c = toMat c * Y := (Ad_eq_self_iff.mp (hYne (0, false) (by simp))).symm
  have hYcm : Y * toMat (c ^ m) = toMat (c ^ m) * Y := by
    rw [toMat_pow]; exact ((show Commute Y (toMat c) from hYc).pow_right m)
  have hYX : Y * X = X * Y := comm_of_mem_Lz hYcm hX
  have hYX' : (X - XW) * Y = Y * (X - XW) := sub_orthProj_comm hL hW hXfix.1 hYmem
  have hYXW : Y * XW = XW * Y := by
    have h1 : XW = X - (X - XW) := by abel
    rw [h1, mul_sub, sub_mul, hYX, hYX']
  -- the group elements
  obtain ⟨a, ha⟩ := (hL.mem_iff Y).mp (hW.1.1 hYmem) 1
  obtain ⟨b, hb⟩ := (hL.mem_iff XW).mp (hW.1.1 hXWmem) 1
  obtain ⟨d, hd⟩ := (hL.mem_iff (X - XW)).mp (Submodule.sub_mem _ hXfix.1 (hW.1.1 hXWmem)) 1
  rw [one_smul] at ha hb hd
  have hdW : ∀ Z ∈ W, Ad d Z = Z := by
    intro Z hZ
    rw [Ad_eq_self_iff, hd]
    have h1 := mul_exp_comm (sub_orthProj_comm hL hW hXfix.1 hZ).symm 1
    rw [one_smul] at h1
    exact h1.symm
  have hz : c ^ (-((m * j : ℕ) : ℤ)) = b * d := by
    apply toMat_injective
    rw [_root_.zpow_neg, zpow_natCast, pow_mul, exp_neg_eq hX₁', toMat_mul, hb, hd, ← exp_add_comm]
    · rw [← hXdef, add_sub_cancel]
    · have h1 := sub_orthProj_comm hL hW hXfix.1 hXWmem
      exact h1.symm
  have haB : a⁻¹ * B * a = B * b := by
    have h1 : Ad B⁻¹ Y = Y - XW := by
      have h2 := congrArg (Ad B⁻¹) hYB
      rw [map_sub, ← Ad_mul, ← Ad_mul, inv_mul_cancel, Ad_one, Ad_one] at h2
      rw [← h2]; abel
    have h3 : B⁻¹ * a⁻¹ * B * a = b := by
      apply toMat_injective
      have h4 : toMat (B⁻¹ * a⁻¹ * B) = NormedSpace.exp (-(Y - XW)) := by
        have h5 := exp_Ad B⁻¹ (-Y) 1
        rw [one_smul, one_smul, map_neg, h1] at h5
        rw [h5, toMat_mul, toMat_mul, exp_neg_eq ha, ← toMat_inv, inv_inv]
      rw [toMat_mul, h4, ha, hb, ← exp_add_comm]
      · congr 1; abel
      · rw [neg_mul, mul_neg, sub_mul, mul_sub, hYXW]
    rw [← h3]; group
  -- the twisted representation is conjugate on `W`
  refine hψ (m * j) (Nat.mul_pos hm hj) ⟨a, ?_⟩
  have hmain : ∀ x, ∀ Z ∈ W, Ad ((twist ψ ^ (m * j) • ρ).ev x) Z = Ad ((a⁻¹ • ρ).ev x) Z := by
    refine Ad_eq_of_gen hW.1 ψ fun s Z hZ => ?_
    rw [twist_pow_smul, twistBy_ev_gen, ev_smul, inv_inv]
    split_ifs with hs
    · subst hs
      change Ad (B * c ^ (-((m * j : ℕ) : ℤ))) Z = Ad (a⁻¹ * B * a) Z
      rw [hz, haB, ← mul_assoc, Ad_mul, hdW Z hZ]
    · have h1 : a⁻¹ * ρ.ev (gen ψ s) * a = ρ.ev (gen ψ s) := by
        have h2 : ρ.ev (gen ψ s) * a = a * ρ.ev (gen ψ s) := by
          apply toMat_injective
          rw [toMat_mul, toMat_mul, ha]
          have h3 := mul_exp_comm (Ad_eq_self_iff.mp (hYne s hs)) 1
          rwa [one_smul] at h3
        rw [mul_assoc, h2, inv_mul_cancel_left]
      rw [h1]
  intro x Z hZ
  rw [Ad_mul, Ad_mul, hmain x _ (hW.1.2 _ Z hZ), ev_smul, inv_inv, ← Ad_mul, ← Ad_mul]
  congr 2
  group

end GoldmanDenseOrbits.Positive
