-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# The Lie algebra: projections, brackets and the centralizer test

* Orthogonal projections to stable subspaces commute with the adjoint action, and the projections to the
  centre and to the simple ideals add up to the identity of `𝔤`.
* A simple ideal is not commutative. So an element of `G` acting on it by a scalar acts trivially.
* If a representation passes the centralizer test, then its centralizer is the centre of `G`, and it has
  no invariant vector in a simple ideal.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Projections -/

theorem ip_add_right (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := by
  rw [ip_comm, ip_add_left, ip_comm Y, ip_comm Z]

theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y := by
  rw [ip_comm, ip_smul_left, ip_comm]

@[simp] theorem ip_zero_left (Y : Mat n) : ip 0 Y = 0 := by simp [ip]

@[simp] theorem ip_zero_right (Y : Mat n) : ip Y 0 = 0 := by simp [ip]

theorem ip_neg_left (X Y : Mat n) : ip (-X) Y = - ip X Y := by simp [ip]

theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by simp [ip, sub_mul]

theorem ip_orthProj_left (W : Submodule ℝ (Mat n)) (X : Mat n) {Y : Mat n} (hY : Y ∈ W) :
    ip (orthProj W X) Y = ip X Y := by
  have h := ip_sub_orthProj W X hY
  rw [ip_sub_left] at h
  linarith

theorem orthProj_unique {W : Submodule ℝ (Mat n)} {X P : Mat n} (hP : P ∈ W)
    (h : ∀ Y ∈ W, ip (X - P) Y = 0) : orthProj W X = P := by
  have h1 : orthProj W X - P ∈ W := W.sub_mem (orthProj_mem W X) hP
  have h2 : ip (orthProj W X - P) (orthProj W X - P) = 0 := by
    have h3 := h _ h1
    have h4 := ip_sub_orthProj W X h1
    have h5 : orthProj W X - P = (X - P) - (X - orthProj W X) := by abel
    conv_lhs => rw [h5, ip_sub_left, ← h5]
    rw [h3, h4, sub_zero]
  exact sub_eq_zero.mp (ip_self_eq_zero.mp h2)

theorem orthProj_of_mem {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : orthProj W X = X :=
  orthProj_unique hX fun Y _ => by simp

theorem orthProj_of_perp {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : ∀ Y ∈ W, ip X Y = 0) :
    orthProj W X = 0 :=
  orthProj_unique W.zero_mem fun Y hY => by simpa using hX Y hY

theorem ip_orthProj_comm (W : Submodule ℝ (Mat n)) (X Y : Mat n) :
    ip (orthProj W X) Y = ip X (orthProj W Y) := by
  rw [← ip_orthProj_left W X (orthProj_mem W Y), ip_comm _ Y, ← ip_orthProj_left W Y (orthProj_mem W X),
    ip_comm]

@[simp] theorem Ad_inv_Ad (h : G) (X : Mat n) : Ad h⁻¹ (Ad h X) = X := by rw [← Ad_mul]; simp

@[simp] theorem Ad_Ad_inv (h : G) (X : Mat n) : Ad h (Ad h⁻¹ X) = X := by rw [← Ad_mul]; simp

theorem ip_Ad_left (h : G) (X Y : Mat n) : ip (Ad h X) Y = ip X (Ad h⁻¹ Y) := by
  rw [← ip_Ad h X, Ad_Ad_inv]

/-- The projection to a stable subspace commutes with the adjoint action. -/
theorem orthProj_Ad {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (h : G) (X : Mat n) :
    orthProj W (Ad h X) = Ad h (orthProj W X) :=
  orthProj_unique (hW h _ (orthProj_mem W X)) fun Y hY => by
    rw [← map_sub, ip_Ad_left]
    exact ip_sub_orthProj W X (hW _ _ hY)

theorem mem_fixAlg {h : G} {X : Mat n} : X ∈ fixAlg h ↔ X ∈ lieAlg G ∧ Ad h X = X := by
  simp [fixAlg, sub_eq_zero]

theorem mem_centreAlg {X : Mat n} : X ∈ centreAlg G ↔ X ∈ lieAlg G ∧ ∀ h : G, Ad h X = X := by
  simp [centreAlg, sub_eq_zero]

/-! ### Brackets -/

section Deriv

theorem exp_mul_exp_neg {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (X : R) (t : ℝ) :
    NormedSpace.exp (t • X) * NormedSpace.exp (t • (-X)) = 1 := by
  have := NormedAlgebra.restrictScalars ℚ ℝ R
  have h : Commute (t • X) (t • (-X)) := ((Commute.refl X).neg_right.smul_left t).smul_right t
  rw [← NormedSpace.exp_add_of_commute h]
  simp

theorem deriv_conj_mem {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [FiniteDimensional ℝ R] (W : Submodule ℝ R) (X Y : R)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X)) - Y ∈ W) :
    X * Y - Y * X ∈ W := by
  have hd1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-X))) (-X) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X)))
      (X * Y - Y * X) 0 := by
    have h1 := (hd1.mul_const Y).mul hd2
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_neg, mul_one, ← sub_eq_add_neg] at h1
    exact h1
  refine (W.closed_of_finiteDimensional).mem_of_tendsto hd.tendsto_slope_zero (.of_forall fun t => ?_)
  refine W.smul_mem _ ?_
  simpa using h t

theorem commute_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {X Y : R}
    (h : Commute X Y) : Commute (NormedSpace.exp X) Y := by
  have := NormedAlgebra.restrictScalars ℚ ℝ R
  exact h.exp_left

open scoped Matrix.Norms.Operator

theorem mat_exp_mul_exp_neg (X : Mat n) (t : ℝ) :
    NormedSpace.exp (t • X) * NormedSpace.exp (t • (-X)) = 1 := exp_mul_exp_neg X t

theorem mat_deriv_conj_mem (W : Submodule ℝ (Mat n)) (X Y : Mat n)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X)) - Y ∈ W) :
    X * Y - Y * X ∈ W := deriv_conj_mem W X Y h

theorem mat_commute_exp {X Y : Mat n} (h : Commute X Y) : Commute (NormedSpace.exp X) Y := commute_exp h

/-- Differentiating the adjoint action along a one-parameter group in a subspace. -/
theorem bracket_mem (hL : LieFacts G) {W : Submodule ℝ (Mat n)} {X Y : Mat n} (hX : X ∈ lieAlg G)
    (h : ∀ k : G, ∀ t : ℝ, toMat k = NormedSpace.exp (t • X) → Ad k Y - Y ∈ W) : X * Y - Y * X ∈ W := by
  refine mat_deriv_conj_mem W X Y fun t => ?_
  obtain ⟨k, hk⟩ := (hL.mem_iff X).mp hX t
  have h2 : star (toMat k) = NormedSpace.exp (t • (-X)) := by
    have h3 := mat_exp_mul_exp_neg X t
    rw [← hk] at h3
    calc star (toMat k) = star (toMat k) * (toMat k * NormedSpace.exp (t • (-X))) := by rw [h3, mul_one]
      _ = _ := by rw [← mul_assoc, star_mul_toMat, one_mul]
  have h4 := h k t hk
  rwa [Ad_apply, h2, hk] at h4

/-- An element commuting with `X` commutes with `exp X`. -/
theorem Ad_exp_of_commute {k : G} {X Y : Mat n} (hk : toMat k = NormedSpace.exp X) (h : Commute X Y) :
    Ad k Y = Y := by
  have h1 : Commute (NormedSpace.exp X) Y := mat_commute_exp h
  rw [Ad_apply, hk, h1.eq, ← hk, mul_assoc, toMat_mul_star, mul_one]

end Deriv

theorem bracket_mem_of_stable (hL : LieFacts G) {W : Submodule ℝ (Mat n)}
    (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {X Y : Mat n} (hX : X ∈ lieAlg G) (hY : Y ∈ W) :
    X * Y - Y * X ∈ W :=
  bracket_mem hL hX fun k _ _ => W.sub_mem (hW k Y hY) hY

theorem commute_of_fixed (hL : LieFacts G) {X Y : Mat n} (hX : X ∈ lieAlg G)
    (h : ∀ k : G, ∀ t : ℝ, toMat k = NormedSpace.exp (t • X) → Ad k Y = Y) : Commute X Y := by
  have h1 := bracket_mem (W := ⊥) hL hX fun k t hk => by rw [h k t hk, sub_self]; exact Submodule.zero_mem _
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h1)

/-- A subgroup containing all exponentials is the whole group. -/
theorem eq_top_of_exp (hL : LieFacts G) [ConnectedSpace G] (K : Subgroup G)
    (h : ∀ k : G, ∀ X ∈ lieAlg G, toMat k = NormedSpace.exp X → k ∈ K) : K = ⊤ := by
  obtain ⟨V, hV, h1⟩ := hL.exp_nhds univ univ_mem
  have h2 : (K : Set G) ∈ 𝓝 (1 : G) := by
    refine mem_of_superset hV fun k hk => ?_
    obtain ⟨X, hX, -, h3⟩ := h1 k hk
    exact h k X hX h3
  have h3 : IsOpen (K : Set G) := K.isOpen_of_mem_nhds h2
  have h4 : IsClopen (K : Set G) := ⟨K.isClosed_of_isOpen h3, h3⟩
  have h5 := h4.eq_univ ⟨1, K.one_mem⟩
  exact SetLike.coe_injective (by rw [h5]; rfl)

/-- A vector fixed by all exponentials is fixed. -/
theorem Ad_eq_of_commute (hL : LieFacts G) [ConnectedSpace G] {X : Mat n}
    (h : ∀ Y ∈ lieAlg G, Commute Y X) (k : G) : Ad k X = X := by
  let K : Subgroup G :=
    { carrier := {k | Ad k X = X}
      one_mem' := Ad_one X
      mul_mem' := fun {a b} ha hb => by
        change Ad (a * b) X = X
        rw [Ad_mul, show Ad b X = X from hb, show Ad a X = X from ha]
      inv_mem' := fun {a} ha => by
        change Ad a⁻¹ X = X
        conv_lhs => rw [← show Ad a X = X from ha]
        exact Ad_inv_Ad a X }
  have h1 : K = ⊤ := eq_top_of_exp hL K fun k Y hY hk => Ad_exp_of_commute hk (h Y hY)
  have h2 : k ∈ K := h1 ▸ Subgroup.mem_top k
  exact h2

theorem mem_centreAlg_of_commute (hL : LieFacts G) [ConnectedSpace G] {X : Mat n} (hX : X ∈ lieAlg G)
    (h : ∀ Y ∈ lieAlg G, Commute Y X) : X ∈ centreAlg G :=
  mem_centreAlg.mpr ⟨hX, Ad_eq_of_commute hL h⟩

/-- The centre commutes with the Lie algebra. -/
theorem commute_centre (hL : LieFacts G) {X Z : Mat n} (hX : X ∈ lieAlg G) (hZ : Z ∈ centreAlg G) :
    Commute X Z :=
  commute_of_fixed hL hX fun k _ _ => (mem_centreAlg.mp hZ).2 k

/-! ### The decomposition of the Lie algebra -/

/-- The finite set of simple ideals. -/
def ideals (hL : LieFacts G) : Finset (Submodule ℝ (Mat n)) := hL.finite.toFinset

theorem mem_ideals {hL : LieFacts G} {W : Submodule ℝ (Mat n)} : W ∈ ideals hL ↔ IsSimpleIdeal G W := by
  simp [ideals]

theorem centreAlg_le : centreAlg G ≤ lieAlg G := inf_le_left

theorem centreAlg_stable (h : G) : ∀ X ∈ centreAlg G, Ad h X ∈ centreAlg G := fun X hX => by
  rw [(mem_centreAlg.mp hX).2 h]; exact hX

theorem lieAlg_stable (hL : LieFacts G) (h : G) : ∀ X ∈ lieAlg G, Ad h X ∈ lieAlg G := hL.ad_mem h

theorem orthProj_ideal_ideal (hL : LieFacts G) {W W' : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    (hW' : IsSimpleIdeal G W') (hne : W ≠ W') {X : Mat n} (hX : X ∈ W) : orthProj W' X = 0 :=
  orthProj_of_perp fun Y hY => hL.orth W W' hW hW' hne X hX Y hY

theorem orthProj_centre_ideal (hL : LieFacts G) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    {X : Mat n} (hX : X ∈ W) : orthProj (centreAlg G) X = 0 :=
  orthProj_of_perp fun Y hY => hL.orth_centre W hW X hX Y hY

theorem orthProj_ideal_centre (hL : LieFacts G) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    {X : Mat n} (hX : X ∈ centreAlg G) : orthProj W X = 0 :=
  orthProj_of_perp fun Y hY => by rw [ip_comm]; exact hL.orth_centre W hW Y hY X hX

/-- The projections to the centre and to the simple ideals add up to the identity on `𝔤`. -/
theorem decomposition (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) :
    orthProj (centreAlg G) X + ∑ W ∈ ideals hL, orthProj W X = X := by
  classical
  let T : Mat n →ₗ[ℝ] Mat n := orthProj (centreAlg G) + ∑ W ∈ ideals hL, orthProj W
  have hT : ∀ X, T X = orthProj (centreAlg G) X + ∑ W ∈ ideals hL, orthProj W X := fun X => by
    simp [T, LinearMap.sum_apply]
  have h1 : lieAlg G ≤ LinearMap.eqLocus T LinearMap.id := by
    rw [← hL.sup]
    refine sup_le (fun Y hY => ?_) (sSup_le fun W hW Y hY => ?_)
    · change T Y = Y
      rw [hT, orthProj_of_mem hY, Finset.sum_eq_zero fun W hW =>
        orthProj_ideal_centre hL (mem_ideals.mp hW) hY, add_zero]
    · change T Y = Y
      rw [hT, orthProj_centre_ideal hL hW hY, zero_add,
        Finset.sum_eq_single_of_mem W (mem_ideals.mpr hW) fun W' hW' hne =>
          orthProj_ideal_ideal hL hW (mem_ideals.mp hW') hne.symm hY, orthProj_of_mem hY]
  exact (hT X).symm.trans (h1 hX)

/-- A property linear in `X` can be checked on the centre and on the simple ideals. -/
theorem lieAlg_induction (hL : LieFacts G) (V : Submodule ℝ (Mat n)) (hc : centreAlg G ≤ V)
    (hW : ∀ W, IsSimpleIdeal G W → W ≤ V) : lieAlg G ≤ V := by
  rw [← hL.sup]
  exact sup_le hc (sSup_le hW)

/-- A simple ideal is not commutative. -/
theorem exists_bracket_ne (hL : LieFacts G) [ConnectedSpace G] {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) : ∃ X ∈ W, ∃ Y ∈ W, X * Y - Y * X ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hW.2.1 fun X hX => mem_centreAlg_of_commute hL (hW.1.1 hX) fun Y hY => ?_
  let V : Submodule ℝ (Mat n) := LinearMap.ker (LinearMap.mulRight ℝ X - LinearMap.mulLeft ℝ X)
  have h1 : lieAlg G ≤ V := by
    refine lieAlg_induction hL V (fun Z hZ => ?_) fun W' hW' Z hZ => ?_
    · have := (commute_centre hL (hW.1.1 hX) hZ).eq
      simp [V, this]
    · rcases eq_or_ne W' W with rfl | hne
      · have := hcon Z hZ X hX
        simpa [V] using this
      · have := hL.commute W' W hW' hW hne Z hZ X hX
        simp [V, this]
  have h2 := h1 hY
  change Y * X = X * Y
  simpa [V, sub_eq_zero] using h2

/-- An element of `G` acting on a simple ideal by a scalar acts trivially. -/
theorem Ad_eq_of_scalar (hL : LieFacts G) [ConnectedSpace G] {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) {k : G} {c : ℝ} (hc : ∀ X ∈ W, Ad k X = c • X) : ∀ X ∈ W, Ad k X = X := by
  obtain ⟨X, hX, Y, hY, hne⟩ := exists_bracket_ne hL hW
  have hmul : ∀ A B : Mat n, Ad k (A * B) = Ad k A * Ad k B := fun A B => by
    simp only [Ad_apply]
    calc _ = toMat k * A * 1 * B * star (toMat k) := by simp [mul_assoc]
      _ = _ := by rw [← star_mul_toMat k]; simp only [mul_assoc]
  have h1 : c • (X * Y - Y * X) = (c * c) • (X * Y - Y * X) := by
    rw [← hc _ (bracket_mem_of_stable hL hW.1.2 (hW.1.1 hX) hY), map_sub, hmul, hmul, hc X hX, hc Y hY]
    simp [smul_sub, smul_smul]
  have h2 : ip (Ad k X) (Ad k X) = ip X X := ip_Ad k X X
  have hX0 : X ≠ 0 := by rintro rfl; simp at hne
  have h3 : c * c = 1 := by
    rw [hc X hX, ip_smul_left, ip_smul_right, ← mul_assoc] at h2
    have h4 : ip X X ≠ 0 := fun h => hX0 (ip_self_eq_zero.mp h)
    exact mul_right_cancel₀ h4 (by rw [h2, one_mul])
  have h4 : c = 1 := by
    rw [h3, one_smul] at h1
    have h5 : (c - 1) • (X * Y - Y * X) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right hne)
  intro Z hZ
  rw [hc Z hZ, h4, one_smul]

/-! ### The centralizer test -/

theorem Rep.ev_mk (ρ : Rep g G) (w : FreeGroup (Gen g)) : ρ.ev (PresentedGroup.mk _ w) = ρ.hom w :=
  ρ.toSurfaceGroupHom_mk w

theorem Rep.exists_word (x : SurfaceGroup g) : ∃ w : FreeGroup (Gen g), PresentedGroup.mk _ w = x :=
  PresentedGroup.mk_surjective _ x

/-- A property of the values that is closed under products and inverses can be checked on generators. -/
theorem Rep.ev_mem (ρ : Rep g G) (K : Subgroup G) (h : ∀ s, ρ.val s ∈ K) (x : SurfaceGroup g) :
    ρ.ev x ∈ K := by
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  rw [Rep.ev_mk]
  induction w using FreeGroup.induction_on with
  | one => simp
  | of s => simpa using h s
  | inv_of s h => rw [map_inv]; exact inv_mem h
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

/-- A representation passing the centralizer test lies in the top stratum. -/
theorem mem_topStratum_of_centralizerTest (hL : LieFacts G) [ConnectedSpace G] {ρ : Rep g G}
    (hρ : CentralizerTest ρ) : CharSpace.mk ρ ∈ topStratum G := by
  refine ⟨ρ, rfl, fun h hh => ?_⟩
  have h1 : ∀ x, h * ρ.ev x = ρ.ev x * h := fun x => by
    have h2 := Rep.ev_mem ρ (Subgroup.centralizer {h}) (fun s => Subgroup.mem_centralizer_singleton_iff.mpr
      (hh s).symm) x
    exact (Subgroup.mem_centralizer_singleton_iff.mp h2).symm
  have h3 : lieAlg G ≤ LinearMap.ker (Ad h - 1) := by
    refine lieAlg_induction hL _ (fun X hX => ?_) fun W hW X hX => ?_
    · simp [(mem_centreAlg.mp hX).2 h]
    · have := hρ W hW h (fun x X _ => by rw [← Ad_mul, h1, Ad_mul]) X hX
      simp [this]
  have h4 : Subgroup.centralizer {h} = (⊤ : Subgroup G) := by
    refine eq_top_of_exp hL _ fun k X hX hk => Subgroup.mem_centralizer_singleton_iff.mpr ?_
    have h5 : Ad h X = X := by simpa [sub_eq_zero] using h3 hX
    have h6 : Commute (toMat h) X := by
      change toMat h * X = X * toMat h
      conv_rhs => rw [← h5]
      rw [Ad_apply, mul_assoc _ (star (toMat h)), star_mul_toMat, mul_one]
    have h7 : Commute (toMat h) (toMat k) := by
      rw [hk]; exact (mat_commute_exp h6.symm).symm
    exact Subtype.ext (Subtype.ext h7.eq.symm)
  rw [Subgroup.mem_center_iff]
  intro k
  have h5 : k ∈ Subgroup.centralizer {h} := h4 ▸ Subgroup.mem_top k
  exact Subgroup.mem_centralizer_singleton_iff.mp h5

/-- A representation passing the centralizer test has no invariant vector in a simple ideal. -/
theorem eq_zero_of_invariant (hL : LieFacts G) [ConnectedSpace G] {ρ : Rep g G} (hρ : CentralizerTest ρ)
    {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) {X : Mat n} (hX : X ∈ W)
    (h : ∀ x, Ad (ρ.ev x) X = X) : X = 0 := by
  have h1 : ∀ k : G, ∀ t : ℝ, toMat k = NormedSpace.exp (t • X) → ∀ Y ∈ W, Ad k Y = Y := by
    intro k t hk Y hY
    refine hρ W hW k (fun x Z _ => ?_) Y hY
    rw [← Ad_mul, ← Ad_mul]
    congr 1
    have h2 : Commute (toMat (ρ.ev x)) X := by
      change toMat (ρ.ev x) * X = X * toMat (ρ.ev x)
      conv_rhs => rw [← h x]
      rw [Ad_apply, mul_assoc _ (star (toMat _)), star_mul_toMat, mul_one]
    have h3 : Commute (toMat (ρ.ev x)) (toMat k) := by
      rw [hk]; exact (mat_commute_exp (h2.smul_right t).symm).symm
    have h4 : k * ρ.ev x = ρ.ev x * k := Subtype.ext (Subtype.ext h3.eq.symm)
    rw [h4]
  have h2 : ∀ Y ∈ W, Commute X Y := fun Y hY =>
    commute_of_fixed hL (hW.1.1 hX) fun k t hk => h1 k t hk Y hY
  have h3 : X ∈ centreAlg G := by
    refine mem_centreAlg_of_commute hL (hW.1.1 hX) fun Y hY => ?_
    let V : Submodule ℝ (Mat n) := LinearMap.ker (LinearMap.mulRight ℝ X - LinearMap.mulLeft ℝ X)
    have h1 : lieAlg G ≤ V := by
      refine lieAlg_induction hL V (fun Z hZ => ?_) fun W' hW' Z hZ => ?_
      · have := (commute_centre hL (hW.1.1 hX) hZ).eq
        simp [V, this]
      · rcases eq_or_ne W' W with rfl | hne
        · have := (h2 Z hZ).eq
          simp [V, this]
        · have := hL.commute W' W hW' hW hne Z hZ X hX
          simp [V, this]
    have h2 := h1 hY
    change Y * X = X * Y
    simpa [V, sub_eq_zero] using h2
  exact ip_self_eq_zero.mp (hL.orth_centre W hW X hX X h3)

end GoldmanDenseOrbits.Necessity
