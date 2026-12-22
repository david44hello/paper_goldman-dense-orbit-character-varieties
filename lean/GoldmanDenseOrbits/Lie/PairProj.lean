-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairPoly

/-!
# The projection to the fixed algebra is rational

For `h ∈ G` let `S = (1 - P) + (2 - Ad h - Ad h⁻¹) P`, where `P` is the projection to the Lie algebra. This is
a symmetric operator with kernel `fixAlg h`. If `r` is the rank, the coefficient `δ` of `z ^ r` in the
characteristic polynomial of `S` is not zero exactly at regular elements, and there
`c_r + c_{r+1} S + c_{r+2} S² + ⋯ = δ · P_h`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The inner product and symmetric operators -/

theorem ip_add_right (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := (ipForm n X).map_add Y Z
theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y := (ipForm n X).map_smul r Y
theorem ip_sub_right (X Y Z : Mat n) : ip X (Y - Z) = ip X Y - ip X Z := (ipForm n X).map_sub Y Z
theorem ip_neg_right (X Y : Mat n) : ip X (-Y) = - ip X Y := (ipForm n X).map_neg Y
theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by
  rw [ip_comm, ip_sub_right, ip_comm Z, ip_comm Z]
theorem ip_neg_left (X Y : Mat n) : ip (-X) Y = - ip X Y := by rw [ip_comm, ip_neg_right, ip_comm]
@[simp] theorem ip_zero_right (X : Mat n) : ip X 0 = 0 := (ipForm n X).map_zero
@[simp] theorem ip_zero_left (X : Mat n) : ip 0 X = 0 := by rw [ip_comm, ip_zero_right]
theorem ip_sum_right {ι : Type*} (s : Finset ι) (X : Mat n) (Y : ι → Mat n) :
    ip X (∑ i ∈ s, Y i) = ∑ i ∈ s, ip X (Y i) := map_sum (ipForm n X) Y s
theorem ip_sum_left {ι : Type*} (s : Finset ι) (X : Mat n) (Y : ι → Mat n) :
    ip (∑ i ∈ s, Y i) X = ∑ i ∈ s, ip (Y i) X := by
  rw [ip_comm, ip_sum_right]; exact Finset.sum_congr rfl fun i _ => ip_comm _ _

/-- A matrix orthogonal to everything is zero. -/
theorem eq_of_ip {X Y : Mat n} (h : ∀ Z, ip X Z = ip Y Z) : X = Y := by
  rw [← sub_eq_zero, ← ip_self_eq_zero, ip_sub_left, h, sub_self]

/-- Symmetric operators for the inner product. -/
def IsSymOp (D : Op n) : Prop := ∀ X Y, ip (D X) Y = ip X (D Y)

theorem orthProj_unique {W : Submodule ℝ (Mat n)} {X Z : Mat n} (hZ : Z ∈ W)
    (h : ∀ Y ∈ W, ip (X - Z) Y = 0) : orthProj W X = Z := by
  have h1 : orthProj W X - Z ∈ W := W.sub_mem (orthProj_mem W X) hZ
  rw [← sub_eq_zero, ← ip_self_eq_zero]
  have h2 : orthProj W X - Z = (X - Z) - (X - orthProj W X) := by abel
  calc ip (orthProj W X - Z) (orthProj W X - Z)
      = ip ((X - Z) - (X - orthProj W X)) (orthProj W X - Z) := by rw [← h2]
    _ = 0 := by rw [ip_sub_left, h _ h1, ip_sub_orthProj W X h1, sub_zero]

theorem orthProj_of_mem {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : orthProj W X = X :=
  orthProj_unique hX fun Y _ => by simp

theorem orthProj_of_orth {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : ∀ Y ∈ W, ip X Y = 0) :
    orthProj W X = 0 := orthProj_unique W.zero_mem fun Y hY => by simpa using hX Y hY

theorem ip_orthProj_left (W : Submodule ℝ (Mat n)) (X : Mat n) {Y : Mat n} (hY : Y ∈ W) :
    ip (orthProj W X) Y = ip X Y := by
  have h := ip_sub_orthProj W X hY
  rw [ip_sub_left] at h
  linarith

theorem isSymOp_orthProj (W : Submodule ℝ (Mat n)) : IsSymOp (orthProj W) := fun X Y => by
  rw [ip_comm, ← ip_orthProj_left W Y (orthProj_mem W X), ip_comm, ip_orthProj_left W X (orthProj_mem W Y)]

theorem orthProj_eq_zero_iff {W : Submodule ℝ (Mat n)} {X : Mat n} :
    orthProj W X = 0 ↔ ∀ Y ∈ W, ip X Y = 0 :=
  ⟨fun h Y hY => by rw [← ip_orthProj_left W X hY, h, ip_zero_left], orthProj_of_orth⟩

theorem IsSymOp.pow_apply_eq_zero {S : Op n} (hS : IsSymOp S) {k : ℕ} {X : Mat n} (h : (S ^ k) X = 0) :
    k = 0 ∨ S X = 0 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rcases k with _ | k
    · simpa using h
    · have h1 : (S ^ (k + 1)) X = 0 := by
        rw [← ip_self_eq_zero]
        have h2 : (S ^ (k + 1)) X = S ((S ^ k) X) := by rw [pow_succ']; rfl
        calc ip ((S ^ (k + 1)) X) ((S ^ (k + 1)) X) = ip ((S ^ (k + 1)) X) (S ((S ^ k) X)) := by rw [← h2]
          _ = ip ((S ^ (k + 1 + 1)) X) ((S ^ k) X) := by rw [← hS, pow_succ' S (k + 1)]; rfl
          _ = 0 := by rw [h, ip_zero_left]
      exact (ih h1).resolve_left (Nat.succ_ne_zero k)

/-! ### The projection to the kernel of a symmetric operator -/

section Charpoly

/-- The coefficient of `z ^ k` in the characteristic polynomial. -/
def cf (S : Op n) (k : ℕ) : ℝ := S.charpoly.coeff k

/-- The tail `c_{r+1} + c_{r+2} S + ⋯` of the characteristic polynomial. -/
def tailOp (S : Op n) (r : ℕ) : Op n :=
  ∑ i ∈ Finset.range (Module.finrank ℝ (Mat n)), cf S (r + i + 1) • S ^ i

variable {S : Op n} {r : ℕ}

theorem natTrailingDegree_eq (hS : IsSymOp S) :
    S.charpoly.natTrailingDegree = Module.finrank ℝ (LinearMap.ker S) := by
  suffices h : S.maxGenEigenspace 0 = LinearMap.ker S by
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, h]
  ext X
  rw [Module.End.mem_maxGenEigenspace, LinearMap.mem_ker]
  constructor
  · rintro ⟨k, hk⟩
    rw [zero_smul, sub_zero] at hk
    rcases hS.pow_apply_eq_zero hk with rfl | h
    · simp only [pow_zero, Module.End.one_apply] at hk
      rw [hk, map_zero]
    · exact h
  · intro h
    exact ⟨1, by simpa using h⟩

theorem cf_ne_zero (hS : IsSymOp S) (hr : Module.finrank ℝ (LinearMap.ker S) = r) : cf S r ≠ 0 := by
  rw [← hr, ← natTrailingDegree_eq hS]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr S.charpoly_monic.ne_zero

theorem finrank_ker_le (hS : IsSymOp S) (hr : cf S r ≠ 0) : Module.finrank ℝ (LinearMap.ker S) ≤ r := by
  rw [← natTrailingDegree_eq hS]
  exact Polynomial.natTrailingDegree_le_of_ne_zero hr

theorem commute_tailOp (S : Op n) (r : ℕ) {T : Op n} (h : Commute T S) : Commute T (tailOp S r) :=
  Commute.sum_right _ _ _ fun _ _ => (h.pow_right _).smul_right _

/-- `c_r + c_{r+1} S + ⋯` is `c_r` times the projection to the kernel of `S`. -/
theorem tail_projection (hS : IsSymOp S) (hr : Module.finrank ℝ (LinearMap.ker S) = r) :
    cf S r • (1 : Op n) + S * tailOp S r = cf S r • orthProj (LinearMap.ker S) := by
  set d := Module.finrank ℝ (Mat n) with hd
  set N : Op n := cf S r • (1 : Op n) + S * tailOp S r with hN
  have h1 : N = ∑ i ∈ Finset.range (d + 1), cf S (r + i) • S ^ i := by
    rw [Finset.sum_range_succ', hN, tailOp, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ', add_assoc]
  have h2 : S ^ r * N = 0 := by
    have h3 : Polynomial.aeval S S.charpoly = 0 := LinearMap.aeval_self_charpoly S
    rw [Polynomial.aeval_eq_sum_range' (n := r + (d + 1))
      (by rw [LinearMap.charpoly_natDegree]; omega), Finset.sum_range_add] at h3
    have h4 : ∑ i ∈ Finset.range r, S.charpoly.coeff i • S ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree, zero_smul]
      rw [natTrailingDegree_eq hS, hr]
      exact Finset.mem_range.mp hi
    rw [h4, zero_add] at h3
    rw [h1, Finset.mul_sum, ← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_add]; rfl
  have h5 : ∀ X, S (N X) = 0 := fun X => by
    rcases hS.pow_apply_eq_zero (X := N X) (LinearMap.congr_fun h2 X) with h | h
    · have h6 : N X = 0 := by
        rw [h, pow_zero, one_mul] at h2
        rw [h2]; rfl
      rw [h6, map_zero]
    · exact h
  have hpow : ∀ i, IsSymOp (S ^ i) := fun i => by
    induction i with
    | zero => intro X Y; simp
    | succ i ih => intro X Y; rw [pow_succ', Module.End.mul_apply, hS, ih, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']
  have hsym : IsSymOp N := fun X Y => by
    rw [h1]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ip_sum_left, ip_sum_right, ip_smul_left,
      ip_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [hpow i]
  have h6 : ∀ Y ∈ LinearMap.ker S, N Y = cf S r • Y := fun Y hY => by
    have h7 : S * tailOp S r = tailOp S r * S := (commute_tailOp S r (Commute.refl S)).eq
    rw [hN, h7, LinearMap.add_apply, Module.End.mul_apply, LinearMap.mem_ker.mp hY, map_zero, add_zero]
    rfl
  have h8 := cf_ne_zero hS hr
  refine LinearMap.ext fun X => ?_
  have h9 : orthProj (LinearMap.ker S) X = (cf S r)⁻¹ • N X := by
    refine orthProj_unique (Submodule.smul_mem _ _ (h5 X)) fun Y hY => ?_
    rw [ip_sub_left, ip_smul_left, hsym, h6 Y hY, ip_smul_right, ← mul_assoc, inv_mul_cancel₀ h8, one_mul,
      sub_self]
  rw [LinearMap.smul_apply, h9, smul_smul, mul_inv_cancel₀ h8, one_smul]

end Charpoly

/-! ### The symmetric operator of a group element -/

/-- The projection to the Lie algebra. -/
def prG (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Op n := orthProj (lieAlg G)

/-- The projection to the fixed algebra. -/
def prF (h : G) : Op n := orthProj (fixAlg h)

theorem Ad_symm (h : G) (X Y : Mat n) : ip (Ad h X) Y = ip X (Ad h⁻¹ Y) := by
  rw [← ip_Ad h⁻¹, ← Ad_mul, inv_mul_cancel, Ad_one]

@[simp] theorem Ad_inv_Ad (h : G) (X : Mat n) : Ad h⁻¹ (Ad h X) = X := by
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

@[simp] theorem Ad_Ad_inv (h : G) (X : Mat n) : Ad h (Ad h⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

/-- The projection to a stable subspace commutes with the adjoint action. -/
theorem orthProj_Ad {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (h : G) (X : Mat n) :
    orthProj W (Ad h X) = Ad h (orthProj W X) :=
  orthProj_unique (hW h _ (orthProj_mem W X)) fun Y hY => by
    rw [← map_sub, Ad_symm]
    exact ip_sub_orthProj W X (hW h⁻¹ Y hY)

/-- The symmetric operator whose kernel is the fixed algebra. -/
def symOp (h : G) : Op n := (1 - prG G) + ((2 : ℝ) • (1 : Op n) - Ad h - Ad h⁻¹) * prG G

/-- The rank: the smallest dimension of a fixed algebra. -/
def rk (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : ℕ := ⨅ k : G, Module.finrank ℝ (fixAlg k)

theorem rk_le (h : G) : rk G ≤ Module.finrank ℝ (fixAlg h) := ciInf_le (OrderBot.bddBelow _) h

theorem isRegularElt_iff {h : G} : IsRegularElt h ↔ Module.finrank ℝ (fixAlg h) = rk G :=
  ⟨fun hh => le_antisymm (le_ciInf hh) (rk_le h), fun hh k => hh ▸ rk_le k⟩

/-- The denominator of the projection to the fixed algebra. -/
def dlt (h : G) : ℝ := cf (symOp h) (rk G)

/-- The numerator of the projection to the fixed algebra. -/
def num (h : G) : Op n := dlt h • (1 : Op n) + symOp h * tailOp (symOp h) (rk G)

theorem mem_fixAlg {h : G} {X : Mat n} : X ∈ fixAlg h ↔ X ∈ lieAlg G ∧ Ad h X = X := by
  rw [fixAlg, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

section Facts

variable (hL : LieFacts G)
include hL

theorem prG_Ad (h : G) (X : Mat n) : prG G (Ad h X) = Ad h (prG G X) := orthProj_Ad hL.ad_mem h X

theorem isSymOp_symOp (h : G) : IsSymOp (symOp h) := fun X Y => by
  have h1 : ∀ X, symOp h X = X - prG G X + ((2 : ℝ) • prG G X - Ad h (prG G X) - Ad h⁻¹ (prG G X)) :=
    fun X => rfl
  rw [h1, h1]
  simp only [ip_add_left, ip_sub_left, ip_smul_left, ip_add_right, ip_sub_right, ip_smul_right]
  have h2 : ∀ X Y, ip (prG G X) Y = ip X (prG G Y) := isSymOp_orthProj (lieAlg G)
  rw [Ad_symm h, Ad_symm h⁻¹, inv_inv, ← prG_Ad hL, ← prG_Ad hL]
  simp only [h2]
  ring

omit hL in
theorem symOp_apply_of_mem (h : G) {X : Mat n} (hX : X ∈ lieAlg G) :
    symOp h X = (2 : ℝ) • X - Ad h X - Ad h⁻¹ X := by
  have h1 : symOp h X = X - prG G X + ((2 : ℝ) • prG G X - Ad h (prG G X) - Ad h⁻¹ (prG G X)) := rfl
  rw [h1, show prG G X = X from orthProj_of_mem hX, sub_self, zero_add]

theorem ker_symOp (h : G) : LinearMap.ker (symOp h) = fixAlg h := by
  ext X
  rw [LinearMap.mem_ker, mem_fixAlg]
  constructor
  · intro hX
    have h1 : symOp h X = X - prG G X + ((2 : ℝ) • prG G X - Ad h (prG G X) - Ad h⁻¹ (prG G X)) := rfl
    have h2 : (2 : ℝ) • prG G X - Ad h (prG G X) - Ad h⁻¹ (prG G X) ∈ lieAlg G :=
      Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (orthProj_mem _ _))
        (hL.ad_mem _ _ (orthProj_mem _ _))) (hL.ad_mem _ _ (orthProj_mem _ _))
    have h3 : prG G (symOp h X) = (2 : ℝ) • prG G X - Ad h (prG G X) - Ad h⁻¹ (prG G X) := by
      refine orthProj_unique h2 fun Y hY => ?_
      rw [h1, add_sub_cancel_right]
      exact ip_sub_orthProj _ _ hY
    rw [hX, map_zero] at h3
    have h4 : X = prG G X := by
      rw [h1, ← h3, add_zero, sub_eq_zero] at hX
      exact hX
    have h5 : X ∈ lieAlg G := h4 ▸ orthProj_mem _ _
    refine ⟨h5, ?_⟩
    rw [← h4] at h3
    rw [← sub_eq_zero, ← ip_self_eq_zero]
    have h6 : ip X ((2 : ℝ) • X - Ad h X - Ad h⁻¹ X) = 0 := by rw [← h3, ip_zero_right]
    simp only [ip_sub_right, ip_smul_right] at h6
    simp only [ip_sub_left, ip_sub_right, ip_Ad]
    rw [← Ad_symm h] at h6
    rw [ip_comm X (Ad h X)] at h6 ⊢
    linarith
  · rintro ⟨hX, h1⟩
    have h2 : Ad h⁻¹ X = X := by conv_lhs => rw [← h1, Ad_inv_Ad]
    rw [symOp_apply_of_mem h hX, h1, h2, two_smul]
    abel

theorem finrank_ker_symOp {h : G} (hh : IsRegularElt h) :
    Module.finrank ℝ (LinearMap.ker (symOp h)) = rk G := by
  rw [ker_symOp hL]; exact isRegularElt_iff.mp hh

theorem dlt_ne_zero {h : G} (hh : IsRegularElt h) : dlt h ≠ 0 :=
  cf_ne_zero (isSymOp_symOp hL h) (finrank_ker_symOp hL hh)

theorem isRegularElt_of_dlt {h : G} (hh : dlt h ≠ 0) : IsRegularElt h := by
  refine isRegularElt_iff.mpr (le_antisymm ?_ (rk_le h))
  rw [← ker_symOp hL]
  exact finrank_ker_le (isSymOp_symOp hL h) hh

/-- The projection to the fixed algebra of a regular element. -/
theorem num_eq {h : G} (hh : IsRegularElt h) : num h = dlt h • prF h := by
  rw [num, dlt, tail_projection (isSymOp_symOp hL h) (finrank_ker_symOp hL hh), ker_symOp hL, prF]

theorem commute_prG_Ad (h : G) : Commute (Ad h) (prG G) := LinearMap.ext fun X => (prG_Ad hL h X).symm

omit hL in
theorem commute_Ad_inv (h : G) : Commute (Ad h) (Ad h⁻¹) := LinearMap.ext fun X => by
  rw [Module.End.mul_apply, Module.End.mul_apply, Ad_Ad_inv, Ad_inv_Ad]

theorem commute_Ad_symOp (h : G) : Commute (Ad h) (symOp h) :=
  ((Commute.one_right _).sub_right (commute_prG_Ad hL h)).add_right
    (((((Commute.one_right _).smul_right _).sub_right (Commute.refl _)).sub_right
      (commute_Ad_inv h)).mul_right (commute_prG_Ad hL h))

/-- The inverse of `Ad h - 1` off the fixed algebra. -/
def grn (h : G) : Op n := - (tailOp (symOp h) (rk G) * (Ad h⁻¹ - 1))

omit hL in
theorem grn_def (h : G) : grn h = - (tailOp (symOp h) (rk G) * (Ad h⁻¹ - 1)) := rfl

/-- `Ad h - 1` and `grn h` are inverse to each other up to `dlt h`, off the fixed algebra. -/
theorem grn_apply {h : G} (hh : IsRegularElt h) {X : Mat n} (hX : X ∈ lieAlg G) :
    grn h (Ad h X - X) = dlt h • (X - prF h X) := by
  have h1 : (Ad h⁻¹ - 1 : Op n) (Ad h X - X) = symOp h X := by
    rw [symOp_apply_of_mem h hX, LinearMap.sub_apply, map_sub, Ad_inv_Ad, Module.End.one_apply, two_smul]
    abel
  have h2 : symOp h * tailOp (symOp h) (rk G) = tailOp (symOp h) (rk G) * symOp h :=
    (commute_tailOp _ _ (Commute.refl _)).eq
  have h3 := LinearMap.congr_fun (num_eq hL hh) X
  rw [num, h2] at h3
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply] at h3
  rw [grn_def, LinearMap.neg_apply, Module.End.mul_apply, h1, smul_sub, ← h3]
  abel

theorem commute_grn (h : G) : Commute (Ad h) (grn h) :=
  ((commute_tailOp _ _ (commute_Ad_symOp hL h)).mul_right
    ((commute_Ad_inv h).sub_right (Commute.one_right _))).neg_right

theorem grn_apply' {h : G} (hh : IsRegularElt h) {X : Mat n} (hX : X ∈ lieAlg G) :
    Ad h (grn h X) - grn h X = dlt h • (X - prF h X) := by
  have h1 : Ad h (grn h X) = grn h (Ad h X) := LinearMap.congr_fun (commute_grn hL h).eq X
  rw [h1, ← map_sub, grn_apply hL hh hX]

theorem symOp_mem (h : G) {X : Mat n} (hX : X ∈ lieAlg G) : symOp h X ∈ lieAlg G := by
  rw [symOp_apply_of_mem h hX]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hX) (hL.ad_mem _ _ hX))
    (hL.ad_mem _ _ hX)

theorem grn_mem (h : G) {X : Mat n} (hX : X ∈ lieAlg G) : grn h X ∈ lieAlg G := by
  rw [grn_def, LinearMap.neg_apply, Module.End.mul_apply, tailOp, LinearMap.sum_apply]
  have h1 : (Ad h⁻¹ - 1 : Op n) X ∈ lieAlg G := Submodule.sub_mem _ (hL.ad_mem _ _ hX) hX
  have h2 : ∀ i : ℕ, (symOp h ^ i) ((Ad h⁻¹ - 1 : Op n) X) ∈ lieAlg G := fun i => by
    induction i with
    | zero => simpa using h1
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact symOp_mem hL h ih
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h2 i))

/-! ### Conjugation -/

omit hL in
/-- The adjoint action as an equivalence. -/
def AdE (g : G) : Mat n ≃ₗ[ℝ] Mat n :=
  LinearEquiv.ofLinearMap (Ad g) (Ad g⁻¹) (LinearMap.ext fun X => Ad_Ad_inv g X)
    (LinearMap.ext fun X => Ad_inv_Ad g X)

omit hL in
/-- Conjugation of operators by the adjoint action. -/
def cj (g : G) : Op n ≃ₐ[ℝ] Op n := (AdE g).conjAlgEquiv ℝ

omit hL in
theorem cj_apply (g : G) (F : Op n) (X : Mat n) : cj g F X = Ad g (F (Ad g⁻¹ X)) := rfl

theorem symOp_conj (g h : G) : symOp (g * h * g⁻¹) = cj g (symOp h) := by
  refine LinearMap.ext fun X => ?_
  have h1 : ∀ (k : G) X, symOp k X =
    X - prG G X + ((2 : ℝ) • prG G X - Ad k (prG G X) - Ad k⁻¹ (prG G X)) := fun k X => rfl
  rw [cj_apply, h1, h1, prG_Ad hL]
  simp only [map_add, map_sub, map_smul, Ad_Ad_inv, mul_inv_rev, inv_inv, Ad_mul]

omit hL in
theorem charpoly_cj (g : G) (F : Op n) : (cj g F).charpoly = F.charpoly := (AdE g).charpoly_conj F

omit hL in
theorem trace_cj (g : G) (F : Op n) : LinearMap.trace ℝ (Mat n) (cj g F) = LinearMap.trace ℝ (Mat n) F :=
  LinearMap.trace_conj' F (AdE g)

omit hL in
theorem det_cj (g : G) (F : Op n) : LinearMap.det (cj g F) = LinearMap.det F :=
  LinearMap.det_conj F (AdE g)

theorem dlt_conj (g h : G) : dlt (g * h * g⁻¹) = dlt h := by
  rw [dlt, dlt, cf, cf, symOp_conj hL, charpoly_cj]

theorem num_conj (g h : G) : num (g * h * g⁻¹) = cj g (num h) := by
  rw [num, num, dlt_conj hL, map_add, map_smul, map_one, map_mul, ← symOp_conj hL]
  congr 2
  rw [tailOp, tailOp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_pow, ← symOp_conj hL, cf, cf, symOp_conj hL, charpoly_cj]

end Facts

/-! ### Polynomial dependence -/

section Poly

variable {w : G → G → G} (hw : PolyG w)
include hw

theorem PolyOp.symOp : PolyOp fun A B => symOp (w A B) :=
  ((PolyOp.const 1).sub (.const _)).add
    ((((PolyOp.const _).sub (.ad hw)).sub (.ad hw.inv)).mul (.const _))

theorem PolyFun.dlt : PolyFun fun A B => dlt (w A B) := (PolyOp.symOp hw).charpoly_coeff _

theorem PolyOp.tailOp : PolyOp fun A B => tailOp (PairPos.symOp (w A B)) (rk G) :=
  .sum _ fun i => .smul ((PolyOp.symOp hw).charpoly_coeff _) ((PolyOp.symOp hw).pow i)

theorem PolyOp.num : PolyOp fun A B => num (w A B) :=
  (PolyOp.smul (.dlt hw) (.const 1)).add ((PolyOp.symOp hw).mul (.tailOp hw))

theorem PolyOp.grn : PolyOp fun A B => grn (w A B) :=
  ((PolyOp.tailOp hw).mul ((PolyOp.ad hw.inv).sub (.const 1))).neg

end Poly

theorem PolyOp.tendsto {F : G → Op n} (hF : PolyOp fun A _ => F A) {β : Type*} {l : Filter β} {h : β → G}
    {h₀ : G} (hh : Tendsto h l (𝓝 h₀)) : TendstoOp (fun s => F (h s)) l (F h₀) := fun X =>
  (((hF X).continuous.tendsto (h₀, h₀)).comp (hh.prodMk_nhds hh))

theorem PolyFun.tendsto {f : G → ℝ} (hf : PolyFun fun A _ => f A) {β : Type*} {l : Filter β} {h : β → G}
    {h₀ : G} (hh : Tendsto h l (𝓝 h₀)) : Tendsto (fun s => f (h s)) l (𝓝 (f h₀)) :=
  (hf.continuous.tendsto (h₀, h₀)).comp (hh.prodMk_nhds hh)

end GoldmanDenseOrbits.PairPos
