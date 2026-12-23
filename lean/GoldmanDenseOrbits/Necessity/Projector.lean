-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Regular
public import GoldmanDenseOrbits.Necessity.Lie

/-!
# The projection to the fixed Lie space as a rational function

For `h` in `G` let `lapl h` be the symmetric operator on matrices that is `2 - Ad h - Ad h⁻¹` on `𝔤` and
the identity on its orthogonal complement. Its kernel is the fixed Lie space of `h`. The coefficient
`regCoeff h` of its characteristic polynomial in degree `rank G` vanishes exactly when `h` is not regular,
and `regCoeff h` times the projection to the fixed Lie space is a polynomial `regProj h` in the entries.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Characteristic polynomials with coefficients in an algebra -/

/-- The coefficients of the characteristic polynomial. -/
theorem charpoly_coeff_mem {X V : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {L : X → Module.End ℝ V} (hL : L ∈ vf 𝒜 (Module.End ℝ V)) (i : ℕ) :
    (fun x => (L x).charpoly.coeff i) ∈ 𝒜 := by
  let b := Module.finBasis ℝ V
  have h1 : ∀ a c, (fun x => LinearMap.toMatrix b b (L x) a c) ∈ 𝒜 := fun a c => by
    have h2 := vf_dual hL (b.coord a ∘ₗ LinearMap.applyₗ (b c))
    convert h2 using 2 with x
    simp [LinearMap.toMatrix_apply]
  let M : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) 𝒜 := fun a c => ⟨_, h1 a c⟩
  let ev : X → 𝒜 →+* ℝ := fun x => (Pi.evalRingHom (fun _ => ℝ) x).comp 𝒜.val.toRingHom
  have h2 : (fun x => (L x).charpoly.coeff i) = ((M.charpoly.coeff i : 𝒜) : X → ℝ) := by
    ext x
    have h3 : LinearMap.toMatrix b b (L x) = M.map (ev x) := by ext a c; rfl
    rw [← LinearMap.charpoly_toMatrix (L x) b, h3, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  rw [h2]
  exact (M.charpoly.coeff i).2

/-! ### Symmetric operators -/

/-- The part of the characteristic polynomial above degree `r`, evaluated at the operator. -/
def upperPart (r : ℕ) (L : Module.End ℝ (Mat n)) : Module.End ℝ (Mat n) :=
  ∑ i ∈ Finset.range (finrank ℝ (Mat n) + 1), L.charpoly.coeff (r + i) • L ^ i

section Symmetric

variable {L : Module.End ℝ (Mat n)} (hL : ∀ X Y, ip (L X) Y = ip X (L Y))
include hL

theorem symm_pow (k : ℕ) (X Y : Mat n) : ip ((L ^ k) X) Y = ip X ((L ^ k) Y) := by
  induction k generalizing X Y with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hL, ← Module.End.mul_apply, ← pow_succ', pow_succ]

theorem ker_pow_of_symm {k : ℕ} {X : Mat n} (h : (L ^ (k + 1)) X = 0) : L X = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih ?_
    rw [← ip_self_eq_zero, symm_pow hL, ← Module.End.mul_apply, ← pow_add,
      show k + 1 + (k + 1) = k + (k + 1 + 1) by ring, pow_add, Module.End.mul_apply, h]
    simp

theorem rootMultiplicity_eq : L.charpoly.rootMultiplicity 0 = finrank ℝ (LinearMap.ker L) := by
  have h1 : Module.End.maxGenEigenspace L 0 = LinearMap.ker L := by
    ext X
    rw [Module.End.mem_maxGenEigenspace, LinearMap.mem_ker]
    constructor
    · rintro ⟨k, hk⟩
      rw [zero_smul, sub_zero] at hk
      cases k with
      | zero => have : X = 0 := by simpa using hk
                simp [this]
      | succ k => exact ker_pow_of_symm hL hk
    · intro h
      exact ⟨1, by simpa using h⟩
  rw [← LinearMap.finrank_maxGenEigenspace_eq, h1]

theorem coeff_eq_zero_of_lt {i : ℕ} (hi : i < finrank ℝ (LinearMap.ker L)) : L.charpoly.coeff i = 0 := by
  rw [← rootMultiplicity_eq hL] at hi
  have h1 := Polynomial.pow_rootMultiplicity_dvd L.charpoly 0
  rw [Polynomial.C_0, sub_zero, Polynomial.X_pow_dvd_iff] at h1
  exact h1 i hi

/-- The coefficient in degree `r` detects whether the kernel has dimension `r`. -/
theorem coeff_ne_zero_iff {r : ℕ} (hr : r ≤ finrank ℝ (LinearMap.ker L)) :
    L.charpoly.coeff r ≠ 0 ↔ finrank ℝ (LinearMap.ker L) = r := by
  constructor
  · intro h
    by_contra hne
    exact h (coeff_eq_zero_of_lt hL (lt_of_le_of_ne hr (Ne.symm hne)))
  · intro h h0
    have h1 : Polynomial.X ^ (r + 1) ∣ L.charpoly := by
      rw [Polynomial.X_pow_dvd_iff]
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h2 | rfl
      · exact coeff_eq_zero_of_lt hL (h ▸ h2)
      · exact h0
    have h2 := (Polynomial.le_rootMultiplicity_iff (LinearMap.charpoly_monic L).ne_zero
      (a := (0 : ℝ)) (n := r + 1)).mpr (by simpa using h1)
    rw [rootMultiplicity_eq hL, h] at h2
    omega

theorem upperPart_symm (r : ℕ) (X Y : Mat n) : ip (upperPart r L X) Y = ip X (upperPart r L Y) := by
  have h1 : ∀ (s : Finset ℕ) (c : ℕ → ℝ), ip ((∑ i ∈ s, c i • L ^ i : Module.End ℝ (Mat n)) X) Y =
      ip X ((∑ i ∈ s, c i • L ^ i : Module.End ℝ (Mat n)) Y) := by
    classical
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, LinearMap.add_apply, LinearMap.add_apply, ip_add_left, ip_add_right, ih,
        LinearMap.smul_apply, LinearMap.smul_apply, ip_smul_left, ip_smul_right, symm_pow hL]
  exact h1 _ _

omit hL in
theorem upperPart_ker (r : ℕ) {X : Mat n} (hX : L X = 0) : upperPart r L X = L.charpoly.coeff r • X := by
  rw [upperPart, LinearMap.sum_apply, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [pow_succ, hX]

theorem mul_upperPart {r : ℕ} (hr : r ≤ finrank ℝ (LinearMap.ker L)) (X : Mat n) :
    L (upperPart r L X) = 0 := by
  have h1 : L ^ r * upperPart r L = 0 := by
    have h2 := LinearMap.aeval_self_charpoly L
    rw [Polynomial.aeval_eq_sum_range' (n := r + (finrank ℝ (Mat n) + 1))
      (by rw [LinearMap.charpoly_natDegree]; omega), Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [coeff_eq_zero_of_lt hL (lt_of_lt_of_le (Finset.mem_range.mp hi) hr), zero_smul], zero_add] at h2
    rw [← h2, upperPart, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, pow_add]
  have h2 : (L ^ r) (upperPart r L X) = 0 := by rw [← Module.End.mul_apply, h1]; rfl
  cases r with
  | zero => have h3 : upperPart 0 L X = 0 := by simpa using h2
            rw [h3, map_zero]
  | succ r => exact ker_pow_of_symm hL h2

/-- The operator is a multiple of the projection to the kernel. -/
theorem upperPart_eq {r : ℕ} (hr : r ≤ finrank ℝ (LinearMap.ker L)) (X : Mat n) :
    upperPart r L X = L.charpoly.coeff r • orthProj (LinearMap.ker L) X := by
  have h1 : orthProj (LinearMap.ker L) (upperPart r L X) = upperPart r L X :=
    orthProj_of_mem (LinearMap.mem_ker.mpr (mul_upperPart hL hr X))
  rw [← h1]
  refine orthProj_unique (Submodule.smul_mem _ _ (orthProj_mem _ _)) fun Y hY => ?_
  rw [ip_sub_left, upperPart_symm hL, upperPart_ker r (LinearMap.mem_ker.mp hY), ip_smul_right,
    ip_smul_left, ip_orthProj_left _ _ hY, sub_self]

end Symmetric

/-! ### The operator of a group element -/

/-- The operator `2 - Ad h - Ad h⁻¹` on `𝔤`, extended by the identity on the complement. -/
def lapl (h : G) : Module.End ℝ (Mat n) :=
  orthProj (lieAlg G) * ((2 : ℝ) • 1 - Ad h - Ad h⁻¹) * orthProj (lieAlg G) + (1 - orthProj (lieAlg G))

theorem lapl_apply (h : G) (X : Mat n) : lapl h X =
    orthProj (lieAlg G) ((2 : ℝ) • orthProj (lieAlg G) X - Ad h (orthProj (lieAlg G) X) -
      Ad h⁻¹ (orthProj (lieAlg G) X)) + (X - orthProj (lieAlg G) X) := rfl

theorem lapl_symm (h : G) (X Y : Mat n) : ip (lapl h X) Y = ip X (lapl h Y) := by
  have h1 : ∀ A B : Mat n, ip (Ad h⁻¹ A) B = ip A (Ad h B) := fun A B => by
    rw [ip_Ad_left, inv_inv]
  have h2 : ∀ A B C : Mat n, ip A (B - C) = ip A B - ip A C := fun A B C => by
    rw [ip_comm, ip_sub_left, ip_comm B, ip_comm C]
  simp only [lapl_apply, ip_add_left, ip_add_right, ip_orthProj_comm, ip_sub_left, h2, ip_smul_left,
    ip_smul_right, map_sub, map_smul, h1, ip_Ad_left]
  simp only [← ip_orthProj_comm (lieAlg G) X]
  simp only [ip_orthProj_comm]
  ring

theorem ker_lapl (h : G) : LinearMap.ker (lapl h) = fixAlg h := by
  ext X
  rw [LinearMap.mem_ker, mem_fixAlg]
  constructor
  · intro hX
    set Y := orthProj (lieAlg G) X with hY
    have hYm : Y ∈ lieAlg G := orthProj_mem _ _
    have h1 : ip (lapl h X) X = ip (Ad h Y - Y) (Ad h Y - Y) + ip (X - Y) (X - Y) := by
      have h2 : ∀ A B C : Mat n, ip A (B - C) = ip A B - ip A C := fun A B C => by
        rw [ip_comm, ip_sub_left, ip_comm B, ip_comm C]
      have h3 : ip (X - Y) Y = 0 := ip_sub_orthProj _ _ hYm
      have h4 : ip (X - Y) X = ip (X - Y) (X - Y) := by rw [h2 (X - Y) X Y, h3, sub_zero]
      have h5 : ip (Ad h⁻¹ Y) Y = ip (Ad h Y) Y := by rw [ip_Ad_left, inv_inv, ip_comm]
      have h6 : ip (Ad h Y - Y) (Ad h Y - Y) = 2 * ip Y Y - 2 * ip (Ad h Y) Y := by
        rw [h2, ip_sub_left, ip_sub_left, ip_Ad, ip_comm Y (Ad h Y)]; ring
      rw [lapl_apply, ← hY, ip_add_left, h4, ip_orthProj_comm, ← hY, ip_sub_left, ip_sub_left, ip_smul_left,
        h5, h6]
      ring
    rw [hX, ip_zero_left] at h1
    have h2 := ip_self_nonneg (Ad h Y - Y)
    have h3 := ip_self_nonneg (X - Y)
    have h4 : X - Y = 0 := ip_self_eq_zero.mp (by linarith)
    have h5 : Ad h Y - Y = 0 := ip_self_eq_zero.mp (by linarith)
    rw [sub_eq_zero.mp h4]
    exact ⟨hYm, sub_eq_zero.mp h5⟩
  · rintro ⟨h1, h2⟩
    have h3 : Ad h⁻¹ X = X := by conv_lhs => rw [← h2, Ad_inv_Ad]
    rw [lapl_apply, orthProj_of_mem h1, h2, h3, two_smul]
    simp

variable (G) in
/-- The rank of `G`: the smallest dimension of a fixed Lie space. -/
def rankG : ℕ := sInf (range fun h : G => finrank ℝ (fixAlg h))

theorem rankG_le (h : G) : rankG G ≤ finrank ℝ (fixAlg h) := Nat.sInf_le ⟨h, rfl⟩

theorem isRegularElt_iff (h : G) : IsRegularElt h ↔ finrank ℝ (fixAlg h) = rankG G := by
  constructor
  · intro hh
    obtain ⟨k, hk⟩ := Nat.sInf_mem (range_nonempty fun h : G => finrank ℝ (fixAlg h))
    exact le_antisymm ((hh k).trans_eq hk) (rankG_le h)
  · intro hh k
    rw [hh]; exact rankG_le k

/-- The coefficient that detects regular elements. -/
def regCoeff (h : G) : ℝ := (lapl h).charpoly.coeff (rankG G)

/-- The multiple `regCoeff h` of the projection to the fixed Lie space. -/
def regProj (h : G) : Module.End ℝ (Mat n) := upperPart (rankG G) (lapl h)

theorem regCoeff_ne_zero_iff (h : G) : regCoeff h ≠ 0 ↔ IsRegularElt h := by
  rw [isRegularElt_iff, ← ker_lapl]
  exact coeff_ne_zero_iff (lapl_symm h) (by rw [ker_lapl]; exact rankG_le h)

theorem regProj_apply (h : G) (X : Mat n) : regProj h X = regCoeff h • orthProj (fixAlg h) X := by
  have h1 := upperPart_eq (lapl_symm h) (r := rankG G) (by rw [ker_lapl]; exact rankG_le h) X
  rw [ker_lapl] at h1
  exact h1

theorem vf_lapl {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {k : X → G}
    (hk : (fun x => toMat (k x)) ∈ vf 𝒜 (Mat n)) : (fun x => lapl (k x)) ∈ vf 𝒜 (Module.End ℝ (Mat n)) := by
  have h1 : (fun x => Ad (k x)⁻¹) ∈ vf 𝒜 (Module.End ℝ (Mat n)) := vf_Ad_of (by
    simp only [toMat_inv]; exact vf_comp (starL n) hk)
  unfold lapl
  exact vf_add (vf_mul (vf_mul (vf_const _) (vf_sub (vf_sub (vf_const _) (vf_Ad_of hk)) h1)) (vf_const _))
    (vf_const _)

theorem regCoeff_mem {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {k : X → G}
    (hk : (fun x => toMat (k x)) ∈ vf 𝒜 (Mat n)) : (fun x => regCoeff (k x)) ∈ 𝒜 :=
  charpoly_coeff_mem (vf_lapl hk) _

theorem vf_regProj {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {k : X → G}
    (hk : (fun x => toMat (k x)) ∈ vf 𝒜 (Mat n)) :
    (fun x => regProj (k x)) ∈ vf 𝒜 (Module.End ℝ (Mat n)) := by
  unfold regProj upperPart
  exact vf_sum _ fun i _ => vf_smul (charpoly_coeff_mem (vf_lapl hk) _) (vf_pow (vf_lapl hk) _)

/-! ### Conjugation -/

theorem mem_fixAlg_conj (hL : LieFacts G) (h k : G) {X : Mat n} (hX : X ∈ fixAlg k) :
    Ad h X ∈ fixAlg (h * k * h⁻¹) := by
  rw [mem_fixAlg] at hX ⊢
  exact ⟨hL.ad_mem h X hX.1, by rw [Ad_mul, Ad_mul, Ad_inv_Ad, hX.2]⟩

theorem orthProj_fixAlg_conj (hL : LieFacts G) (h k : G) (X : Mat n) :
    orthProj (fixAlg (h * k * h⁻¹)) (Ad h X) = Ad h (orthProj (fixAlg k) X) := by
  refine orthProj_unique (mem_fixAlg_conj hL h k (orthProj_mem _ _)) fun Y hY => ?_
  rw [← map_sub, ip_Ad_left]
  refine ip_sub_orthProj _ _ ?_
  have h1 := mem_fixAlg_conj hL h⁻¹ _ hY
  have h2 : h⁻¹ * (h * k * h⁻¹) * h⁻¹⁻¹ = k := by group
  rwa [h2] at h1

/-- The adjoint action as an equivalence. -/
def AdEquiv (h : G) : Mat n ≃ₗ[ℝ] Mat n :=
  LinearEquiv.ofLinearMap (Ad h) (Ad h⁻¹) (by ext1 X; simp) (by ext1 X; simp)

theorem regCoeff_conj (hL : LieFacts G) (h k : G) : regCoeff (h * k * h⁻¹) = regCoeff k := by
  have h1 : lapl (h * k * h⁻¹) = (AdEquiv h).conj (lapl k) := by
    ext1 X
    have h2 : ∀ (a : G) (Y : Mat n), orthProj (lieAlg G) (Ad a Y) = Ad a (orthProj (lieAlg G) Y) :=
      orthProj_Ad hL.ad_mem
    have h3 : (AdEquiv h).conj (lapl k) X = Ad h (lapl k (Ad h⁻¹ X)) := rfl
    have h4 : ∀ Y, Ad (h * k * h⁻¹)⁻¹ Y = Ad h (Ad k⁻¹ (Ad h⁻¹ Y)) := fun Y => by
      rw [← Ad_mul, ← Ad_mul]; congr 2; group
    rw [h3, lapl_apply, lapl_apply]
    simp only [h2, map_add, map_sub, map_smul, h4, Ad_mul, Ad_Ad_inv]
  rw [regCoeff, h1, LinearEquiv.charpoly_conj]
  rfl

theorem regProj_conj (hL : LieFacts G) (h k : G) (X : Mat n) :
    regProj (h * k * h⁻¹) (Ad h X) = Ad h (regProj k X) := by
  rw [regProj_apply, regProj_apply, regCoeff_conj hL, orthProj_fixAlg_conj hL, map_smul]

end GoldmanDenseOrbits.Necessity
