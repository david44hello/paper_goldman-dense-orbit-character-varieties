-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairLie
public import GoldmanDenseOrbits.Proofs.UnitaryBasis

/-!
# Root coordinates

Let `𝔱` be a subspace of the Lie algebra which is its own centralizer and which a unitary matrix `U`
diagonalizes. The entry `(j, k)` of `U* M U` is multiplied by `i ⟨w_{jk}, x⟩` under the bracket with `x ∈ 𝔱`,
where `w_{jk} ∈ 𝔱` is the weight of the entry. The nonzero weights of entries of the Lie algebra are the roots.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Avoiding finitely many subspaces -/

/-- A subspace has a vector on which finitely many nonzero linear maps do not vanish. -/
theorem exists_forall_ne {ι M : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] (E : Submodule ℝ (Mat n))
    (p : ι → Mat n →ₗ[ℝ] M) (h : ∀ i, ∃ x ∈ E, p i x ≠ 0) : ∃ x ∈ E, ∀ i, p i x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : ⋃ i, ((LinearMap.ker ((p i).comp E.subtype) : Submodule ℝ E) : Set E) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hc x.1 x.2
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h1
  obtain ⟨x, hx, hne⟩ := h i
  exact hne (show (⟨x, hx⟩ : E) ∈ LinearMap.ker ((p i).comp E.subtype) from hi ▸ Submodule.mem_top)

/-! ### Entries in a unitary basis -/

/-- The matrix in the basis given by the columns of `U`. -/
def ent (U M : Mat n) : Mat n := star U * M * U

/-- The entry `(j, k)` as a linear map. -/
def entL (U : Mat n) (j k : Fin n) : Mat n →ₗ[ℝ] ℂ where
  toFun M := ent U M j k
  map_add' X Y := by simp [ent, mul_add, add_mul]
  map_smul' r X := by simp [ent]

theorem ent_zero (U : Mat n) (j k : Fin n) : ent U 0 j k = 0 := (entL U j k).map_zero
theorem ent_add (U X Y : Mat n) (j k : Fin n) : ent U (X + Y) j k = ent U X j k + ent U Y j k :=
  (entL U j k).map_add X Y
theorem ent_smul (U : Mat n) (r : ℝ) (X : Mat n) (j k : Fin n) : ent U (r • X) j k = r * ent U X j k := by
  have h := (entL U j k).map_smul r X
  rw [Complex.real_smul] at h
  exact h
theorem ent_neg (U X : Mat n) (j k : Fin n) : ent U (-X) j k = - ent U X j k := (entL U j k).map_neg X
theorem ent_sub (U X Y : Mat n) (j k : Fin n) : ent U (X - Y) j k = ent U X j k - ent U Y j k :=
  (entL U j k).map_sub X Y

/-- A subspace of the Lie algebra which is its own centralizer, and a unitary matrix diagonalizing it. -/
structure Frame (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (T : Submodule ℝ (Mat n)) (U : Mat n) :
    Prop where
  le : T ≤ lieAlg G
  star_mul : star U * U = 1
  mul_star : U * star U = 1
  diag : ∀ x ∈ T, ∀ j k, j ≠ k → ent U x j k = 0
  self : ∀ V ∈ lieAlg G, (∀ x ∈ T, ⁅x, V⁆ = 0) → V ∈ T

/-- The weight of an entry, as a vector of `𝔱`. -/
def wt (T : Submodule ℝ (Mat n)) (U : Mat n) (j k : Fin n) : Mat n :=
  orthProj T (U * (Matrix.single j j Complex.I - Matrix.single k k Complex.I) * star U)

theorem wt_mem (T : Submodule ℝ (Mat n)) (U : Mat n) (j k : Fin n) : wt T U j k ∈ T := orthProj_mem _ _

theorem wt_self (T : Submodule ℝ (Mat n)) (U : Mat n) (j : Fin n) : wt T U j j = 0 := by
  rw [wt, sub_self, mul_zero, zero_mul, map_zero]

theorem star_ent (U M : Mat n) : ent U (star M) = star (ent U M) := by
  simp only [ent, StarMul.star_mul, star_star, mul_assoc]

namespace Frame

variable {T : Submodule ℝ (Mat n)} {U : Mat n} (hF : Frame G T U)
include hF

theorem ent_mul (X Y : Mat n) : ent U (X * Y) = ent U X * ent U Y := by
  calc star U * (X * Y) * U = star U * X * 1 * Y * U := by noncomm_ring
    _ = star U * X * (U * star U) * Y * U := by rw [hF.mul_star]
    _ = _ := by simp only [ent]; noncomm_ring

theorem eq_zero_of_ent {M : Mat n} (h : ∀ j k, ent U M j k = 0) : M = 0 := by
  have h1 : star U * M * U = 0 := Matrix.ext h
  calc M = 1 * M * 1 := by simp
    _ = (U * star U) * M * (U * star U) := by rw [hF.mul_star]
    _ = U * (star U * M * U) * star U := by noncomm_ring
    _ = 0 := by rw [h1]; simp

theorem ext_ent {M N : Mat n} (h : ∀ j k, ent U M j k = ent U N j k) : M = N :=
  sub_eq_zero.mp (hF.eq_zero_of_ent fun j k => by rw [ent_sub, h, sub_self])

/-- The inner product in terms of entries. -/
theorem ip_ent (X Y : Mat n) :
    ip X Y = ∑ j, ∑ k, (ent U X j k * star (ent U Y j k)).re := by
  have h1 : Matrix.trace (X * star Y) = Matrix.trace (ent U X * star (ent U Y)) := by
    rw [← star_ent, ← hF.ent_mul, ent, Matrix.trace_mul_cycle, hF.mul_star, one_mul]
  rw [ip, h1, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rfl

theorem wt_of_mem {V : Mat n} (hV : V ∈ T) {j k : Fin n} (h : ent U V j k ≠ 0) : wt T U j k = 0 := by
  by_cases h1 : j = k
  · rw [h1, wt_self]
  · exact absurd (hF.diag V hV j k h1) h

omit hF in
/-- Vectors of `𝔱` that separate finitely many vectors of `𝔱` from `0`. -/
theorem exists_sep {ι : Type*} [Finite ι] (h : ι → Mat n) (h1 : ∀ i, h i ∈ T) (h2 : ∀ i, h i ≠ 0) :
    ∃ x ∈ T, ∀ i, ip (h i) x ≠ 0 :=
  exists_forall_ne T (fun i => ipForm n (h i)) fun i => ⟨h i, h1 i, fun h3 => h2 i (ip_self_eq_zero.mp h3)⟩

variable (hL : LieFacts G)
include hL

theorem diag_entry {x : Mat n} (hx : x ∈ T) (j : Fin n) : ent U x j j = Complex.I * ((ent U x j j).im : ℝ) := by
  have h1 : star x = -x := star_of_mem hL (hF.le hx)
  have h2 : ent U (star x) j j = star (ent U x j j) := by rw [star_ent]; rfl
  rw [h1, ent_neg] at h2
  have h3 := congrArg Complex.re h2
  simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at h3
  apply Complex.ext
  · simp; linarith
  · simp

omit hF hL in
/-- The weight in terms of diagonal entries. -/
theorem ip_wt {x : Mat n} (hx : x ∈ T) (j k : Fin n) :
    ip (wt T U j k) x = (ent U x j j).im - (ent U x k k).im := by
  rw [wt, ip_orthProj_left _ _ hx, ip]
  have h1 : Matrix.trace (U * (Matrix.single j j Complex.I - Matrix.single k k Complex.I) * star U * star x) =
      Matrix.trace ((Matrix.single j j Complex.I - Matrix.single k k Complex.I) * star (ent U x)) := by
    rw [← star_ent, ent, mul_assoc U, mul_assoc U, Matrix.trace_mul_comm U]
    congr 1
    noncomm_ring
  have h2 : ∀ (i : Fin n) (M : Mat n), Matrix.trace (Matrix.single i i Complex.I * M) = Complex.I * M i i := by
    intro i M
    rw [Matrix.trace_single_mul]
    simp
  rw [h1, sub_mul, Matrix.trace_sub, h2, h2, Matrix.star_apply, Matrix.star_apply]
  simp

theorem ent_sub_ent {x : Mat n} (hx : x ∈ T) (j k : Fin n) :
    ent U x j j - ent U x k k = Complex.I * (ip (wt T U j k) x : ℝ) := by
  rw [ip_wt hx, hF.diag_entry hL hx j, hF.diag_entry hL hx k]
  push_cast
  simp
  ring

/-- The bracket with `x ∈ 𝔱` multiplies entries by their weights. -/
theorem ent_lie {x : Mat n} (hx : x ∈ T) (M : Mat n) (j k : Fin n) :
    ent U ⁅x, M⁆ j k = Complex.I * (ip (wt T U j k) x : ℝ) * ent U M j k := by
  rw [Ring.lie_def, ent_sub, hF.ent_mul, hF.ent_mul, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single j, Finset.sum_eq_single k, ← hF.ent_sub_ent hL hx]
  · ring
  · intro i _ hi; rw [hF.diag x hx i k hi, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; rw [hF.diag x hx j i (Ne.symm hi), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

omit hL in
theorem ent_exp {y : Mat n} (hy : y ∈ T) :
    ent U (NormedSpace.exp y) = Matrix.diagonal fun i => Complex.exp (ent U y i i) := by
  have h2 : ent U y = Matrix.diagonal fun i => ent U y i i := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [hF.diag y hy a b hab, Matrix.diagonal_apply_ne _ hab]
  have h3 : NormedSpace.exp (ent U y) = ent U (NormedSpace.exp y) :=
    Matrix.exp_units_conj ⟨star U, U, hF.star_mul, hF.mul_star⟩ y
  rw [← h3, h2, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp

/-- The adjoint action of `exp x` multiplies entries by characters. -/
theorem ent_Ad_exp {x : Mat n} (hx : x ∈ T) (M : Mat n) (j k : Fin n) :
    ent U (Ad (gexp G x) M) j k = Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ)) * ent U M j k := by
  rw [Ad_gexp hL (hF.le hx), hF.ent_mul, hF.ent_mul, hF.ent_exp hx, hF.ent_exp (T.neg_mem hx),
    Matrix.mul_diagonal, Matrix.diagonal_mul, ent_neg, ← hF.ent_sub_ent hL hx, Complex.exp_sub,
    Complex.exp_neg]
  ring

/-- A vector of the Lie algebra with entries of weight zero only lies in `𝔱`. -/
theorem mem_of_wt {V : Mat n} (hV : V ∈ lieAlg G) (h : ∀ j k, ent U V j k ≠ 0 → wt T U j k = 0) : V ∈ T := by
  refine hF.self V hV fun x hx => hF.eq_zero_of_ent fun j k => ?_
  rw [hF.ent_lie hL hx]
  by_cases h1 : ent U V j k = 0
  · rw [h1, mul_zero]
  · rw [h j k h1]; simp

/-- For `x ∈ 𝔱` off the walls the fixed algebra of `exp x` is `𝔱`. -/
theorem fixAlg_gexp {x : Mat n} (hx : x ∈ T)
    (h : ∀ j k, wt T U j k ≠ 0 → Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ)) ≠ 1) :
    fixAlg (gexp G x) = T := by
  ext V
  rw [mem_fixAlg]
  constructor
  · rintro ⟨hV, h1⟩
    refine hF.mem_of_wt hL hV fun j k h2 => ?_
    by_contra h3
    have h4 := hF.ent_Ad_exp hL hx V j k
    rw [h1] at h4
    exact h j k h3 (mul_right_cancel₀ h2 (by rw [← h4, one_mul]))
  · intro hV
    refine ⟨hF.le hV, hF.ext_ent fun j k => ?_⟩
    rw [hF.ent_Ad_exp hL hx]
    by_cases h1 : ent U V j k = 0
    · rw [h1, mul_zero]
    · rw [hF.wt_of_mem hV h1]; simp

theorem lie_eq_zero {x y : Mat n} (hx : x ∈ T) (hy : y ∈ T) : ⁅x, y⁆ = 0 :=
  hF.eq_zero_of_ent fun j k => by
    rw [hF.ent_lie hL hx]
    by_cases h : ent U y j k = 0
    · rw [h, mul_zero]
    · rw [hF.wt_of_mem hy h]; simp

/-! ### Root vectors -/

/-- Polynomials in the square of a bracket. -/
theorem exists_polynomial {V : Submodule ℝ (Mat n)} (hV : ∀ x ∈ T, ∀ M ∈ V, ⁅x, M⁆ ∈ V)
    {M x₀ : Mat n} (hM : M ∈ V) (hx₀ : x₀ ∈ T) (s : Finset ℝ) :
    ∃ Z ∈ V, ∀ j k, ent U Z j k = ((∏ v ∈ s, (v - ip (wt T U j k) x₀ ^ 2) : ℝ) : ℂ) * ent U M j k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨M, hM, fun j k => by simp⟩
  | insert v s hv ih =>
    obtain ⟨Z, hZ, h1⟩ := ih
    refine ⟨⁅x₀, ⁅x₀, Z⁆⁆ + v • Z, V.add_mem (hV _ hx₀ _ (hV _ hx₀ _ hZ)) (V.smul_mem _ hZ), fun j k => ?_⟩
    rw [ent_add, hF.ent_lie hL hx₀, hF.ent_lie hL hx₀, ent_smul, h1, Finset.prod_insert hv]
    push_cast
    linear_combination ((∏ v ∈ s, ((v : ℂ) - (ip (wt T U j k) x₀ : ℂ) ^ 2)) * ent U M j k *
      (ip (wt T U j k) x₀ : ℂ) ^ 2) * Complex.I_sq

omit hF hL in
/-- A vector of `𝔱` that separates a weight from all weights different from it up to sign. -/
theorem exists_separator {a : Mat n} (haT : a ∈ T) (ha : a ≠ 0) :
    ∃ x₀ ∈ T, ip a x₀ ≠ 0 ∧
      ∀ j k, ip (wt T U j k) x₀ ^ 2 = ip a x₀ ^ 2 → wt T U j k = a ∨ wt T U j k = -a := by
  let f : Option ((Fin n × Fin n) × Bool) → Mat n := fun q => match q with
    | none => a
    | some (p, true) => wt T U p.1 p.2 - a
    | some (p, false) => wt T U p.1 p.2 + a
  have hf : ∀ q, f q ∈ T := by
    rintro (_ | ⟨p, _ | _⟩)
    · exact haT
    · exact T.add_mem (wt_mem _ _ _ _) haT
    · exact T.sub_mem (wt_mem _ _ _ _) haT
  obtain ⟨x₀, hx₀, h1⟩ := exists_sep (T := T) (fun q : {q // f q ≠ 0} => f q.1) (fun q => hf q.1) (fun q => q.2)
  refine ⟨x₀, hx₀, h1 ⟨none, ha⟩, fun j k h2 => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · left
    by_contra h4
    refine h1 ⟨some ((j, k), true), sub_ne_zero.mpr h4⟩ ?_
    change ip (wt T U j k - a) x₀ = 0
    rw [ip_sub_left, h3, sub_self]
  · right
    by_contra h4
    refine h1 ⟨some ((j, k), false), fun h5 => h4 (eq_neg_of_add_eq_zero_left h5)⟩ ?_
    change ip (wt T U j k + a) x₀ = 0
    rw [ip_add_left, h3, neg_add_cancel]

/-- Root vectors inside a subspace stable under brackets with `𝔱`. -/
theorem exists_root {V : Submodule ℝ (Mat n)} (hV : ∀ x ∈ T, ∀ M ∈ V, ⁅x, M⁆ ∈ V) {M : Mat n} (hM : M ∈ V)
    {j₀ k₀ : Fin n} (hne : ent U M j₀ k₀ ≠ 0) (hw : wt T U j₀ k₀ ≠ 0) :
    ∃ Z ∈ V, ∃ Z' ∈ V, Z ≠ 0 ∧ Z' ≠ 0 ∧ (∀ x ∈ T, ⁅x, Z⁆ = ip (wt T U j₀ k₀) x • Z') ∧
      ∀ x ∈ T, ⁅x, Z'⁆ = -(ip (wt T U j₀ k₀) x • Z) := by
  obtain ⟨x₀, hx₀, hc₀, hsep⟩ := exists_separator (T := T) (U := U) (wt_mem T U j₀ k₀) hw
  set a := wt T U j₀ k₀ with ha
  let f : Fin n × Fin n → ℝ := fun p => ip (wt T U p.1 p.2) x₀ ^ 2
  obtain ⟨Z, hZ, h2⟩ := hF.exists_polynomial hL hV hM hx₀
    ((Finset.univ.image f).erase (ip a x₀ ^ 2))
  have h3 : ∀ j k, ent U Z j k ≠ 0 → wt T U j k = a ∨ wt T U j k = -a := by
    intro j k h4
    apply hsep
    by_contra h5
    apply h4
    have h7 : f (j, k) ∈ (Finset.univ.image f).erase (ip a x₀ ^ 2) :=
      Finset.mem_erase.mpr ⟨h5, Finset.mem_image_of_mem f (Finset.mem_univ (j, k))⟩
    have h6 : ∏ v ∈ (Finset.univ.image f).erase (ip a x₀ ^ 2), (v - ip (wt T U j k) x₀ ^ 2) = 0 :=
      Finset.prod_eq_zero h7 (sub_self _)
    rw [h2, h6, Complex.ofReal_zero, zero_mul]
  have h4 : ent U Z j₀ k₀ ≠ 0 := by
    rw [h2]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v hv => ?_)) hne
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hv).1
  set Z' := (ip a x₀)⁻¹ • ⁅x₀, Z⁆ with hZ'
  have h5 : ∀ j k, ent U Z' j k = ((ip a x₀)⁻¹ : ℝ) * (Complex.I * (ip (wt T U j k) x₀ : ℝ) * ent U Z j k) :=
    fun j k => by rw [hZ', ent_smul, hF.ent_lie hL hx₀]
  have hc₀' : (ip a x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  refine ⟨Z, hZ, Z', V.smul_mem _ (hV _ hx₀ _ hZ), ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · intro h6
    exact h4 (by rw [h6, ent_zero])
  · intro h6
    have h7 := h5 j₀ k₀
    rw [h6, ent_zero] at h7
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hc₀') h4) h7.symm
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hc₀)
  · refine hF.ext_ent fun j k => ?_
    rw [hF.ent_lie hL hx, ent_smul U (ip a x) Z', h5]
    by_cases h6 : ent U Z j k = 0
    · rw [h6]; ring
    · push_cast
      rcases h3 j k h6 with h7 | h7
      · rw [h7]; field_simp
      · rw [h7, ip_neg_left, ip_neg_left]; push_cast; field_simp
  · refine hF.ext_ent fun j k => ?_
    rw [hF.ent_lie hL hx, h5, ent_neg, ent_smul]
    by_cases h6 : ent U Z j k = 0
    · rw [h6]; ring
    · push_cast
      rcases h3 j k h6 with h7 | h7
      · rw [h7]
        have h8 : (ip a x₀ : ℂ)⁻¹ * (ip a x₀ : ℂ) = 1 := inv_mul_cancel₀ hc₀'
        linear_combination (ent U Z j k * (ip a x : ℂ) * ((ip a x₀ : ℂ)⁻¹ * (ip a x₀ : ℂ))) * Complex.I_sq -
          (ent U Z j k * (ip a x : ℂ)) * h8
      · rw [h7, ip_neg_left, ip_neg_left]
        push_cast
        have h8 : (ip a x₀ : ℂ)⁻¹ * (ip a x₀ : ℂ) = 1 := inv_mul_cancel₀ hc₀'
        linear_combination (ent U Z j k * (ip a x : ℂ) * ((ip a x₀ : ℂ)⁻¹ * (ip a x₀ : ℂ))) * Complex.I_sq -
          (ent U Z j k * (ip a x : ℂ)) * h8

end Frame

end GoldmanDenseOrbits.PairPos
