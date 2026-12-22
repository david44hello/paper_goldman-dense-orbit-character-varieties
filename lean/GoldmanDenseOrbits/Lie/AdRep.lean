-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PolyFun

/-!
# Regular elements are detected by one polynomial

The adjoint action on `𝔤`, written in an orthonormal basis, is an orthogonal representation with
polynomial entries. So the elements with the smallest fixed Lie space are detected by a polynomial class
function.
-/

@[expose] public noncomputable section

open Matrix

namespace GoldmanDenseOrbits.GeneralPosition

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- Every subspace of matrices has an orthonormal basis for the invariant inner product. -/
theorem exists_orthonormal_basis (W : Submodule ℝ (Mat n)) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W,
      ∀ i j, ip (b i : Mat n) (b j) = if i = j then 1 else 0 := by
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun X Y => ip (X : Mat n) Y
      conj_inner_symm := fun X Y => ip_comm _ _
      re_inner_nonneg := fun X => ip_self_nonneg _
      add_left := fun X Y Z => ip_add_left _ _ _
      smul_left := fun X Y r => ip_smul_left _ _ _
      definite := fun X hX => Subtype.ext (ip_self_eq_zero.mp hX) }
  let _ : NormedAddCommGroup W := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℝ W
  refine ⟨b.toBasis, fun i j => ?_⟩
  have h1 := orthonormal_iff_ite.mp b.orthonormal i j
  simp only [OrthonormalBasis.coe_toBasis]
  exact h1

/-- The adjoint action on the Lie algebra. -/
def adLie (hL : LieFacts G) (h : G) : Module.End ℝ (lieAlg G) :=
  (Ad h).restrict (hL.ad_mem h)

theorem coe_adLie (hL : LieFacts G) (h : G) (X : lieAlg G) : (adLie hL h X : Mat n) = Ad h X := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the adjoint action. -/
def adRep (hL : LieFacts G) (b : Module.Basis ι ℝ (lieAlg G)) : G →* Matrix ι ι ℝ where
  toFun h := LinearMap.toMatrix b b (adLie hL h)
  map_one' := by
    have h1 : adLie hL (1 : G) = LinearMap.id := by
      ext X : 2; simp [coe_adLie]
    rw [h1, LinearMap.toMatrix_id]
  map_mul' h k := by
    have h1 : adLie hL (h * k) = adLie hL h ∘ₗ adLie hL k := by
      ext X : 2; simp [coe_adLie, Ad_mul]
    rw [h1, LinearMap.toMatrix_comp b b b]

theorem adRep_apply (hL : LieFacts G) {b : Module.Basis ι ℝ (lieAlg G)}
    (hb : ∀ i j, ip (b i : Mat n) (b j) = if i = j then 1 else 0) (h : G) (i j : ι) :
    adRep hL b h i j = ip (Ad h (b j)) (b i) := by
  have h1 (X : lieAlg G) : b.repr X i = ip (X : Mat n) (b i) := by
    have h2 : (X : Mat n) = ∑ j, b.repr X j • (b j : Mat n) := by
      have h3 := congrArg (lieAlg G).subtype (b.sum_repr X)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at h3
      exact h3.symm
    rw [← ipForm_apply, h2, map_sum, LinearMap.sum_apply]
    simp [hb]
  change LinearMap.toMatrix b b (adLie hL h) i j = _
  rw [LinearMap.toMatrix_apply, h1, coe_adLie]

theorem adRep_star (hL : LieFacts G) {b : Module.Basis ι ℝ (lieAlg G)}
    (hb : ∀ i j, ip (b i : Mat n) (b j) = if i = j then 1 else 0) (h : G) :
    (adRep hL b h)ᴴ = adRep hL b h⁻¹ := by
  ext i j
  rw [conjTranspose_apply, adRep_apply hL hb, adRep_apply hL hb, star_trivial, ← ip_Ad h⁻¹,
    ← Ad_mul, inv_mul_cancel, Ad_one, ip_comm]

theorem adRep_entry (hL : LieFacts G) {b : Module.Basis ι ℝ (lieAlg G)}
    (hb : ∀ i j, ip (b i : Mat n) (b j) = if i = j then 1 else 0) (i j : ι) :
    (fun h => adRep hL b h i j) ∈ polyFunK G ℝ := by
  have hc (X : Mat n) (i j : Fin n) : (fun _ : G => X i j) ∈ polyFunK G ℂ := const_mem_polyFunK _
  have h1 (i' : Fin n) : (fun h : G => (toMat h * (b j : Mat n) * star (toMat h) *
      star (b i : Mat n)) i' i') ∈ polyFunK G ℂ :=
    matMul_mem_polyFunK (matMul_mem_polyFunK (matMul_mem_polyFunK entry_mem_polyFunK (hc _))
      fun i j => star_mem_polyFunK (entry_mem_polyFunK j i)) (hc _) i' i'
  have h2 := (sum_mem_polyFunK Finset.univ fun i' _ => h1 i').1
  have h3 := ofReal_mem_polyFunK (𝕜 := ℝ) h2
  simp only [adRep_apply hL hb]
  exact h3

theorem finrank_fixAlg_add_rank (hL : LieFacts G) (b : Module.Basis ι ℝ (lieAlg G)) (h : G) :
    Module.finrank ℝ (fixAlg h) + (adRep hL b h - 1).rank = Module.finrank ℝ (lieAlg G) := by
  have h1 : (adRep hL b h - 1).rank = Module.finrank ℝ (LinearMap.range (adLie hL h - 1)) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ b b, map_sub, Matrix.toLin_one]
    have h3 : Matrix.toLin b b (adRep hL b h) = adLie hL h := Matrix.toLin_toMatrix b b _
    rw [h3]
    rfl
  have h2 : fixAlg h = (LinearMap.ker (adLie hL h - 1)).map (lieAlg G).subtype := by
    ext X
    simp only [fixAlg, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨hX, hX'⟩
      exact ⟨⟨X, hX⟩, Subtype.ext hX', rfl⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y.2, congrArg Subtype.val hY⟩
  rw [h1, h2, Submodule.finrank_map_subtype_eq, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- One polynomial class function detects the regular elements. -/
theorem exists_regular_poly (hL : LieFacts G) :
    ∃ f ∈ polyFun G, (∀ a h, f (a * h * a⁻¹) = f h) ∧ (∃ h, f h ≠ 0) ∧
      ∀ h, f h ≠ 0 → IsRegularElt h := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (lieAlg G)
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_rank_poly (adRep hL b) (adRep_star hL hb) (adRep_entry hL hb)
  refine ⟨f, hf, h1, h2, fun h hh k => ?_⟩
  have h4 := finrank_fixAlg_add_rank hL b h
  have h5 := finrank_fixAlg_add_rank hL b k
  have h6 := h3 h hh k
  omega

end GoldmanDenseOrbits.GeneralPosition
