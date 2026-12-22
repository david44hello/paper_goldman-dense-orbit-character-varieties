-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.Tangent

/-!
# Polynomials in the matrix coordinates

* `dPoly p σ`: the derivative of a polynomial `p` at `σ` as a linear function of tangent cocycles. For an
  invariant polynomial it vanishes on coboundaries.
* The action of a mapping class on representations is polynomial in the coordinates.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- The index set of the real matrix coordinates. -/
abbrev Coord (g n : ℕ) := Gen g × Fin n × Fin n × Bool

/-- The coordinate of a tuple of matrices with a given index, as a real linear function. -/
def coordOf (A : Gen g → Mat n) : Coord g n → ℝ
  | (s, i, j, false) => (A s i j).re
  | (s, i, j, true) => (A s i j).im

theorem coords_eq (σ : Rep g G) : coords σ = coordOf fun s => toMat (σ.val s) := by
  funext x
  obtain ⟨s, i, j, _ | _⟩ := x <;> rfl

/-- The derivative of a polynomial in the direction of a cocycle. -/
def dPoly (p : MvPolynomial (Coord g n) ℝ) (σ : Rep g G) : Z1 σ →ₗ[ℝ] ℝ where
  toFun v := ∑ x, MvPolynomial.eval (coords σ) (MvPolynomial.pderiv x p) *
    coordOf (fun s => v.1 (PresentedGroup.of s) * toMat (σ.val s)) x
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_add]
    congr 1
    obtain ⟨s, i, j, _ | _⟩ := x <;> simp [coordOf, add_mul]
  map_smul' r v := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm]
    congr 1
    obtain ⟨s, i, j, _ | _⟩ := x <;> simp [coordOf]

/-- The chain rule for a polynomial along a curve of points. -/
theorem hasDerivAt_eval {κ : Type*} [Fintype κ] (p : MvPolynomial κ ℝ) {c : ℝ → κ → ℝ} {c' : κ → ℝ}
    {t : ℝ} (h : ∀ x, HasDerivAt (fun s => c s x) (c' x) t) :
    HasDerivAt (fun s => MvPolynomial.eval (c s) p)
      (∑ x, MvPolynomial.eval (c t) (MvPolynomial.pderiv x p) * c' x) t := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h1 := hp.mul (h i)
    simp only [map_mul, MvPolynomial.eval_X]
    refine h1.congr_deriv ?_
    simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb.symm]
      · simp
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring

theorem ev_of (σ : Rep g G) (s : Gen g) : σ.ev (PresentedGroup.of s) = σ.val s := by
  rw [← Rep.hom_of]
  exact ev_mk _ _

/-- The derivative of a polynomial along a curve of representations. -/
theorem IsTangent.hasDerivAt_eval {γ : ℝ → Rep g G} {σ : Rep g G} {v : Z1 σ} (h : IsTangent γ σ v)
    (p : MvPolynomial (Coord g n) ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (coords (γ s)) p) (dPoly p σ v) 0 := by
  have h1 := Span.hasDerivAt_eval p (c := fun s => coords (γ s))
    (c' := coordOf fun s => v.1 (PresentedGroup.of s) * toMat (σ.val s)) (t := 0) (by
      intro x
      simp only [coords_eq]
      obtain ⟨s, i, j, _ | _⟩ := x
      all_goals
        have h2 := hasDerivAt_matrix_iff.mp (h.2 (PresentedGroup.of s)) i j
        simp only [ev_of] at h2
      · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2)
  refine h1.congr_deriv ?_
  rw [h.1]
  rfl

/-- Invariant polynomials have zero derivative along coboundaries. -/
theorem dPoly_eq_zero (hL : LieFacts G) {p : MvPolynomial (Coord g n) ℝ}
    (hp : IsInvariantPoly (g := g) G p) (σ : Rep g G) {b : Z1 σ} (hb : b ∈ B1 σ) : dPoly p σ b = 0 := by
  obtain ⟨X, hX, hbX⟩ := hb
  choose k hk using fun t : ℝ => (hL.mem_iff X).mp hX t
  have hk0 : k 0 = 1 := toMat_injective (by rw [hk, zero_smul, NormedSpace.exp_zero, toMat_one])
  have hkd : HasDerivAt (fun t => toMat (k t)) X 0 := by
    simpa only [hk] using hasDerivAt_exp_smul_zero X
  have hkneg : ∀ t, (k t)⁻¹ = k (-t) := by
    intro t
    rw [inv_eq_iff_mul_eq_one]
    apply toMat_injective
    rw [toMat_mul, hk, hk, ← exp_add_of_mul_eq (by simp), ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, toMat_one]
  have hkd' : HasDerivAt (fun t => toMat (k t)⁻¹) (-X) 0 := by
    have h1 := hasDerivAt_exp_smul_zero (-X)
    refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [hkneg, hk, smul_neg, neg_smul]
  have ht : IsTangent (fun t => (k t)⁻¹ • σ) σ b := by
    refine ⟨by simp only [hk0, inv_one, one_smul], fun x => ?_⟩
    have h1 : ∀ t, ((k t)⁻¹ • σ).ev x = (k t)⁻¹ * σ.ev x * k t := by
      intro t
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
      rw [ev_mk, ev_mk, Rep.hom_conj, inv_inv]
    simp only [h1, toMat_mul]
    have h2 := hasDerivAt_mul (hkd'.mul_const (toMat (σ.ev x))) hkd
    refine h2.congr_deriv ?_
    simp only [hk0, inv_one, toMat_one, one_mul, mul_one]
    rw [hbX, sub_mul, Ad_apply, mul_assoc _ (star _), star_mul_toMat, mul_one, neg_mul]
    abel
  have h1 := ht.hasDerivAt_eval p
  have h2 : (fun t => MvPolynomial.eval (coords ((k t)⁻¹ • σ)) p) = fun _ =>
      MvPolynomial.eval (coords σ) p := funext fun t => hp _ _
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-! ### Mapping classes act by polynomials -/

/-- Real and imaginary parts of the entries of a word are polynomials in the coordinates. -/
theorem exists_poly_word (w : FreeGroup (Gen g)) : ∃ P : Fin n → Fin n → Bool → MvPolynomial (Coord g n) ℝ,
    ∀ (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (σ : Rep g G) (i j : Fin n),
      MvPolynomial.eval (coords σ) (P i j false) = (toMat (σ.hom w) i j).re ∧
      MvPolynomial.eval (coords σ) (P i j true) = (toMat (σ.hom w) i j).im := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨fun i j b => if b = false ∧ i = j then 1 else 0, fun G σ i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | of s =>
    refine ⟨fun i j b => MvPolynomial.X (s, i, j, b), fun G σ i j => ?_⟩
    simp [coords]
  | inv_of s hs =>
    obtain ⟨P, hP⟩ := hs
    refine ⟨fun i j b => if b = false then P j i false else - P j i true, fun G σ i j => ?_⟩
    simp only [map_inv, toMat_inv, Matrix.star_apply, RCLike.star_def, Complex.conj_re,
      Complex.conj_im]
    simp [(hP G σ j i).1, (hP G σ j i).2]
  | mul x y hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    refine ⟨fun i j b => if b = false then ∑ l, (P i l false * Q l j false - P i l true * Q l j true)
      else ∑ l, (P i l false * Q l j true + P i l true * Q l j false), fun G σ i j => ?_⟩
    simp only [map_mul, toMat_mul, Matrix.mul_apply, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im]
    simp [(hP G σ _ _).1, (hP G σ _ _).2, (hQ G σ _ _).1, (hQ G σ _ _).2]

/-- Composition of a polynomial with a mapping class is a polynomial. -/
theorem exists_poly_smul (φ : mcg g) (p : MvPolynomial (Coord g n) ℝ) :
    ∃ q : MvPolynomial (Coord g n) ℝ, ∀ (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) (σ : Rep g G),
      MvPolynomial.eval (coords σ) q = MvPolynomial.eval (coords (φ • σ)) p := by
  choose P hP using fun s : Gen g =>
    exists_poly_word (n := n) (((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))
  refine ⟨MvPolynomial.bind₁ (fun x : Coord g n => P x.1 x.2.1 x.2.2.1 x.2.2.2) p, fun G σ => ?_⟩
  refine (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) (coords σ) _ p).trans ?_
  change MvPolynomial.eval (fun x : Coord g n =>
    MvPolynomial.eval (coords σ) (P x.1 x.2.1 x.2.2.1 x.2.2.2)) p = _
  congr 2
  funext x
  obtain ⟨s, i, j, _ | _⟩ := x
  · rw [(hP s G σ i j).1, ← Rep.hom_mcg, Rep.hom_of]; rfl
  · rw [(hP s G σ i j).2, ← Rep.hom_mcg, Rep.hom_of]; rfl

end GoldmanDenseOrbits.Span
