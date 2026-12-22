-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import GoldmanDenseOrbits.Necessity.Poly

/-!
# Regular functions on the space of representations

* `reg g G`: the functions on the representations that are polynomials in the matrix entries.
* `transfer`: let the orbit of `ρ` be real Zariski dense in its component. A regular function that does
  not vanish at a point `σ` of the component does not vanish at some conjugate of some point of the orbit.
  The function need not be invariant.
* `polynomialFacts`: invariant polynomials separate characters, and polynomial class functions separate
  points from closed normal subgroups.
-/

@[expose] public noncomputable section

open scoped Topology
open MeasureTheory Set

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The group -/

/-- A closed subgroup of the unitary group is compact. -/
theorem compactSpace_of_isClosed (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    CompactSpace G := by
  have h1 : IsCompact (univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h2 : IsClosed {A : Mat n | A ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
    have h3 : {A : Mat n | A ∈ Matrix.unitaryGroup (Fin n) ℂ} = {A : Mat n | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [h3]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  have h4 : IsCompact {A : Mat n | A ∈ Matrix.unitaryGroup (Fin n) ℂ} := by
    refine h1.of_isClosed_subset h2 fun A hA => ?_
    simp only [mem_pi, mem_univ, true_implies, mem_closedBall_zero_iff]
    exact fun i j => entry_norm_bound_of_unitary hA i j
  have : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.mp h4
  exact isCompact_iff_compactSpace.mp hG.isCompact

theorem continuous_toMat : Continuous (toMat : G → Mat n) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem toMat_injective : Function.Injective (toMat : G → Mat n) := fun _ _ h =>
  Subtype.ext (Subtype.ext h)

/-- The adjoint of a matrix, as a real linear map. -/
def starL (n : ℕ) : Mat n →ₗ[ℝ] Mat n where
  toFun := star
  map_add' := star_add
  map_smul' r X := by ext i j; simp [Matrix.star_apply]

/-- Conjugation by `A`, linear in `A` and in `A*` separately. -/
def adBilin (n : ℕ) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] Module.End ℝ (Mat n) :=
  LinearMap.mk₂ ℝ (fun A B => LinearMap.mulLeft ℝ A * LinearMap.mulRight ℝ B)
    (fun A A' B => by ext; simp [add_mul])
    (fun r A B => by ext; simp)
    (fun A B B' => by ext; simp [mul_add])
    (fun r A B => by ext; simp)

theorem adBilin_apply (h : G) : adBilin n (toMat h) (starL n (toMat h)) = Ad h := by
  ext X : 1
  simp [adBilin, starL, Ad_apply, mul_assoc]

/-- The adjoint action has coefficients in every algebra that contains the matrix entries. -/
theorem vf_Ad_of {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {k : X → G}
    (hk : (fun x => toMat (k x)) ∈ vf 𝒜 (Mat n)) : (fun x => Ad (k x)) ∈ vf 𝒜 (Module.End ℝ (Mat n)) := by
  simp_rw [← adBilin_apply]
  exact vf_bilin _ hk (vf_comp (starL n) hk)

theorem vf_toMat : (fun h : G => toMat h) ∈ vf (contAlg G) (Mat n) :=
  vf_of_dual fun ℓ => (ℓ.continuous_of_finiteDimensional).comp continuous_toMat

theorem vf_Ad : (fun h : G => Ad h) ∈ vf (contAlg G) (Module.End ℝ (Mat n)) := vf_Ad_of vf_toMat

theorem vf_Ad_inv : (fun h : G => Ad h⁻¹) ∈ vf (contAlg G) (Module.End ℝ (Mat n)) :=
  vf_subst (fun h : G => h⁻¹) (fun _ hc => Continuous.comp hc continuous_inv) vf_Ad

/-! ### Regular functions -/

/-- The matrices of a representation. -/
def tup (τ : Rep g G) : Gen g → Mat n := fun s => toMat (τ.val s)

variable (g G) in
/-- The regular functions: polynomials in the matrix entries. -/
def reg : Subalgebra ℝ (Rep g G → ℝ) where
  carrier := {f | ∃ p ∈ polyFun (Gen g → Mat n), ∀ τ, f τ = p (tup τ)}
  mul_mem' := by
    rintro f f' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    exact ⟨p * p', mul_mem hp hp', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    exact ⟨p + p', add_mem hp hp', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨algebraMap ℝ _ r, Subalgebra.algebraMap_mem _ r, fun x => rfl⟩

theorem vf_tup : (tup : Rep g G → Gen g → Mat n) ∈ vf (reg g G) (Gen g → Mat n) :=
  vf_of_dual fun ℓ => ⟨_, polyFun_dual ℓ, fun _ => rfl⟩

theorem vf_val (s : Gen g) : (fun τ : Rep g G => toMat (τ.val s)) ∈ vf (reg g G) (Mat n) :=
  vf_comp (LinearMap.proj s) vf_tup

/-- The matrix of a word is regular. -/
theorem vf_hom (w : FreeGroup (Gen g)) : (fun τ : Rep g G => toMat (τ.hom w)) ∈ vf (reg g G) (Mat n) := by
  induction w using FreeGroup.induction_on with
  | one => simpa using vf_const (𝒜 := reg g G) (1 : Mat n)
  | of s => simpa using vf_val s
  | inv_of s h =>
    simp only [map_inv, toMat_inv]
    exact vf_comp (starL n) h
  | mul x y hx hy =>
    simp only [map_mul, toMat_mul]
    exact vf_mul hx hy

theorem vf_Ad_hom (w : FreeGroup (Gen g)) :
    (fun τ : Rep g G => Ad (τ.hom w)) ∈ vf (reg g G) (Module.End ℝ (Mat n)) := vf_Ad_of (vf_hom w)

/-- Mapping classes act by regular substitutions. -/
theorem reg_mcg (φ : mcg g) {f : Rep g G → ℝ} (hf : f ∈ reg g G) : (fun τ => f (φ • τ)) ∈ reg g G := by
  obtain ⟨p, hp, h⟩ := hf
  simp_rw [h]
  refine polyFun_subst (vf_pi fun s => ?_) hp
  simp only [tup, ← Rep.hom_of, Rep.hom_mcg]
  exact vf_hom _

/-- Conjugation in every matrix of a tuple. -/
def piEnd (ι : Type*) (n : ℕ) : Module.End ℝ (Mat n) →ₗ[ℝ] Module.End ℝ (ι → Mat n) where
  toFun T := LinearMap.pi fun s => T ∘ₗ LinearMap.proj s
  map_add' S T := by ext; simp
  map_smul' r T := by ext; simp

@[simp] theorem piEnd_apply {ι : Type*} (T : Module.End ℝ (Mat n)) (y : ι → Mat n) (s : ι) :
    piEnd ι n T y s = T (y s) := rfl

theorem tup_conj (h : G) (τ : Rep g G) : tup (h • τ) = piEnd (Gen g) n (Ad h) (tup τ) := by
  ext1 s
  simp [tup, Rep.conj_apply, Ad_apply, toMat_inv]

/-- Coordinates of tuples of matrices. -/
def tupCoord (i : Gen g × Fin n × Fin n × Bool) : Module.Dual ℝ (Gen g → Mat n) :=
  match i with
  | (s, i, j, false) =>
    { toFun := fun y => (y s i j).re, map_add' := by simp, map_smul' := by simp }
  | (s, i, j, true) =>
    { toFun := fun y => (y s i j).im, map_add' := by simp, map_smul' := by simp }

theorem coords_eq (τ : Rep g G) : coords τ = fun i => tupCoord i (tup τ) := by
  ext ⟨s, i, j, _ | _⟩ <;> rfl

/-- The real basis vectors of the matrices. -/
def matVec : Fin n × Fin n × Bool → Mat n
  | (i, j, false) => Matrix.single i j 1
  | (i, j, true) => Matrix.single i j Complex.I

/-- Coordinates of matrices. -/
def matCoord (i : Fin n × Fin n × Bool) : Module.Dual ℝ (Mat n) :=
  match i with
  | (i, j, false) => { toFun := fun y => (y i j).re, map_add' := by simp, map_smul' := by simp }
  | (i, j, true) => { toFun := fun y => (y i j).im, map_add' := by simp, map_smul' := by simp }

theorem matCoords_eq (A : Mat n) : matCoords A = fun i => matCoord i A := by
  ext ⟨i, j, _ | _⟩ <;> rfl

theorem mat_expand (A : Mat n) : A = ∑ i, matCoord i A • matVec i := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, matCoord, matVec, LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
  congr 1
  simp [Complex.ext_iff]

theorem tup_expand (y : Gen g → Mat n) : y = ∑ i, tupCoord i y • (Pi.single i.1 (matVec i.2) : Gen g → Mat n) := by
  ext1 s
  rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single s]
  · conv_lhs => rw [mat_expand (y s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_same]
    obtain ⟨i, j, _ | _⟩ := i <;> rfl
  · intro s' _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne hne.symm, smul_zero]
  · simp

theorem mem_reg_iff {f : Rep g G → ℝ} :
    f ∈ reg g G ↔ ∃ P : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ, ∀ τ,
      f τ = MvPolynomial.eval (coords τ) P := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨P, hP⟩ := exists_mvPolynomial (tupCoord (n := n) (g := g)) _ tup_expand hp
    exact ⟨P, fun τ => by rw [h, coords_eq, hP]⟩
  · rintro ⟨P, hP⟩
    obtain rfl : f = _ := funext hP
    refine eval_mem (fun i => ?_) P
    simp_rw [coords_eq]
    exact vf_dual vf_tup _

/-! ### Transfer along a Zariski dense orbit -/

/-- **Transfer.** Let the orbit of the character of `ρ` be real Zariski dense in its component. A regular
function that does not vanish at a point `σ` of the component does not vanish at some conjugate of some
point of the orbit. -/
theorem transfer [CompactSpace G] {Λ : Subgroup (mcg g)} {ρ σ : Rep g G}
    (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ)))
    {f : Rep g G → ℝ} (hf : f ∈ reg g G) (h0 : f σ ≠ 0) : ∃ h : G, ∃ φ ∈ Λ, f (h • φ • ρ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hfp⟩ := hf
  obtain ⟨I, -, -, hpos, hinv⟩ := exists_mean G
  obtain ⟨q, hq, hq'⟩ := exists_avg I (L := fun h : G => piEnd (Gen g) n (Ad h⁻¹))
    (vf_comp _ vf_Ad_inv) (mul_mem hp hp)
  have hval : ∀ (h : G) (τ : Rep g G), (p * p) (piEnd (Gen g) n (Ad h⁻¹) (tup τ)) =
      f (h⁻¹ • τ) * f (h⁻¹ • τ) := fun h τ => by rw [← tup_conj, Pi.mul_apply, hfp]
  have hinvq : ∀ (k : G) (τ : Rep g G), q (tup (k • τ)) = q (tup τ) := by
    intro k τ
    obtain ⟨F, hF, h1⟩ := hq' (tup (k • τ))
    obtain ⟨F', hF', h2⟩ := hq' (tup τ)
    rw [h1, h2]
    refine hinv k⁻¹ _ _ fun h => ?_
    rw [hF, hF', hval, hval, mul_inv_rev, inv_inv, mul_smul]
  obtain ⟨P, hP⟩ := mem_reg_iff.mp (⟨q, hq, fun _ => rfl⟩ : (fun τ : Rep g G => q (tup τ)) ∈ reg g G)
  have hinvP : IsInvariantPoly (g := g) G P := fun h τ => by rw [← hP, ← hP]; exact hinvq h τ
  have hsub : MulAction.orbit Λ (CharSpace.mk ρ) ⊆ zeroSet P := by
    rintro _ ⟨φ, rfl⟩ τ hτ
    obtain ⟨h, rfl⟩ := CharSpace.mk_eq_mk.mp (hτ : CharSpace.mk τ = CharSpace.mk ((φ : mcg g) • ρ))
    rw [← hP]
    change q (tup (h • (φ : mcg g) • ρ)) = 0
    rw [hinvq]
    obtain ⟨F, hF, h1⟩ := hq' (tup ((φ : mcg g) • ρ))
    rw [h1, show F = 0 by ext h; rw [hF, hval, hcon _ _ φ.2]; simp, map_zero]
  have h1 := hZ P hinvP hsub hσ σ rfl
  rw [← hP] at h1
  obtain ⟨F, hF, h2⟩ := hq' (tup σ)
  have h3 : 0 < I F := by
    refine hpos F (fun h => ?_) ⟨1, ?_⟩
    · rw [hF, hval]; exact mul_self_nonneg _
    · rw [hF, hval, inv_one, one_smul]; exact mul_ne_zero h0 h0
  exact h3.ne' (h2.symm.trans h1)

/-! ### Separation of orbits -/

/-- Invariant polynomials separate the orbits of a linear action of a compact group. -/
theorem exists_invariant_separating [CompactSpace G] {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : G → Module.End ℝ E) (hL : L ∈ vf (contAlg G) (Module.End ℝ E))
    (hmul : ∀ h k y, L (h * k) y = L h (L k y)) (hone : ∀ y, L 1 y = y) {y₀ y₁ : E}
    (hne : ∀ h, L h y₀ ≠ y₁) :
    ∃ q ∈ polyFun E, (∀ h y, q (L h y) = q y) ∧ q y₀ ≠ q y₁ := by
  obtain ⟨I, hI1, hnn, -, hinv⟩ := exists_mean G
  have hL' : (fun h : G => L h⁻¹) ∈ vf (contAlg G) (Module.End ℝ E) :=
    vf_subst (fun h : G => h⁻¹) (fun _ hc => Continuous.comp hc continuous_inv) hL
  have hy : ∀ y, (fun h : G => L h⁻¹ y) ∈ vf (contAlg G) E := fun y =>
    vf_comp (LinearMap.applyₗ y) hL'
  obtain ⟨p, hp, h0, h1⟩ := exists_poly_near (hy y₀) (hy y₁) (fun k k' h => hne (k' * k⁻¹) (by
    rw [hmul, h, ← hmul, mul_inv_cancel, hone])) (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨q, hq, hq'⟩ := exists_avg I hL' hp
  have hmono : ∀ F F' : C(G, ℝ), (∀ x, F x ≤ F' x) → I F ≤ I F' := by
    intro F F' h
    have h2 := hnn (F' - F) fun x => by simpa using h x
    rw [map_sub] at h2; linarith
  have hconst : ∀ r : ℝ, I (r • 1) = r := fun r => by rw [map_smul, hI1]; simp
  refine ⟨q, hq, fun h y => ?_, ?_⟩
  · obtain ⟨F, hF, h2⟩ := hq' (L h y)
    obtain ⟨F', hF', h3⟩ := hq' y
    rw [h2, h3]
    refine hinv h⁻¹ _ _ fun k => ?_
    rw [hF, hF', mul_inv_rev, inv_inv, hmul]
  · obtain ⟨F, hF, h2⟩ := hq' y₀
    obtain ⟨F', hF', h3⟩ := hq' y₁
    have h4 : I F ≤ 1 / 4 := by
      rw [← hconst (1 / 4)]
      refine hmono _ _ fun x => ?_
      have := (abs_lt.mp (h0 x)).2
      rw [hF]; simp; linarith
    have h5 : 3 / 4 ≤ I F' := by
      rw [← hconst (3 / 4)]
      refine hmono _ _ fun x => ?_
      have := (abs_lt.mp (h1 x)).1
      rw [hF']; simp; linarith
    rw [h2, h3]
    intro h; linarith

/-- Polynomial class functions separate a point from a closed normal subgroup. -/
theorem exists_classFunction [CompactSpace G] (H : Subgroup G) [H.Normal] (hH : IsClosed (H : Set G))
    {h₀ : G} (hh : h₀ ∉ H) :
    ∃ q ∈ polyFun (Mat n), (∀ a k : G, q (toMat (a * k * a⁻¹)) = q (toMat k)) ∧
      (∀ k ∈ H, q (toMat k) = 0) ∧ q (toMat h₀) ≠ 0 := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨I, hI1, hnn, -, hinv⟩ := exists_mean G
  obtain ⟨J, hJ1, hnn', -, hinv'⟩ := exists_mean H
  have hmono : ∀ F F' : C(G, ℝ), (∀ x, F x ≤ F' x) → I F ≤ I F' := by
    intro F F' h
    have h2 := hnn (F' - F) fun x => by simpa using h x
    rw [map_sub] at h2; linarith
  have hmono' : ∀ F F' : C(H, ℝ), (∀ x, F x ≤ F' x) → J F ≤ J F' := by
    intro F F' h
    have h2 := hnn' (F' - F) fun x => by simpa using h x
    rw [map_sub] at h2; linarith
  have hconst : ∀ r : ℝ, I (r • 1) = r := fun r => by rw [map_smul, hI1]; simp
  have hconst' : ∀ r : ℝ, J (r • 1) = r := fun r => by rw [map_smul, hJ1]; simp
  have hcH : (fun k : H => toMat (k : G)) ∈ vf (contAlg H) (Mat n) :=
    vf_subst (fun k : H => (k : G)) (fun _ hc => Continuous.comp hc continuous_subtype_val) vf_toMat
  have hcGH : (fun k : G × H => toMat (k.1⁻¹ * h₀ * k.1 * (k.2 : G))) ∈ vf (contAlg (G × H)) (Mat n) :=
    vf_subst (fun k : G × H => k.1⁻¹ * h₀ * k.1 * (k.2 : G))
      (fun _ hc => Continuous.comp hc (by fun_prop)) vf_toMat
  obtain ⟨p, hp, h0, h1⟩ := exists_poly_near hcH hcGH (fun k k' h => hh (by
    have h2 : (k : G) = k'.1⁻¹ * h₀ * k'.1 * (k'.2 : G) := toMat_injective h
    have h3 : k'.1⁻¹ * h₀ * k'.1 ∈ H := by
      rw [← mul_inv_eq_iff_eq_mul] at h2
      rw [← h2]; exact mul_mem k.2 (inv_mem k'.2.2)
    have h4 := Subgroup.Normal.conj_mem inferInstance _ h3 k'.1
    simpa [mul_assoc] using h4)) (show (0 : ℝ) < 1 / 4 by norm_num)
  -- average over right translations by `H`
  obtain ⟨p₁, hp₁, hp₁'⟩ := exists_avg J (L := fun k : H => LinearMap.mulRight ℝ (toMat (k : G)))
    (vf_comp (LinearMap.mul ℝ (Mat n)).flip hcH) hp
  have hp1 : ∀ k : G, ∃ F : C(H, ℝ), (∀ η : H, F η = p (toMat (k * (η : G)))) ∧ p₁ (toMat k) = J F :=
    fun k => hp₁' (toMat k)
  have hpH : ∀ k ∈ H, p₁ (toMat k) = p₁ (toMat (1 : G)) := by
    intro k hk
    obtain ⟨F, hF, h2⟩ := hp1 k
    obtain ⟨F', hF', h3⟩ := hp1 1
    rw [h2, h3]
    refine hinv' ⟨k, hk⟩ _ _ fun η => ?_
    rw [hF, hF']; simp
  -- average over conjugation
  obtain ⟨p₂, hp₂, hp₂'⟩ := exists_avg I vf_Ad_inv hp₁
  have hAd : ∀ a k : G, Ad a⁻¹ (toMat k) = toMat (a⁻¹ * k * a) := fun a k => by
    simp [Ad_apply, toMat_inv]
  refine ⟨p₂ - algebraMap ℝ _ (p₁ (toMat (1 : G))), sub_mem hp₂ (Subalgebra.algebraMap_mem _ _),
    fun a k => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨F, hF, h2⟩ := hp₂' (toMat (a * k * a⁻¹))
    obtain ⟨F', hF', h3⟩ := hp₂' (toMat k)
    simp only [Pi.sub_apply, h2, h3]
    congr 1
    refine hinv a⁻¹ _ _ fun h => ?_
    rw [hF, hF', hAd, hAd]
    congr 2; group
  · obtain ⟨F, hF, h2⟩ := hp₂' (toMat k)
    have h3 : F = p₁ (toMat (1 : G)) • 1 := by
      ext a
      rw [hF, hAd, hpH _ (by simpa using Subgroup.Normal.conj_mem inferInstance _ hk a⁻¹)]; simp
    simp only [Pi.sub_apply, h2, h3, hconst]
    simp [Pi.algebraMap_apply]
  · obtain ⟨F, hF, h2⟩ := hp₂' (toMat h₀)
    have h3 : 3 / 4 ≤ I F := by
      rw [← hconst (3 / 4)]
      refine hmono _ _ fun a => ?_
      rw [hF, hAd]
      obtain ⟨F', hF', h4⟩ := hp1 (a⁻¹ * h₀ * a)
      rw [h4]
      have h5 : 3 / 4 ≤ J F' := by
        rw [← hconst' (3 / 4)]
        refine hmono' _ _ fun η => ?_
        have h6 := (abs_lt.mp (h1 (a, η))).1
        have h7 : ((3 / 4 : ℝ) • (1 : C(H, ℝ))) η = 3 / 4 := by simp
        rw [hF', h7]
        change -(1 / 4) < p (toMat (a⁻¹ * h₀ * a * (η : G))) - 1 at h6
        linarith
      simpa using h5
    have h4 : p₁ (toMat (1 : G)) ≤ 1 / 4 := by
      obtain ⟨F', hF', h4⟩ := hp1 1
      rw [h4, ← hconst' (1 / 4)]
      refine hmono' _ _ fun η => ?_
      have := (abs_lt.mp (h0 η)).2
      rw [hF']; simp; linarith
    simp only [Pi.sub_apply, h2, Pi.algebraMap_apply]
    intro h
    have h5 : I F - p₁ (toMat (1 : G)) = 0 := h
    linarith

end GoldmanDenseOrbits.Necessity

namespace GoldmanDenseOrbits

open Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- Invariant polynomials separate characters, and polynomial class functions separate points from closed
normal subgroups. -/
theorem polynomialFacts (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    PolynomialFacts g G := by
  have : CompactSpace G := compactSpace_of_isClosed hG
  constructor
  · intro ρ σ hne
    obtain ⟨q, hq, hinv, h1⟩ := exists_invariant_separating (G := G)
      (fun h => piEnd (Gen g) n (Ad h)) (vf_comp _ vf_Ad)
      (fun h k y => by ext1 s; simp [Ad_mul]) (fun y => by ext1 s; simp)
      (y₀ := tup ρ) (y₁ := tup σ) (fun h h2 => hne (by
        rw [← tup_conj] at h2
        have h3 : h • ρ = σ := Rep.ext fun s => toMat_injective (congrFun h2 s)
        rw [← h3, CharSpace.mk_smul]))
    obtain ⟨P, hP⟩ := mem_reg_iff.mp (⟨q, hq, fun _ => rfl⟩ : (fun τ : Rep g G => q (tup τ)) ∈ reg g G)
    refine ⟨P, fun h τ => ?_, ?_⟩
    · rw [← hP, ← hP]; change q (tup (h • τ)) = _; rw [tup_conj, hinv]
    · rw [← hP, ← hP]; exact h1
  · intro H hN hH h hh
    obtain ⟨q, hq, h1, h2, h3⟩ := exists_classFunction H hH hh
    obtain ⟨P, hP⟩ := exists_mvPolynomial (matCoord (n := n)) _ mat_expand hq
    refine ⟨P, fun a k => ?_, fun k hk => ?_, ?_⟩
    · rw [matCoords_eq, matCoords_eq, hP, hP, h1]
    · rw [matCoords_eq, hP, h2 k hk]
    · rw [matCoords_eq, hP]; exact h3

end GoldmanDenseOrbits
