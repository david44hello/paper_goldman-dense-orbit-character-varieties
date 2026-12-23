-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.TwistFamily
public import GoldmanDenseOrbits.Span.InvariantPoly

/-!
# Families of representations obtained by twisting

`IsGoodFamily ρ U φ`: the family `φ` over the convex open set `U` has analytic algebraic entries, and for a
dense set of parameters `φ t` lies in the mapping class orbit of `ρ` with all tangent cocycles in
`twistDist`. The extension theorem adds the parameters of one more twist. A polynomial that vanishes on
the extended family vanishes on the images of the old one under all powers of the Dehn twist.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Operator

namespace GoldmanDenseOrbits.Span

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Values on words -/

theorem isAlgAnalytic_lift {ι κ : Type} [Fintype ι] {U : Set (ι → ℝ)} {a : (ι → ℝ) → κ → G}
    (h : ∀ e i j, IsAlgAnalytic U fun x => toMat (a x e) i j) (w : FreeGroup κ) :
    ∀ i j, IsAlgAnalytic U fun x => toMat (FreeGroup.lift (a x) w) i j := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro i j
    simp only [map_one]
    exact IsAlgAnalytic.const _
  | of e =>
    intro i j
    simp only [FreeGroup.lift_apply_of]
    exact h e i j
  | inv_of e he =>
    intro i j
    simp only [map_inv, toMat_inv, Matrix.star_apply]
    exact (he j i).conj
  | mul x y hx hy =>
    intro i j
    simp only [map_mul, toMat_mul, Matrix.mul_apply]
    exact IsAlgAnalytic.sum _ fun k _ => (hx i k).mul (hy k j)

/-- A representation is computed from its values on the images of the generators. -/
theorem val_eq_lift (ψ : mcg g) (σ : Rep g G) (s : Gen g) :
    σ.val s = FreeGroup.lift (fun e => σ.ev (mcgAct ψ (PresentedGroup.of e)))
      (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)) := by
  have h1 : (fun e => σ.ev (mcgAct ψ (PresentedGroup.of e))) = (ψ⁻¹ • σ).val := by
    funext e
    rw [← ev_inv_smul, ev_of]
  rw [h1]
  change _ = (ψ⁻¹ • σ).hom _
  rw [← Rep.hom_mcg, smul_inv_smul, Rep.hom_of]

theorem ev_eq_lift (ψ : mcg g) (σ : Rep g G) (w : FreeGroup (Gen g)) :
    σ.ev (PresentedGroup.mk {relator g} w) =
      FreeGroup.lift (fun e => σ.ev (mcgAct ψ (PresentedGroup.of e)))
        (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) w) := by
  have h1 : (fun e => σ.ev (mcgAct ψ (PresentedGroup.of e))) = (ψ⁻¹ • σ).val := by
    funext e
    rw [← ev_inv_smul, ev_of]
  rw [h1, ev_mk]
  change _ = (ψ⁻¹ • σ).hom _
  rw [← Rep.hom_mcg, smul_inv_smul]

theorem isAlgAnalytic_ev {ι : Type} [Fintype ι] {U : Set (ι → ℝ)} {φ : (ι → ℝ) → Rep g G}
    (h : ∀ s i j, IsAlgAnalytic U fun t => toMat ((φ t).val s) i j) (x : SurfaceGroup g) (i j : Fin n) :
    IsAlgAnalytic U fun t => toMat ((φ t).ev x) i j := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  simp only [ev_mk]
  exact isAlgAnalytic_lift h w i j

/-- A polynomial in the coordinates along an analytic algebraic family. -/
theorem isAlgAnalytic_eval {ι : Type} [Fintype ι] {U : Set (ι → ℝ)} {φ : (ι → ℝ) → Rep g G}
    (h : ∀ s i j, IsAlgAnalytic U fun t => toMat ((φ t).val s) i j)
    (p : MvPolynomial (Coord g n) ℝ) :
    IsAlgAnalytic U fun t => ((MvPolynomial.eval (coords (φ t)) p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using IsAlgAnalytic.ofReal r
  | add p q hp hq =>
    simp only [map_add, Complex.ofReal_add]
    exact hp.add hq
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.eval_X, Complex.ofReal_mul]
    refine hp.mul ?_
    obtain ⟨s, i, j, _ | _⟩ := x
    · exact (h s i j).re
    · exact (h s i j).im

/-! ### Good families -/

section Families

variable [NeZero g]

/-- The representation `φ t` lies in the orbit of `ρ`, and the tangent cocycles of the family at `t` lie in
`twistDist`. -/
structure IsPt (ρ : Rep g G) {ι : Type} (φ : (ι → ℝ) → Rep g G) (t : ι → ℝ) : Prop where
  orbit : ∃ χ : mcg g, φ t = χ • ρ
  tangent : ∀ (e : ι → ℝ) (v : Z1 (φ t)), IsTangent (fun s : ℝ => φ (t + s • e)) (φ t) v →
    v ∈ twistDist (φ t)

/-- A family of twists of `ρ`. -/
structure IsGoodFamily (ρ : Rep g G) {ι : Type} [Fintype ι] (U : Set (ι → ℝ))
    (φ : (ι → ℝ) → Rep g G) : Prop where
  isOpen : IsOpen U
  convex : Convex ℝ U
  nonempty : U.Nonempty
  entries : ∀ s i j, IsAlgAnalytic U fun t => toMat ((φ t).val s) i j
  dense : ∀ O : Set (ι → ℝ), IsOpen O → (O ∩ U).Nonempty → ∃ t ∈ O ∩ U, IsPt ρ φ t

/-- The constant family. -/
theorem isGoodFamily_const (ρ : Rep g G) :
    IsGoodFamily ρ (univ : Set (Fin 0 → ℝ)) fun _ => ρ where
  isOpen := isOpen_univ
  convex := convex_univ
  nonempty := univ_nonempty
  entries s i j := IsAlgAnalytic.const _
  dense O _ hne := by
    obtain ⟨t, ht⟩ := hne
    refine ⟨t, ht, ⟨1, (one_smul _ _).symm⟩, fun e v hv => ?_⟩
    have h1 : v = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      have h2 := (hv.2 x).unique (hasDerivAt_const (0 : ℝ) (toMat (ρ.ev x)))
      refine mul_toMat_cancel (ρ.ev x) (h2.trans ?_)
      simp
    rw [h1]
    exact Submodule.zero_mem _

/-- Holonomies along curves at the points of the orbit are generic. -/
theorem IsPt.isGenericElt {ρ : Rep g G} (hρ : IsGoodRep ρ) {ι : Type} {φ : (ι → ℝ) → Rep g G}
    {t : ι → ℝ} (h : IsPt ρ φ t) (ψ : mcg g) : IsGenericElt ((φ t).ev (curve ψ)) := by
  obtain ⟨χ, hχ⟩ := h.orbit
  have h1 : (φ t).ev (curve ψ) = ρ.ev (curve (χ⁻¹ * ψ)) := by
    rw [hχ, ← mcgAct_curve, ← ev_inv_smul, inv_inv]
  rw [h1]
  exact (hρ.pair _).left

open Classical in
/-- The family twisted along the curve of `ψ` by the elements `Z x`. -/
def extendFamily {ι J : Type} (ψ : mcg g) (φ : (ι → ℝ) → Rep g G) (Z : (ι ⊕ J → ℝ) → G)
    (x : ι ⊕ J → ℝ) : Rep g G :=
  if h : Z x ∈ Subgroup.centralizer {(φ (x ∘ Sum.inl)).ev (curve ψ)} then
    twistBy ψ (φ (x ∘ Sum.inl)) ⟨Z x, h⟩ else φ (x ∘ Sum.inl)

theorem extendFamily_ev {ι J : Type} (ψ : mcg g) (φ : (ι → ℝ) → Rep g G) (Z : (ι ⊕ J → ℝ) → G)
    {x : ι ⊕ J → ℝ}
    (h : Z x * (φ (x ∘ Sum.inl)).ev (curve ψ) = (φ (x ∘ Sum.inl)).ev (curve ψ) * Z x) (e : Gen g) :
    (extendFamily ψ φ Z x).ev (mcgAct ψ (PresentedGroup.of e)) =
      if e = (0, true) then (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e)) * Z x
      else (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e)) := by
  rw [extendFamily, dite_eq_left (Subgroup.mem_centralizer_singleton_iff.mpr h), twistBy_ev]

/-- When the twisting element is a power of the holonomy, the result is the image under a power of the
Dehn twist. -/
theorem extendFamily_eq_smul {ι J : Type} (ψ : mcg g) (φ : (ι → ℝ) → Rep g G)
    (Z : (ι ⊕ J → ℝ) → G) {x : ι ⊕ J → ℝ} {q : ℤ}
    (h : Z x = (φ (x ∘ Sum.inl)).ev (curve ψ) ^ q) :
    extendFamily ψ φ Z x = twist ψ ^ (-q) • φ (x ∘ Sum.inl) := by
  refine rep_ext ψ fun e => ?_
  rw [extendFamily_ev ψ φ Z (by rw [h]; exact ((Commute.refl _).zpow_left q).eq), twist_zpow_smul,
    twistBy_ev, h]
  rfl

theorem analyticAt_line {ι : Type} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (ι → ℝ) → F} {x : ι → ℝ} (h : AnalyticAt ℝ f x) (e : ι → ℝ) :
    AnalyticAt ℝ (fun s : ℝ => f (x + s • e)) 0 := by
  have h1 : AnalyticAt ℝ (fun s : ℝ => x + s • e) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact AnalyticAt.comp (g := f) (f := fun s : ℝ => x + s • e) (by simpa using h) h1

theorem tendsto_line {ι : Type} [Fintype ι] (x e : ι → ℝ) :
    Tendsto (fun s : ℝ => x + s • e) (𝓝 0) (𝓝 x) := by
  have h1 : Continuous fun s : ℝ => x + s • e := by fun_prop
  have h2 := h1.tendsto 0
  simpa using h2

/-- The tangent cocycles of the extended family at the points where the twisting element is a power of the
holonomy. -/
theorem isPt_extendFamily (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G) {ρ : Rep g G}
    {ι J : Type} [Fintype ι] [Fintype J] {U : Set (ι → ℝ)} (hU : IsOpen U) {φ : (ι → ℝ) → Rep g G}
    (hφ : ∀ s i j, IsAlgAnalytic U fun t => toMat ((φ t).val s) i j) (ψ : mcg g)
    {Z : (ι ⊕ J → ℝ) → G}
    (hZ : ∀ i j, IsAlgAnalytic {x : ι ⊕ J → ℝ | x ∘ Sum.inl ∈ U} fun x => toMat (Z x) i j)
    (hZc : ∀ x : ι ⊕ J → ℝ, x ∘ Sum.inl ∈ U →
      Z x * (φ (x ∘ Sum.inl)).ev (curve ψ) = (φ (x ∘ Sum.inl)).ev (curve ψ) * Z x)
    {x : ι ⊕ J → ℝ} (hx : x ∘ Sum.inl ∈ U) (hpt : IsPt ρ φ (x ∘ Sum.inl)) {q : ℤ}
    (hq : Z x = (φ (x ∘ Sum.inl)).ev (curve ψ) ^ q) : IsPt ρ (extendFamily ψ φ Z) x := by
  refine ⟨?_, fun e v' hv' => ?_⟩
  · obtain ⟨χ, hχ⟩ := hpt.orbit
    exact ⟨twist ψ ^ (-q) * χ, by rw [extendFamily_eq_smul ψ φ Z hq, hχ, mul_smul]⟩
  · let y : ℝ → Rep g G := fun s => φ (x ∘ Sum.inl + s • (e ∘ Sum.inl))
    have hy0 : y 0 = φ (x ∘ Sum.inl) := by simp [y]
    have hyan : ∀ s, AnalyticAt ℝ (fun t => toMat ((y t).val s)) 0 := fun s =>
      analyticAt_line (f := fun t => toMat ((φ t).val s))
        (analyticAt_matrix_iff.mpr fun i j => (hφ s i j).1 _ hx) _
    obtain ⟨v, hv⟩ : ∃ v : Z1 (φ (x ∘ Sum.inl)), IsTangent y (φ (x ∘ Sum.inl)) v := by
      rw [← hy0]
      exact exists_isTangent hC hyan
    have hZan : AnalyticAt ℝ (fun s : ℝ => toMat (Z (x + s • e))) 0 :=
      analyticAt_line (f := fun x => toMat (Z x)) (analyticAt_matrix_iff.mpr fun i j => (hZ i j).1 _ hx) _
    have hcomp : ∀ s : ℝ, (x + s • e) ∘ Sum.inl = x ∘ Sum.inl + s • (e ∘ Sum.inl) := fun s => rfl
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (x + s • e) ∘ Sum.inl ∈ U := by
      simp only [hcomp]
      exact (tendsto_line (x ∘ Sum.inl) (e ∘ Sum.inl)).eventually (hU.eventually_mem hx)
    refine tangent_twist_mem hL hO ψ (y := y) (γ := fun s => extendFamily ψ φ Z (x + s • e))
      (z := fun s => Z (x + s • e)) hZan.differentiableAt.hasDerivAt ?_ ?_ (q := q)
      (by simpa using hq) hv (hpt.tangent _ v hv) hv'
    · filter_upwards [hmem] with s hs
      exact hZc _ hs
    · filter_upwards [hmem] with s hs e'
      exact extendFamily_ev ψ φ Z (hZc _ hs) e'

/-- Two points of a product of coordinate spaces. -/
theorem continuous_elim_left {ι J : Type} (u : J → ℝ) :
    Continuous fun t : ι → ℝ => (Sum.elim t u : ι ⊕ J → ℝ) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => exact continuous_apply i
  | inr j => exact continuous_const

theorem continuous_elim_right {ι J : Type} (t : ι → ℝ) :
    Continuous fun u : J → ℝ => (Sum.elim t u : ι ⊕ J → ℝ) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => exact continuous_const
  | inr j => exact continuous_apply j

/-- A polynomial that vanishes at the twists by a set of elements vanishes at the twists by every
commuting element of its closure. -/
theorem eval_twist_eq_zero_of_closure (ψ : mcg g) (σ : Rep g G) (p : MvPolynomial (Coord g n) ℝ)
    {S : Set G} (hS : ∀ z ∈ S, ∃ γ : Rep g G, MvPolynomial.eval (coords γ) p = 0 ∧
      ∀ e, γ.ev (mcgAct ψ (PresentedGroup.of e)) =
        if e = (0, true) then σ.ev (mcgAct ψ (PresentedGroup.of e)) * z
        else σ.ev (mcgAct ψ (PresentedGroup.of e)))
    {q : ℤ} (hq : σ.ev (curve ψ) ^ q ∈ closure S) :
    MvPolynomial.eval (coords (twist ψ ^ (-q) • σ)) p = 0 := by
  -- the coordinates as a continuous function of the twisting element
  let a : G → Gen g → G := fun z e => if e = (0, true) then σ.ev (mcgAct ψ (PresentedGroup.of e)) * z
    else σ.ev (mcgAct ψ (PresentedGroup.of e))
  have ha : Continuous a := by
    refine continuous_pi fun e => ?_
    simp only [a]
    split_ifs
    · exact continuous_const.mul continuous_id
    · exact continuous_const
  let c : G → Coord g n → ℝ := fun z => coordOf fun s => toMat (FreeGroup.lift (a z)
    (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)))
  have hc : Continuous c := by
    refine continuous_pi fun x => ?_
    obtain ⟨s, i, j, b⟩ := x
    have h1 : Continuous fun z => toMat (FreeGroup.lift (a z)
        (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) i j :=
      (continuous_toMat.comp ((Rep.continuous_lift _).comp ha)).matrix_elem i j
    cases b
    · exact Complex.continuous_re.comp h1
    · exact Complex.continuous_im.comp h1
  have hγ : ∀ (z : G) (γ : Rep g G), (∀ e, γ.ev (mcgAct ψ (PresentedGroup.of e)) = a z e) →
      coords γ = c z := by
    intro z γ h
    rw [coords_eq]
    congr 1
    funext s
    rw [val_eq_lift ψ γ s, funext h]
  have hcl : IsClosed {z | MvPolynomial.eval (c z) p = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const
  have h1 : S ⊆ {z | MvPolynomial.eval (c z) p = 0} := by
    intro z hz
    obtain ⟨γ, hγ0, hγe⟩ := hS z hz
    rw [mem_ofPred_eq, ← hγ z γ hγe, hγ0]
  have h2 : MvPolynomial.eval (c (σ.ev (curve ψ) ^ q)) p = 0 := closure_minimal h1 hcl hq
  rw [← h2, hγ (σ.ev (curve ψ) ^ q)]
  intro e
  rw [twist_zpow_smul, twistBy_ev]
  rfl

/-- **Extension of a good family by one twist.** -/
theorem IsGoodFamily.exists_extension (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {ρ : Rep g G} (hρ : IsGoodRep ρ)
    {ι : Type} [Fintype ι] {U : Set (ι → ℝ)} {φ : (ι → ℝ) → Rep g G} (h : IsGoodFamily ρ U φ)
    (ψ : mcg g) : ∃ (ι' : Type) (_ : Fintype ι') (U' : Set (ι' → ℝ)) (φ' : (ι' → ℝ) → Rep g G),
      IsGoodFamily ρ U' φ' ∧ ∀ p : MvPolynomial (Coord g n) ℝ,
        (∀ x ∈ U', MvPolynomial.eval (coords (φ' x)) p = 0) → ∀ (q : ℤ), ∀ t ∈ U,
          MvPolynomial.eval (coords (twist ψ ^ q • φ t)) p = 0 := by
  obtain ⟨t₀, ⟨-, ht₀⟩, hpt₀⟩ := h.dense univ isOpen_univ (by simpa using h.nonempty)
  obtain ⟨J, _, U₁, Z, hU₁, hU₁c, ht₀U₁, hU₁U, hZ, hZc, hZd⟩ := exists_twist_family hL hG h.isOpen
    (M := fun t => (φ t).ev (curve ψ)) (isAlgAnalytic_ev h.entries _) ht₀ (hpt₀.isGenericElt hρ ψ)
  set U' : Set (ι ⊕ J → ℝ) := {x | x ∘ Sum.inl ∈ U₁} with hU'
  have hinl : Continuous fun x : ι ⊕ J → ℝ => x ∘ Sum.inl :=
    continuous_pi fun i => continuous_apply _
  have hentries₁ : ∀ s i j, IsAlgAnalytic U₁ fun t => toMat ((φ t).val s) i j := fun s i j =>
    (h.entries s i j).mono hU₁U
  have hev : ∀ x ∈ U', ∀ e, (extendFamily ψ φ Z x).ev (mcgAct ψ (PresentedGroup.of e)) =
      if e = (0, true) then (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e)) * Z x
      else (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e)) := fun x hx e =>
    extendFamily_ev ψ φ Z (hZc x hx) e
  have hU'o : IsOpen U' := hU₁.preimage hinl
  refine ⟨ι ⊕ J, inferInstance, U', extendFamily ψ φ Z, ⟨hU'o, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hU₁c.linear_preimage (LinearMap.funLeft ℝ ℝ (Sum.inl : ι → ι ⊕ J))
  · exact ⟨Sum.elim t₀ 0, by simpa [hU'] using ht₀U₁⟩
  · intro s i j
    have h1 : ∀ e i j, IsAlgAnalytic U' fun x =>
        toMat (if e = ((0 : Fin g), true) then
          (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e)) * Z x
          else (φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e))) i j := by
      intro e i j
      have h2 : ∀ i j, IsAlgAnalytic U' fun x : ι ⊕ J → ℝ =>
          toMat ((φ (x ∘ Sum.inl)).ev (mcgAct ψ (PresentedGroup.of e))) i j := fun i j =>
        (isAlgAnalytic_ev hentries₁ _ i j).comp_embedding Sum.inl Sum.inl_injective fun x hx => hx
      split_ifs
      · simp only [toMat_mul, Matrix.mul_apply]
        exact IsAlgAnalytic.sum _ fun k _ => (h2 i k).mul (hZ k j)
      · exact h2 i j
    refine (isAlgAnalytic_lift h1 (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))
      i j).congr hU'o fun x hx => ?_
    rw [val_eq_lift ψ (extendFamily ψ φ Z x) s, funext (hev x hx)]
  · rintro O hO' ⟨x₀, hx₀O, hx₀⟩
    obtain ⟨t, ⟨htO, htU₁⟩, hpt⟩ : ∃ t ∈ {t | (Sum.elim t (x₀ ∘ Sum.inr) : ι ⊕ J → ℝ) ∈ O} ∩ U₁,
        IsPt ρ φ t := by
      obtain ⟨t, ⟨h1, -⟩, h2⟩ := h.dense
        ({t | (Sum.elim t (x₀ ∘ Sum.inr) : ι ⊕ J → ℝ) ∈ O} ∩ U₁)
        ((hO'.preimage (continuous_elim_left _)).inter hU₁)
        ⟨x₀ ∘ Sum.inl, ⟨by simpa [Sum.elim_comp_inl_inr] using hx₀O, hx₀⟩, hU₁U hx₀⟩
      exact ⟨t, h1, h2⟩
    obtain ⟨u, huO, hu⟩ := (hZd t htU₁ (hpt.isGenericElt hρ ψ)).1.exists_mem_open
      (hO'.preimage (continuous_elim_right t)) ⟨x₀ ∘ Sum.inr, htO⟩
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp huO
    refine ⟨Sum.elim t u, ⟨hu, by simpa [hU'] using htU₁⟩, ?_⟩
    exact isPt_extendFamily hL hO hC hU₁ hentries₁ ψ hZ hZc (by simpa using htU₁)
      (by simpa using hpt) (q := q) (by simpa using hq.symm)
  · intro p hp q
    -- first at the points of the orbit in `U₁`
    have h1 : ∀ t ∈ U₁, IsPt ρ φ t → MvPolynomial.eval (coords (twist ψ ^ q • φ t)) p = 0 := by
      intro t ht hpt
      have h2 := (hZd t ht (hpt.isGenericElt hρ ψ)).2
      have h3 := eval_twist_eq_zero_of_closure ψ (φ t) p
        (S := Set.range fun u : J → ℝ => Z (Sum.elim t u)) ?_ (q := -q)
        (h2 (Subgroup.zpow_mem_zpowers _ _))
      · rwa [neg_neg] at h3
      · rintro _ ⟨u, rfl⟩
        have hx : (Sum.elim t u : ι ⊕ J → ℝ) ∈ U' := by simpa [hU'] using ht
        exact ⟨_, hp _ hx, fun e => by simpa using hev _ hx e⟩
    obtain ⟨p', hp'⟩ := exists_poly_smul (twist ψ ^ q) p
    simp only [← hp'] at h1 ⊢
    -- then on `U₁` by density, and on `U` by analyticity
    have han : AnalyticOnNhd ℝ (fun t => ((MvPolynomial.eval (coords (φ t)) p' : ℝ) : ℂ)) U :=
      (isAlgAnalytic_eval h.entries p').1
    have h2 : ∀ t ∈ U₁, ((MvPolynomial.eval (coords (φ t)) p' : ℝ) : ℂ) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨t, ht, hne⟩ := hcon
      have h3 : ∀ᶠ t' in 𝓝 t, ((MvPolynomial.eval (coords (φ t')) p' : ℝ) : ℂ) ≠ 0 ∧ t' ∈ U₁ :=
        ((han t (hU₁U ht)).continuousAt.eventually_ne hne).and (hU₁.eventually_mem ht)
      obtain ⟨O, hO1, hO2, hO3⟩ := _root_.mem_nhds_iff.mp h3
      obtain ⟨t', ⟨h4, -⟩, h5⟩ := h.dense O hO2 ⟨t, hO3, hU₁U ht⟩
      refine (hO1 h4).1 ?_
      rw [h1 t' (hO1 h4).2 h5, Complex.ofReal_zero]
    have h3 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero h.convex.isPreconnected ht₀
      (by filter_upwards [hU₁.mem_nhds ht₀U₁] with t ht; exact h2 t ht)
    intro t ht
    exact Complex.ofReal_eq_zero.mp (h3 ht)

end Families

end GoldmanDenseOrbits.Span
