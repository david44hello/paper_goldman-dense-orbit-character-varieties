-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Coh
public import GoldmanDenseOrbits.Necessity.Projector

/-!
# Infinitesimal twists as products of finite maps

For a curve `c = ψ(a_1)` the operator `N_c` is `- β_c ∘ e_c`, where `e_c u` is the projection of `u(c)` to the
fixed Lie space of the holonomy and `β_c X` is the class of the cocycle of the twist in the direction `X`.
The finite maps `e_c' ∘ β_c` are regular functions of the representation, up to nonzero factors.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Module

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} [NeZero g] {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The cocycle of a twist -/

section Deriv

open scoped Matrix.Norms.Operator

theorem hasDerivAt_conj_exp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (B B' X : R) :
    HasDerivAt (fun t : ℝ => B * NormedSpace.exp (t • X) * B') (B * X * B') 0 := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  exact (h1.const_mul B).mul_const B'

theorem hasDerivAt_conj_exp_entry (B B' X : Mat n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (B * NormedSpace.exp (t • X) * B') i j) ((B * X * B') i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => B * NormedSpace.exp (t • X) * B') (B * X * B') 0 :=
    hasDerivAt_conj_exp B B' X
  let L : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

end Deriv

theorem twistBy_ev (ψ : mcg g) (τ : Rep g G) (z : Subgroup.centralizer {τ.ev (curve ψ)}) (s : Gen g) :
    (twistBy ψ τ z).ev (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) =
      Function.update (ψ⁻¹ • τ).val (0, true) ((ψ⁻¹ • τ).val (0, true) * (z : G)) s := by
  rw [twistBy, Rep.ev_mk, Rep.hom_mcg]
  have h1 : ((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)) =
      FreeGroup.of s := (ψ : MulAut (FreeGroup (Gen g))).symm_apply_apply _
  rw [h1, Rep.hom_of]
  rfl

omit [NeZero g] in
theorem ev_word_smul (ψ : mcg g) (τ : Rep g G) (w : FreeGroup (Gen g)) :
    τ.ev (word ((ψ : MulAut (FreeGroup (Gen g))) w)) = (ψ⁻¹ • τ).hom w := by
  rw [Rep.ev_mk, hom_inv_smul]

/-- The values of the twist cocycle on the generators `ψ(s)`. -/
def twVal (τ : Rep g G) (ψ : mcg g) (X : Mat n) : Gen g → Mat n :=
  Pi.single (0, true) (Ad ((ψ⁻¹ • τ).val (0, true)) X)

/-- The cocycle of the twist along `ψ(a_1)` in the direction `X`. -/
theorem exists_twC (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ) (ψ : mcg g) {X : Mat n}
    (hX : X ∈ fixAlg (τ.ev (curve ψ))) : ∃ u : Z1 τ,
      (∀ s, u.1 (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) = twVal τ ψ X s) ∧
      ∀ v : Z1 τ, omega τ u.1 v.1 = - ip X (v.1 (curve ψ)) := by
  obtain ⟨u, h1, h2⟩ := hO.twist ψ X hX
  refine ⟨u, fun s => ?_, h2⟩
  have hX' := mem_fixAlg.mp hX
  choose k hk using (hL.mem_iff X).mp hX'.1
  have hcomm : ∀ t, k t ∈ Subgroup.centralizer {τ.ev (curve ψ)} := by
    intro t
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h3 : Commute X (toMat (τ.ev (curve ψ))) := by
      change X * toMat _ = toMat _ * X
      conv_lhs => rw [← hX'.2]
      rw [Ad_apply, mul_assoc _ (star (toMat _)), star_mul_toMat, mul_one]
    have h4 : Commute (toMat (k t)) (toMat (τ.ev (curve ψ))) := by
      rw [hk]; exact mat_commute_exp (h3.smul_left t)
    exact Subtype.ext (Subtype.ext h4.eq)
  have h3 := h1 (fun t => ⟨k t, hcomm t⟩) hk (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)))
  ext i j
  refine (h3 i j).unique ?_
  have h5 : ∀ t, (twistBy ψ τ ⟨k t, hcomm t⟩).ev
      (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) =
        Function.update (ψ⁻¹ • τ).val (0, true) ((ψ⁻¹ • τ).val (0, true) * k t) s := fun t =>
    twistBy_ev ψ τ ⟨k t, hcomm t⟩ s
  simp only [h5]
  rw [ev_word_smul, Rep.hom_of]
  rcases eq_or_ne s (0, true) with rfl | hs
  · simp only [Function.update_self, toMat_mul, hk, twVal, Pi.single_eq_same]
    exact hasDerivAt_conj_exp_entry _ _ _ i j
  · simp only [Function.update_of_ne hs, toMat_mul_star, twVal, Pi.single_eq_of_ne hs]
    exact hasDerivAt_const _ _

variable (hL : LieFacts G) {τ : Rep g G} (hO : OmegaFacts τ)

theorem twVal_add (τ : Rep g G) (ψ : mcg g) (X Y : Mat n) : twVal τ ψ (X + Y) = twVal τ ψ X + twVal τ ψ Y := by
  rw [twVal, map_add, Pi.single_add]; rfl

theorem twVal_smul (τ : Rep g G) (ψ : mcg g) (r : ℝ) (X : Mat n) : twVal τ ψ (r • X) = r • twVal τ ψ X := by
  rw [twVal, map_smul, Pi.single_smul]; rfl

/-- The cocycle of the twist, linear in the direction. -/
def twC (ψ : mcg g) : fixAlg (τ.ev (curve ψ)) →ₗ[ℝ] Z1 τ where
  toFun X := (exists_twC hL hO ψ X.2).choose
  map_add' X Y := Z1.ext_gen ψ fun s => by
    rw [(exists_twC hL hO ψ (X + Y).2).choose_spec.1 s, Submodule.coe_add, twVal_add]
    exact (congrArg₂ (· + ·) ((exists_twC hL hO ψ X.2).choose_spec.1 s)
      ((exists_twC hL hO ψ Y.2).choose_spec.1 s)).symm
  map_smul' r X := Z1.ext_gen ψ fun s => by
    rw [(exists_twC hL hO ψ (r • X).2).choose_spec.1 s, Submodule.coe_smul, twVal_smul]
    exact (congrArg (r • ·) ((exists_twC hL hO ψ X.2).choose_spec.1 s)).symm

theorem twC_gen (ψ : mcg g) (X : fixAlg (τ.ev (curve ψ))) (s : Gen g) :
    (twC hL hO ψ X).1 (word ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) = twVal τ ψ X s :=
  (exists_twC hL hO ψ X.2).choose_spec.1 s

theorem omega_twC (ψ : mcg g) (X : fixAlg (τ.ev (curve ψ))) (v : Z1 τ) :
    omega τ (twC hL hO ψ X).1 v.1 = - ip X (v.1 (curve ψ)) := (exists_twC hL hO ψ X.2).choose_spec.2 v

/-- The value of the twist cocycle on a word. -/
theorem twC_word (ψ : mcg g) (X : fixAlg (τ.ev (curve ψ))) (w : FreeGroup (Gen g)) :
    (twC hL hO ψ X).1 (word w) =
      fox (ψ⁻¹ • τ) (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) w) (twVal τ ψ X) := by
  have h1 := Z1.eq_fox (twC hL hO ψ X) ψ (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) w)
  have h2 : (ψ : MulAut (FreeGroup (Gen g))) (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) w) = w :=
    (ψ : MulAut (FreeGroup (Gen g))).apply_symm_apply _
  rw [h2] at h1
  rw [h1]
  congr 1
  ext1 s
  exact twC_gen hL hO ψ X s

/-! ### The finite maps -/

/-- `β_c X`: the class of the twist cocycle in the direction of the projection of `X`. -/
def betaT (ψ : mcg g) : Mat n →ₗ[ℝ] H1 τ :=
  (B1 τ).mkQ ∘ₗ twC hL hO ψ ∘ₗ projTo (fixAlg (τ.ev (curve ψ)))

theorem betaT_apply (ψ : mcg g) (X : Mat n) :
    betaT hL hO ψ X = (B1 τ).mkQ (twC hL hO ψ (projTo (fixAlg (τ.ev (curve ψ))) X)) := rfl

/-- The value at the curve `ψ(a_1)`, projected to the fixed Lie space. -/
def valProj (τ : Rep g G) (ψ : mcg g) : Z1 τ →ₗ[ℝ] Mat n where
  toFun u := orthProj (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ))
  map_add' _ _ := map_add (orthProj _) _ _
  map_smul' r _ := map_smul (orthProj _) r _

theorem Ad_inv_of_fix {h : G} {X : Mat n} (hX : Ad h X = X) : Ad h⁻¹ X = X := by
  conv_lhs => rw [← hX, Ad_inv_Ad]

omit [NeZero g] in
theorem orthProj_fix_coboundary (h : G) (X : Mat n) : orthProj (fixAlg h) (Ad h X - X) = 0 :=
  orthProj_of_perp fun Y hY => by
    rw [ip_sub_left, ip_Ad_left, Ad_inv_of_fix (mem_fixAlg.mp hY).2, sub_self]

/-- `e_c u`: the projection of `u(c)`, on cohomology. -/
def eT (τ : Rep g G) (ψ : mcg g) : H1 τ →ₗ[ℝ] Mat n := (B1 τ).liftQ (valProj τ ψ) fun u hu => by
  obtain ⟨X, -, h⟩ := hu
  change orthProj _ (u.1 _) = 0
  rw [h, orthProj_fix_coboundary]

theorem eT_mk (ψ : mcg g) (u : Z1 τ) :
    eT τ ψ ((B1 τ).mkQ u) = orthProj (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ)) := rfl

/-- The infinitesimal twist. -/
def NT (ψ : mcg g) : Module.End ℝ (H1 τ) := -(betaT hL hO ψ ∘ₗ eT τ ψ)

theorem NT_mk (ψ : mcg g) (u : Z1 τ) : NT hL hO ψ ((B1 τ).mkQ u) =
    -(B1 τ).mkQ (twC hL hO ψ (projTo (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ)))) := by
  change -(betaT hL hO ψ (eT τ ψ _)) = _
  rw [eT_mk, betaT_apply]
  congr 3
  exact Subtype.ext (orthProj_of_mem (orthProj_mem _ _))

omit [NeZero g] in
theorem mkQ_eq_iff {u v : Z1 τ} : (B1 τ).mkQ u = (B1 τ).mkQ v ↔ u - v ∈ B1 τ :=
  Submodule.Quotient.eq _

theorem omega_NT (ψ : mcg g) {u u' : Z1 τ} (h : (B1 τ).mkQ u' = NT hL hO ψ ((B1 τ).mkQ u)) (v : Z1 τ) :
    omega τ u'.1 v.1 = ip (orthProj (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ))) (v.1 (curve ψ)) := by
  set X := projTo (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ))
  rw [NT_mk, ← map_neg, mkQ_eq_iff] at h
  have h1 := hO.left _ h v
  have h2 : omega τ (u' - -twC hL hO ψ X).1 v.1 = omega τ u'.1 v.1 + omega τ (twC hL hO ψ X).1 v.1 := by
    rw [sub_neg_eq_add]; exact omega_add_left τ _ _ _
  rw [h2, omega_twC] at h1
  have h3 : (X : Mat n) = orthProj (fixAlg (τ.ev (curve ψ))) (u.1 (curve ψ)) := rfl
  rw [← h3]; linarith

theorem isInfTwist_NT (ψ : mcg g) : IsInfTwist τ (curve ψ) (NT hL hO ψ) := by
  intro u u' v h P hP hP'
  rw [omega_NT hL hO ψ h, orthProj_unique hP hP']

/-- Where `ω` is nondegenerate, the infinitesimal twist is unique. -/
theorem eq_NT (hnd : Nondeg τ) {ψ : mcg g} {N : Module.End ℝ (H1 τ)} (hN : IsInfTwist τ (curve ψ) N) :
    N = NT hL hO ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := (B1 τ).mkQ_surjective x
  obtain ⟨a, ha⟩ := (B1 τ).mkQ_surjective (N ((B1 τ).mkQ u))
  obtain ⟨b, hb⟩ := (B1 τ).mkQ_surjective (NT hL hO ψ ((B1 τ).mkQ u))
  rw [← ha, ← hb, mkQ_eq_iff]
  refine hnd _ fun v => ?_
  have h1 := hN u a v ha _ (orthProj_mem _ _) fun Y hY => ip_sub_orthProj _ _ hY
  have h2 := omega_NT hL hO ψ hb v
  have h3 : omega τ (a - b).1 v.1 = omega τ a.1 v.1 - omega τ b.1 v.1 := by
    have h4 := omega_add_left τ (a - b).1 b.1 v.1
    rw [show (a - b).1 + b.1 = a.1 by ext1 x; simp] at h4
    linarith
  rw [h3, h1, h2, sub_self]

/-! ### Regular matrix coefficients -/

/-- The value at the curve `ψ'(a_1)` of the twist cocycle along `ψ(a_1)`. -/
def JT (ψ' ψ : mcg g) (τ : Rep g G) : Module.End ℝ (Mat n) :=
  fox (ψ⁻¹ • τ) (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
    ((ψ' : MulAut (FreeGroup (Gen g))) (genA 0))) ∘ₗ
      LinearMap.single ℝ (fun _ : Gen g => Mat n) (0, true) ∘ₗ Ad ((ψ⁻¹ • τ).val (0, true))

theorem JT_apply (ψ' ψ : mcg g) (τ : Rep g G) (X : Mat n) : JT ψ' ψ τ X =
    fox (ψ⁻¹ • τ) (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
      ((ψ' : MulAut (FreeGroup (Gen g))) (genA 0))) (twVal τ ψ X) := rfl

theorem eT_betaT (ψ' ψ : mcg g) (X : Mat n) : eT τ ψ' (betaT hL hO ψ X) =
    orthProj (fixAlg (τ.ev (curve ψ'))) (JT ψ' ψ τ (orthProj (fixAlg (τ.ev (curve ψ))) X)) := by
  rw [betaT_apply, eT_mk, JT_apply]
  congr 1
  exact twC_word hL hO ψ _ _

omit [NeZero g] in
theorem vf_smul_mcg {F : Type*} [AddCommGroup F] [Module ℝ F] (φ : mcg g) {f : Rep g G → F}
    (hf : f ∈ vf (reg g G) F) : (fun τ => f (φ • τ)) ∈ vf (reg g G) F :=
  vf_subst (fun τ : Rep g G => φ • τ) (fun _ hc => reg_mcg φ hc) hf

theorem vf_JT (ψ' ψ : mcg g) :
    (fun τ : Rep g G => JT ψ' ψ τ) ∈ vf (reg g G) (Module.End ℝ (Mat n)) := by
  have h1 := vf_smul_mcg (G := G) ψ⁻¹ (vf_fox (n := n) (((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
    ((ψ' : MulAut (FreeGroup (Gen g))) (genA 0))))
  have h2 := vf_smul_mcg (G := G) ψ⁻¹ (vf_Ad_of (vf_val (n := n) (G := G) ((0, true) : Gen g)))
  exact vf_bilin (compBilin (Mat n) (Gen g → Mat n) (Mat n)) h1
    (vf_bilin (compBilin (Mat n) (Mat n) (Gen g → Mat n)) (vf_const _) h2)

/-- The regular multiple of `e_c' ∘ β_c`. -/
def KT (ψ' ψ : mcg g) (τ : Rep g G) : Module.End ℝ (Mat n) :=
  regProj (τ.ev (curve ψ')) * (JT ψ' ψ τ * regProj (τ.ev (curve ψ)))

theorem vf_KT (ψ' ψ : mcg g) :
    (fun τ : Rep g G => KT ψ' ψ τ) ∈ vf (reg g G) (Module.End ℝ (Mat n)) := by
  have h1 : ∀ ψ : mcg g, (fun τ : Rep g G => regProj (τ.ev (curve ψ))) ∈
      vf (reg g G) (Module.End ℝ (Mat n)) := fun ψ => by
    simp only [curve, Rep.ev_mk]
    exact vf_regProj (vf_hom _)
  exact vf_mul (h1 ψ') (vf_mul (vf_JT ψ' ψ) (h1 ψ))

/-- The number that detects regular holonomy along `ψ(a_1)`. -/
def rT (ψ : mcg g) (τ : Rep g G) : ℝ := regCoeff (τ.ev (curve ψ))

theorem rT_mem (ψ : mcg g) : (fun τ : Rep g G => rT ψ τ) ∈ reg g G := by
  simp only [rT, curve, Rep.ev_mk]
  exact regCoeff_mem (vf_hom _)

theorem KT_apply (ψ' ψ : mcg g) (X : Mat n) :
    KT ψ' ψ τ X = (rT ψ' τ * rT ψ τ) • eT τ ψ' (betaT hL hO ψ X) := by
  rw [KT, Module.End.mul_apply, Module.End.mul_apply, regProj_apply, regProj_apply, map_smul, map_smul,
    smul_smul, eT_betaT]
  rfl

/-! ### Words in the infinitesimal twists -/

/-- The matrix coefficient of the product `N_{c_1} ⋯ N_{c_l}` between `β_c` and `e_{c'}`, up to a factor. -/
def QT (τ : Rep g G) (ψ' : mcg g) : List (mcg g) → mcg g → Module.End ℝ (Mat n)
  | [], ψ => KT ψ' ψ τ
  | χ :: l, ψ => KT ψ' χ τ * QT τ χ l ψ

/-- The product `N_{c_1} ⋯ N_{c_l}`. -/
def MT (l : List (mcg g)) : Module.End ℝ (H1 τ) := (l.map (NT hL hO)).prod

/-- The factor of a word. -/
def kT (τ : Rep g G) (l : List (mcg g)) : ℝ := (l.map fun χ => -(rT χ τ * rT χ τ)).prod

theorem QT_apply (ψ' : mcg g) (l : List (mcg g)) (ψ : mcg g) (X : Mat n) : QT τ ψ' l ψ X =
    (rT ψ' τ * kT τ l * rT ψ τ) • eT τ ψ' (MT hL hO l (betaT hL hO ψ X)) := by
  induction l generalizing ψ' with
  | nil => simp [QT, MT, kT, KT_apply hL hO]
  | cons χ l ih =>
    have h1 : MT hL hO (χ :: l) = NT hL hO χ * MT hL hO l := by simp [MT]
    have h2 : kT τ (χ :: l) = -(rT χ τ * rT χ τ) * kT τ l := by simp [kT]
    rw [QT, Module.End.mul_apply, ih, map_smul, KT_apply hL hO, h1, h2, Module.End.mul_apply]
    change _ = _ • eT τ ψ' (-(betaT hL hO χ (eT τ χ _)))
    rw [map_neg, smul_neg, ← neg_smul, smul_smul]
    congr 1; ring

theorem vf_QT (ψ' : mcg g) (l : List (mcg g)) (ψ : mcg g) :
    (fun τ : Rep g G => QT τ ψ' l ψ) ∈ vf (reg g G) (Module.End ℝ (Mat n)) := by
  induction l generalizing ψ' with
  | nil => exact vf_KT ψ' ψ
  | cons χ l ih => exact vf_mul (vf_KT ψ' χ) (ih χ)

/-! ### Conjugation and mapping classes -/

theorem ev_curve_smul (φ ψ : mcg g) (τ : Rep g G) : (φ • τ).ev (curve ψ) = τ.ev (curve (φ⁻¹ * ψ)) := by
  rw [curve, Rep.ev_mk, Rep.hom_mcg, curve, Rep.ev_mk]
  rfl

theorem ev_curve_conj (h : G) (ψ : mcg g) (τ : Rep g G) :
    (h • τ).ev (curve ψ) = h * τ.ev (curve ψ) * h⁻¹ := by
  rw [curve, Rep.ev_mk, Rep.hom_conj, Rep.ev_mk]

theorem rT_smul (φ ψ : mcg g) (τ : Rep g G) : rT ψ (φ • τ) = rT (φ⁻¹ * ψ) τ := by
  rw [rT, ev_curve_smul]; rfl

include hL in
theorem rT_conj (h : G) (ψ : mcg g) (τ : Rep g G) : rT ψ (h • τ) = rT ψ τ := by
  rw [rT, ev_curve_conj, regCoeff_conj hL]; rfl

theorem JT_smul (φ ψ' ψ : mcg g) (τ : Rep g G) : JT ψ' ψ (φ • τ) = JT (φ⁻¹ * ψ') (φ⁻¹ * ψ) τ := by
  have h1 : ψ⁻¹ • φ • τ = (φ⁻¹ * ψ)⁻¹ • τ := by rw [mul_inv_rev, inv_inv, mul_smul]
  have h2 : ((ψ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) ((ψ' : MulAut (FreeGroup (Gen g))) (genA 0)) =
      (((φ⁻¹ * ψ)⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
        (((φ⁻¹ * ψ' : mcg g) : MulAut (FreeGroup (Gen g))) (genA 0)) := by
    rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← Subgroup.coe_mul, ← Subgroup.coe_mul]
    congr 2; group
  rw [JT, h1, h2]; rfl

theorem JT_conj (h : G) (ψ' ψ : mcg g) (τ : Rep g G) (X : Mat n) :
    JT ψ' ψ (h • τ) (Ad h X) = Ad h (JT ψ' ψ τ X) := by
  rw [JT_apply, JT_apply, ← fox_conj]
  have h1 : ψ⁻¹ • h • τ = h • ψ⁻¹ • τ := smul_comm _ _ _
  rw [h1]
  congr 1
  ext1 s
  rw [twVal, twVal, h1]
  rcases eq_or_ne s (0, true) with rfl | hs
  · rw [Pi.single_eq_same, Pi.single_eq_same, Rep.conj_apply, Ad_mul, Ad_mul, Ad_inv_Ad]
  · rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne hs, map_zero]

theorem KT_smul (φ ψ' ψ : mcg g) (τ : Rep g G) : KT ψ' ψ (φ • τ) = KT (φ⁻¹ * ψ') (φ⁻¹ * ψ) τ := by
  rw [KT, ev_curve_smul, ev_curve_smul, JT_smul]; rfl

include hL in
theorem KT_conj (h : G) (ψ' ψ : mcg g) (τ : Rep g G) (X : Mat n) :
    KT ψ' ψ (h • τ) (Ad h X) = Ad h (KT ψ' ψ τ X) := by
  rw [KT, ev_curve_conj, ev_curve_conj, Module.End.mul_apply, Module.End.mul_apply, regProj_conj hL, JT_conj,
    regProj_conj hL]
  rfl

theorem QT_smul (φ ψ' : mcg g) (l : List (mcg g)) (ψ : mcg g) (τ : Rep g G) :
    QT (φ • τ) ψ' l ψ = QT τ (φ⁻¹ * ψ') (l.map (φ⁻¹ * ·)) (φ⁻¹ * ψ) := by
  induction l generalizing ψ' with
  | nil => exact KT_smul φ ψ' ψ τ
  | cons χ l ih => rw [QT, KT_smul, ih]; rfl

include hL in
theorem QT_conj (h : G) (ψ' : mcg g) (l : List (mcg g)) (ψ : mcg g) (τ : Rep g G) (X : Mat n) :
    QT (h • τ) ψ' l ψ (Ad h X) = Ad h (QT τ ψ' l ψ X) := by
  induction l generalizing ψ' with
  | nil => exact KT_conj hL h ψ' ψ τ X
  | cons χ l ih => rw [QT, Module.End.mul_apply, ih, KT_conj hL]; rfl

end GoldmanDenseOrbits.Necessity
