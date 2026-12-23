-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Algebra.Curves
public import GoldmanDenseOrbits.Algebra.Form
public import GoldmanDenseOrbits.Main.GoodPoint

/-!
# Infinitesimal twists

* `IsTw.pairing`: `ω (w, w') = ⟨e, f⟩` for the twist vectors of `e`, `f` along curves meeting once.
* `exists_twistOp`: the operators with the form `⟨Q P_x u(x), P_x v(x)⟩`; for `Q = 1` this is `N_x`.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

section Form

variable {ρ : Rep g G} [NeZero g] (hS : SymplecticFacts ρ)

/-! ### Curves meeting once -/

section Derivative

open scoped Matrix.Norms.Operator

/-- The derivative of `B exp (t X) B*` at `0`. -/
theorem hasDerivAt_unitary_conj_exp (B X : Mat n) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => (B * NormedSpace.exp (t • X) * star B) i j) ((B * X * star B) i j) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := hasDerivAt_exp_smul X
  have h2 : HasDerivAt (fun t : ℝ => B * NormedSpace.exp (t • X) * star B) (B * X * star B) 0 :=
    (h1.const_mul B).mul_const (star B)
  let L : Mat n →ₗ[ℝ] ℂ := LinearMap.proj j ∘ₗ LinearMap.proj i
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2

theorem commute_exp {h : G} {X : Mat n} (hX : Ad h X = X) (t : ℝ) :
    Commute (NormedSpace.exp (t • X)) (toMat h) := by
  have h1 : toMat h * X = X * toMat h := by
    conv_rhs => rw [← hX]
    rw [Ad_apply, mul_assoc, star_mul_toMat, mul_one]
  exact (Commute.smul_left (show Commute X (toMat h) from h1.symm) t).exp_left

end Derivative

include hS in
/-- The cocycle of a twist on the curve that meets the twisting curve once. -/
theorem exists_twist_cocycle (ψ : mcg g) {f : Mat n} (hf : f ∈ fixAlg (ρ.ev (curve ψ))) :
    ∃ u : Z1 ρ, u.1 (curveB ψ) = Ad (ρ.ev (curveB ψ)) f ∧ IsTw ρ (curve ψ) f (cls ρ u) := by
  obtain ⟨u, hu, hu'⟩ := hS.omega.twist ψ f hf
  refine ⟨u, ?_, fun v => by rw [omegaH_cls hS.omega, hu']⟩
  choose h hh using (hS.lie.mem_iff f).mp hf.1
  have hc : ∀ t, h t ∈ Subgroup.centralizer {ρ.ev (curve ψ)} := by
    intro t
    refine Subgroup.mem_centralizer_singleton_iff.mpr (isEmbedding_toMat.injective ?_)
    rw [toMat_mul, toMat_mul, hh]
    exact commute_exp (mem_fixAlg.mp hf).2 t
  have h1 := hu (fun t => ⟨h t, hc t⟩) hh (curveB ψ)
  have h2 : ∀ t, toMat ((twistBy ψ ρ ⟨h t, hc t⟩).ev (curveB ψ)) * star (toMat (ρ.ev (curveB ψ))) =
      toMat (ρ.ev (curveB ψ)) * NormedSpace.exp (t • f) * star (toMat (ρ.ev (curveB ψ))) := by
    intro t
    have h3 : (ψ⁻¹ • ρ).val (0, true) = ρ.ev (curveB ψ) := by
      have := (ev_curve ψ (ψ⁻¹ • ρ)).2
      rwa [smul_inv_smul, eq_comm] at this
    rw [twistBy, (ev_curve ψ _).2, insertB]
    simp only [Function.update_self, h3, toMat_mul, hh]
  ext i j
  refine (h1 i j).unique ?_
  simp_rw [h2]
  exact hasDerivAt_unitary_conj_exp _ f i j

include hS in
/-- The twist vectors along curves meeting once pair like the vectors of the Lie algebra. -/
theorem IsTw.pairing {ψ : mcg g} {e f : Mat n} {w w' : H1 ρ} (h : IsTw ρ (curve ψ) e w)
    (h' : IsTw ρ (curveB ψ) f w') (hf : f ∈ fixAlg (ρ.ev (curveB ψ))) : omegaH ρ w w' = ip e f := by
  have hf' : f ∈ fixAlg (ρ.ev (curve (ψ * flipClass g))) := by rwa [curve_flip]
  obtain ⟨u, hu, hu'⟩ := exists_twist_cocycle hS (ψ * flipClass g) hf'
  rw [curve_flip] at hu'
  rw [curveB_flip] at hu
  rw [h'.unique hS hu', h, Z1.map_inv, hu, ← Ad_mul, ← ev_mul, mul_inv_cancel, ev_one, Ad_one,
    ip_neg_right, neg_neg]

/-! ### Infinitesimal twists -/

include hS in
/-- The operator with the form `⟨Q P_x u(x), P_x v(x)⟩`. -/
theorem exists_twistOp (x : SurfaceGroup g) (Q : Mat n →ₗ[ℝ] Mat n) : ∃ N : Module.End ℝ (H1 ρ),
    ∀ u v : Z1 ρ, omegaH ρ (N (cls ρ u)) (cls ρ v) =
      ip (Q (orthProj (fixAlg (ρ.ev x)) (u.1 x))) (orthProj (fixAlg (ρ.ev x)) (v.1 x)) := by
  have := hS.finite
  let E : H1 ρ →ₗ[ℝ] Mat n :=
    orthProj (fixAlg (ρ.ev x)) ∘ₗ LinearMap.proj x ∘ₗ (Z1 ρ).subtype ∘ₗ lift1 ρ
  have hE : ∀ u : Z1 ρ, E (cls ρ u) = orthProj (fixAlg (ρ.ev x)) (u.1 x) := by
    intro u
    obtain ⟨X, -, h⟩ := lift1_cls ρ u
    change orthProj (fixAlg (ρ.ev x)) ((lift1 ρ (cls ρ u)).1 x) = _
    have h0 : orthProj (fixAlg (ρ.ev x)) (Ad (ρ.ev x) X - X) = 0 := orthProj_of_orth fun Y hY => by
      rw [ip_comm, ip_coboundary (mem_fixAlg.mp hY).2]
    rw [h, map_add, h0, add_zero]
  obtain ⟨N, hN⟩ := exists_op hS.nd ((ipForm n).compl₁₂ (Q ∘ₗ E) E)
  refine ⟨N, fun u v => ?_⟩
  rw [hN]
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, hE, ipForm_apply]

/-- The form of an infinitesimal twist. -/
theorem _root_.GoldmanDenseOrbits.IsInfTwist.form (hO : OmegaFacts ρ) {x : SurfaceGroup g} {N : Module.End ℝ (H1 ρ)}
    (h : IsInfTwist ρ x N) (u v : Z1 ρ) :
    omegaH ρ (N (cls ρ u)) (cls ρ v) = ip (orthProj (fixAlg (ρ.ev x)) (u.1 x)) (v.1 x) := by
  obtain ⟨u', hu'⟩ := cls_surjective ρ (N (cls ρ u))
  rw [← hu', omegaH_cls hO]
  exact h u u' v hu' _ (orthProj_mem _ _) fun Y hY => ip_sub_orthProj _ _ hY

theorem isInfTwist_of_form (hO : OmegaFacts ρ) {x : SurfaceGroup g} {N : Module.End ℝ (H1 ρ)}
    (h : ∀ u v : Z1 ρ, omegaH ρ (N (cls ρ u)) (cls ρ v) =
      ip (orthProj (fixAlg (ρ.ev x)) (u.1 x)) (v.1 x)) : IsInfTwist ρ x N := by
  intro u u' v hu' P hP hP'
  rw [← orthProj_eq hP hP', ← h, ← omegaH_cls hO]
  exact congrArg (fun a => omegaH ρ a (cls ρ v)) hu'

include hS in
/-- The infinitesimal twist along `x` exists. -/
theorem exists_isInfTwist (x : SurfaceGroup g) : ∃ N, IsInfTwist ρ x N := by
  obtain ⟨N, hN⟩ := exists_twistOp hS x LinearMap.id
  refine ⟨N, isInfTwist_of_form hS.omega fun u v => ?_⟩
  rw [hN, LinearMap.id_apply, ip_orthProj_right _ (orthProj_mem _ _)]

end Form

end GoldmanDenseOrbits.MaximalAlgebra
