-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Analytic.JacobianAlgebra
public import GoldmanDenseOrbits.Analytic.AnalyticRing

/-!
# The rank lemma

Analytic functions that are algebraic over the rational functions satisfy a polynomial relation as soon
as their differentials are linearly dependent everywhere. This is the dimension count in the proof of
Proposition 4.2.
-/

@[expose] public section

namespace GoldmanDenseOrbits

section RankLemma

variable {k m : ℕ}

/-- `f` satisfies on `U` a nonzero polynomial whose coefficients are polynomials in the coordinates. -/
def IsAlgebraicOn (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∃ Q : Polynomial (MvPolynomial (Fin k) ℝ), Q ≠ 0 ∧
    ∀ x ∈ U, (Q.map (MvPolynomial.eval x)).eval (f x) = 0

/-- **Rank lemma.** Let `U ⊆ ℝ^k` be open and connected, and let `f 1, …, f m` be analytic on `U` and
algebraic over the rational functions in the coordinates. If the differentials of the `f j` are linearly
dependent at every point of `U`, then a nonzero polynomial in `m` variables vanishes at
`(f 1 x, …, f m x)` for every `x ∈ U`. -/
theorem exists_relation_of_dependent_differentials (U : Set (Fin k → ℝ)) (hU : IsOpen U)
    (hc : IsConnected U) (f : Fin m → (Fin k → ℝ) → ℝ) (hf : ∀ j, AnalyticOnNhd ℝ (f j) U)
    (halg : ∀ j, IsAlgebraicOn U (f j))
    (hr : ∀ x ∈ U, ¬ LinearIndependent ℝ (fun j => fderiv ℝ (f j) x)) :
    ∃ P : MvPolynomial (Fin m) ℝ, P ≠ 0 ∧ ∀ x ∈ U, MvPolynomial.eval (fun j => f j x) P = 0 := by
  classical
  have : IsDomain (analyticRing U hU) := isDomain_analyticRing hc
  let a : Fin m → analyticRing U hU := fun j => toAnalyticRing hU (f j) (hf j)
  have hcoord : ∀ i : Fin k, AnalyticOnNhd ℝ (fun x : Fin k → ℝ => x i) U := fun i x _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).analyticAt x
  let s : Fin k → analyticRing U hU := fun i => toAnalyticRing hU (fun x => x i) (hcoord i)
  let ev : U → (analyticRing U hU →ₐ[ℝ] ℝ) := fun x =>
    (Pi.evalAlgHom ℝ (fun _ : U => ℝ) x).comp (analyticRing U hU).val
  have hev : ∀ x b, ev x b = (b : U → ℝ) x := fun _ _ => rfl
  have hext : ∀ b : analyticRing U hU, (∀ x, ev x b = 0) → b = 0 := fun b h =>
    Subtype.ext (funext fun x => h x)
  have hs : ∀ l i, partialD hU l (s i) = if l = i then 1 else 0 := by
    intro l i
    refine Subtype.ext (funext fun x => ?_)
    rw [partialD_toAnalyticRing]
    have h1 : fderiv ℝ (fun y : Fin k → ℝ => y i) (x : Fin k → ℝ) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).fderiv
    rw [h1]
    by_cases h : l = i
    · subst h; simp
    · simp [h, Ne.symm h]
  by_contra hcon
  push Not at hcon
  have hind : AlgebraicIndependent ℝ a := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hP0
    obtain ⟨x, hx, hne⟩ := hcon P hP0
    apply hne
    have h1 := congrArg (ev ⟨x, hx⟩) hP
    have h2 := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := a) (ev ⟨x, hx⟩)) P
    have h3 := DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval (fun j => f j x)) P
    exact h3.symm.trans (h2.symm.trans (h1.trans (map_zero _)))
  have halg' : ∀ j, IsAlgebraicOver ℝ s (a j) := by
    intro j
    obtain ⟨Q, hQ0, hQ⟩ := halg j
    refine ⟨Q, hQ0, hext _ fun x => ?_⟩
    have h1 := Polynomial.hom_eval₂ Q
      ((MvPolynomial.aeval s : MvPolynomial (Fin k) ℝ →ₐ[ℝ] analyticRing U hU) :
        MvPolynomial (Fin k) ℝ →+* analyticRing U hU) (ev x : analyticRing U hU →+* ℝ) (a j)
    refine h1.trans ?_
    rw [← hQ x x.2, Polynomial.eval_map]
    congr 1
    ext y <;> simp [s, hev]
  obtain ⟨d, c, hd, hdc⟩ := exists_right_inverse_of_algebraicIndependent (partialD hU) s hs a hind halg'
  obtain ⟨x, hx⟩ : ∃ x, ev x d ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (hext d h)
  refine hr x x.2 (Fintype.linearIndependent_iff.mpr fun g hg j' => ?_)
  have h1 : ∀ l, ∑ j, g j * ev x (partialD hU l (a j)) = 0 := by
    intro l
    have h2 := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ => L (Pi.single l 1)) hg
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hev, partialD_toAnalyticRing]
  have h3 : g j' * ev x d = 0 := by
    calc g j' * ev x d
        = ∑ j, g j * ev x (∑ l, partialD hU l (a j) * c l j') := by
          simp_rw [hdc]
          rw [Finset.sum_eq_single j']
          · simp
          · intro b _ hb; simp [hb]
          · simp
      _ = ∑ l, (∑ j, g j * ev x (partialD hU l (a j))) * ev x (c l j') := by
          simp_rw [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [h1]
  exact (mul_eq_zero.mp h3).resolve_right hx

end RankLemma

end GoldmanDenseOrbits

