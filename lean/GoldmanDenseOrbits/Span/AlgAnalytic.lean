-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Analytic.RankLemma
public import GoldmanDenseOrbits.Analytic.SpectralAlgebraic

/-!
# Complex functions that are analytic and algebraic on an open set of real parameters

`IsAlgAnalytic U F`: on `U ⊆ ℝ^ι` the function `F` is real analytic and satisfies a nonzero polynomial
equation with real polynomial coefficients in the parameters. These functions are closed under the ring
operations, conjugation and inversion, and on a connected open set the spectral projectors of a matrix
of such functions are again of this kind.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace GoldmanDenseOrbits.Span

section Ring

variable {ι : Type*} (U : Set (ι → ℝ))

/-- Polynomials in the parameters, as complex functions on `U`. -/
def polyFun : MvPolynomial ι ℝ →+* (U → ℂ) :=
  RingHom.pi fun x => (algebraMap ℝ ℂ).comp (MvPolynomial.eval (x : ι → ℝ))

/-- The algebra of complex functions on `U` over the polynomials in the parameters. -/
abbrev funAlgebra : Algebra (MvPolynomial ι ℝ) (U → ℂ) := (polyFun U).toAlgebra

attribute [local instance] funAlgebra

theorem algebraMap_funAlgebra (P : MvPolynomial ι ℝ) (x : U) :
    algebraMap (MvPolynomial ι ℝ) (U → ℂ) P x = (MvPolynomial.eval (x : ι → ℝ) P : ℝ) := rfl

variable [Fintype ι]

/-- `F` is analytic on `U` and algebraic over the polynomials in the parameters. -/
def IsAlgAnalytic (F : (ι → ℝ) → ℂ) : Prop :=
  AnalyticOnNhd ℝ F U ∧ IsAlgebraic (MvPolynomial ι ℝ) (fun x : U => F x)

variable {U}

theorem analyticOnNhd_eval (P : MvPolynomial ι ℝ) :
    AnalyticOnNhd ℝ (fun x : ι → ℝ => MvPolynomial.eval x P) U := by
  intro x _
  induction P using MvPolynomial.induction_on with
  | C r => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x)

theorem analyticAt_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun y => (f y : ℂ)) x :=
  (Complex.ofRealCLM.analyticAt _).comp hf

namespace IsAlgAnalytic

variable {F F' : (ι → ℝ) → ℂ}

theorem congr (hU : IsOpen U) (hF : IsAlgAnalytic U F) (h : EqOn F F' U) : IsAlgAnalytic U F' := by
  refine ⟨hF.1.congr hU h, ?_⟩
  have h1 : (fun x : U => F' x) = fun x : U => F x := funext fun x => (h x.2).symm
  rw [h1]
  exact hF.2

theorem mono {V : Set (ι → ℝ)} (hF : IsAlgAnalytic U F) (h : V ⊆ U) : IsAlgAnalytic V F := by
  refine ⟨hF.1.mono h, ?_⟩
  obtain ⟨Q, hQ0, hQ⟩ := hF.2
  refine ⟨Q, hQ0, funext fun x => ?_⟩
  have h1 := congrFun hQ ⟨x, h x.2⟩
  rw [Polynomial.aeval_def] at h1 ⊢
  have h2 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial ι ℝ) (U → ℂ))
    (Pi.evalRingHom (fun _ : U => ℂ) ⟨x, h x.2⟩) (fun x : U => F x)
  have h3 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial ι ℝ) (V → ℂ))
    (Pi.evalRingHom (fun _ : V => ℂ) x) (fun x : V => F x)
  exact h3.trans (h2.symm.trans h1)

theorem polynomial (P : MvPolynomial ι ℝ) :
    IsAlgAnalytic U fun x => ((MvPolynomial.eval x P : ℝ) : ℂ) :=
  ⟨fun x hx => analyticAt_ofReal (analyticOnNhd_eval P x hx), isAlgebraic_algebraMap P⟩

theorem coord (i : ι) : IsAlgAnalytic U fun x => ((x i : ℝ) : ℂ) := by
  simpa using polynomial (U := U) (MvPolynomial.X i)

theorem add (h : IsAlgAnalytic U F) (h' : IsAlgAnalytic U F') :
    IsAlgAnalytic U fun x => F x + F' x := ⟨h.1.add h'.1, h.2.add h'.2⟩

theorem mul (h : IsAlgAnalytic U F) (h' : IsAlgAnalytic U F') :
    IsAlgAnalytic U fun x => F x * F' x := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem ofReal (r : ℝ) : IsAlgAnalytic U fun _ => (r : ℂ) := by
  simpa using polynomial (U := U) (MvPolynomial.C r)

theorem const_I : IsAlgAnalytic U fun _ => Complex.I := by
  refine ⟨analyticOnNhd_const, Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun p => Polynomial.coeff p 0) h
    simp at this
  · funext x
    simp

theorem const (z : ℂ) : IsAlgAnalytic U fun _ => z := by
  have h := (ofReal (U := U) z.re).add ((ofReal (U := U) z.im).mul const_I)
  simpa [Complex.re_add_im] using h

theorem neg (h : IsAlgAnalytic U F) : IsAlgAnalytic U fun x => - F x := by
  simpa using (const (U := U) (-1)).mul h

theorem sub (h : IsAlgAnalytic U F) (h' : IsAlgAnalytic U F') :
    IsAlgAnalytic U fun x => F x - F' x := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℂ} (h : ∀ i ∈ s, IsAlgAnalytic U (f i)) :
    IsAlgAnalytic U fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem prod {κ : Type*} (s : Finset κ) {f : κ → (ι → ℝ) → ℂ} (h : ∀ i ∈ s, IsAlgAnalytic U (f i)) :
    IsAlgAnalytic U fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (U := U) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem pow (h : IsAlgAnalytic U F) (k : ℕ) : IsAlgAnalytic U fun x => F x ^ k := by
  simpa using prod (Finset.range k) (f := fun _ => F) fun _ _ => h

/-- The complex conjugate satisfies the same equation. -/
theorem conj (h : IsAlgAnalytic U F) : IsAlgAnalytic U fun x => star (F x) := by
  refine ⟨fun x hx => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (h.1 x hx), ?_⟩
  obtain ⟨Q, hQ0, hQ⟩ := h.2
  refine ⟨Q, hQ0, funext fun x => ?_⟩
  have h1 := congrArg star (congrFun hQ x)
  rw [Polynomial.aeval_def] at h1 ⊢
  have h2 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial ι ℝ) (U → ℂ))
    ((starRingEnd ℂ).comp (Pi.evalRingHom (fun _ : U => ℂ) x)) (fun x : U => F x)
  have h3 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial ι ℝ) (U → ℂ))
    (Pi.evalRingHom (fun _ : U => ℂ) x) (fun x : U => star (F x))
  refine h3.trans (Eq.trans ?_ (h2.symm.trans (h1.trans (star_zero ℂ))))
  congr 1
  ext P
  · simp [algebraMap_funAlgebra]
  · simp [algebraMap_funAlgebra]

theorem re (h : IsAlgAnalytic U F) : IsAlgAnalytic U fun x => ((F x).re : ℂ) := by
  have h1 := (const (U := U) (1 / 2)).mul (h.add h.conj)
  refine (funext fun x => ?_ : (fun x => 1 / 2 * (F x + star (F x))) = fun x => ((F x).re : ℂ)) ▸ h1
  rw [RCLike.star_def, Complex.add_conj]
  push_cast
  ring

theorem im (h : IsAlgAnalytic U F) : IsAlgAnalytic U fun x => ((F x).im : ℂ) := by
  have h1 := ((const (U := U) (-Complex.I)).mul h).re
  simpa using h1

/-- The inverse of a function without zeros. -/
theorem inv (h : IsAlgAnalytic U F) (h0 : ∀ x ∈ U, F x ≠ 0) :
    IsAlgAnalytic U fun x => (F x)⁻¹ := by
  refine ⟨fun x hx => (h.1 x hx).inv (h0 x hx), ?_⟩
  refine IsAlgebraic.of_mul (y := fun x : U => F x) ?_ h.2 ?_
  · rw [mem_nonZeroDivisors_iff_right]
    intro f hf
    funext x
    exact (mul_eq_zero.mp (congrFun hf x)).resolve_right (h0 x x.2)
  · have h1 : ((fun x : U => F x) * fun x : U => (F x)⁻¹) = 1 :=
      funext fun x => mul_inv_cancel₀ (h0 x x.2)
    rw [h1]
    exact isAlgebraic_one

theorem zpow (h : IsAlgAnalytic U F) (h0 : ∀ x ∈ U, F x ≠ 0) (k : ℤ) :
    IsAlgAnalytic U fun x => F x ^ k := by
  cases k with
  | ofNat k => simpa using h.pow k
  | negSucc k =>
    simp only [zpow_negSucc]
    exact (h.pow _).inv fun x hx => pow_ne_zero _ (h0 x hx)

/-- The function in more parameters that does not depend on the new ones. -/
theorem comp_embedding {κ : Type*} [Fintype κ] (e : ι → κ) (he : Function.Injective e)
    {V : Set (κ → ℝ)} (hV : ∀ x ∈ V, x ∘ e ∈ U) (h : IsAlgAnalytic U F) :
    IsAlgAnalytic V fun x => F (x ∘ e) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 : AnalyticAt ℝ (fun y : κ → ℝ => y ∘ e) x :=
      (ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (e i)).analyticAt x
    exact AnalyticAt.comp (f := fun y : κ → ℝ => y ∘ e) (h.1 _ (hV x hx)) h1
  · obtain ⟨Q, hQ0, hQ⟩ := h.2
    refine ⟨Q.map (MvPolynomial.rename (R := ℝ) e).toRingHom, ?_, funext fun x => ?_⟩
    · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective e he)).mpr hQ0
    have h1 := congrFun hQ ⟨_, hV x x.2⟩
    rw [Polynomial.aeval_def] at h1 ⊢
    rw [Polynomial.eval₂_map]
    have h2 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial ι ℝ) (U → ℂ))
      (Pi.evalRingHom (fun _ : U => ℂ) ⟨_, hV x x.2⟩) (fun x : U => F x)
    have h3 := Polynomial.hom_eval₂ Q ((algebraMap (MvPolynomial κ ℝ) (V → ℂ)).comp
      (MvPolynomial.rename (R := ℝ) e).toRingHom)
      (Pi.evalRingHom (fun _ : V => ℂ) x) (fun x : V => F (x ∘ e))
    refine h3.trans (Eq.trans ?_ (h2.symm.trans h1))
    congr 1
    ext P
    · simp [algebraMap_funAlgebra]
    · simp [algebraMap_funAlgebra]

/-- A real function of this kind is algebraic in the sense of the rank lemma. -/
theorem isAlgebraicOn {k : ℕ} {V : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (h : IsAlgAnalytic V fun x => (f x : ℂ)) : IsAlgebraicOn V f := by
  obtain ⟨Q, hQ0, hQ⟩ := h.2
  refine ⟨Q, hQ0, fun x hx => ?_⟩
  have h1 := congrFun hQ ⟨x, hx⟩
  rw [Polynomial.aeval_def] at h1
  have h2 := Polynomial.hom_eval₂ Q (algebraMap (MvPolynomial (Fin k) ℝ) (V → ℂ))
    (Pi.evalRingHom (fun _ : V => ℂ) ⟨x, hx⟩) (fun x : V => (f x : ℂ))
  have h3 := Polynomial.hom_eval₂ Q (MvPolynomial.eval x) (algebraMap ℝ ℂ) (f x)
  rw [Polynomial.eval_map]
  exact Complex.ofReal_injective (h3.trans ((h2.symm.trans h1).trans Complex.ofReal_zero.symm))

end IsAlgAnalytic

end Ring

end GoldmanDenseOrbits.Span
