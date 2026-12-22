-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Span.AlgAnalytic

/-!
# Spectral projectors of matrices of analytic algebraic functions

On a connected open set of parameters the analytic complex functions form a domain. So the general
algebraicity of spectral projectors applies to families of matrices.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace GoldmanDenseOrbits.Span

private theorem ringHom_sum {R S κ : Type*} [CommRing R] [CommRing S] (e : R →+* S) (s : Finset κ)
    (f : κ → R) : e (∑ i ∈ s, f i) = ∑ i ∈ s, e (f i) := map_sum e f s

section Matrix

variable {ι : Type*} [Fintype ι] (U : Set (ι → ℝ))

attribute [local instance] funAlgebra

/-- The analytic complex functions on `U`. -/
def anRing : Subalgebra (MvPolynomial ι ℝ) (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℝ) → ℂ, AnalyticOnNhd ℝ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro a b ⟨F, hF, h1⟩ ⟨F', hF', h2⟩
    exact ⟨F * F', hF.mul hF', fun x => by simp [h1, h2]⟩
  add_mem' := by
    rintro a b ⟨F, hF, h1⟩ ⟨F', hF', h2⟩
    exact ⟨F + F', hF.add hF', fun x => by simp [h1, h2]⟩
  algebraMap_mem' P := ⟨_, (IsAlgAnalytic.polynomial P).1, fun x => rfl⟩

variable {U}

/-- On a connected open set a product of analytic functions vanishes only if one factor does. -/
theorem eqOn_zero_or_of_mul {F F' : (ι → ℝ) → ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hF : AnalyticOnNhd ℝ F U) (hF' : AnalyticOnNhd ℝ F' U) (h : ∀ x ∈ U, F x * F' x = 0) :
    (∀ x ∈ U, F x = 0) ∨ ∀ x ∈ U, F' x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, hx, hne⟩, y, hy, hne'⟩ := hcon
  apply hne'
  have h1 : ∀ᶠ y in 𝓝 x, F y ≠ 0 := (hF x hx).continuousAt.eventually_ne hne
  have h2 : F' =ᶠ[𝓝 x] 0 := by
    filter_upwards [h1, hU.mem_nhds hx] with y hy hyU
    exact (mul_eq_zero.mp (h y hyU)).resolve_left hy
  exact hF'.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h2 hy

theorem isDomain_anRing (hU : IsOpen U) (hc : IsPreconnected U) (hne : U.Nonempty) :
    IsDomain (anRing U) := by
  have : Nonempty U := hne.to_subtype
  have : Nontrivial (anRing U) := ⟨0, 1, fun h => by
    have := congrFun (congrArg Subtype.val h) (Classical.arbitrary U)
    simp at this⟩
  have : NoZeroDivisors (anRing U) := ⟨by
    rintro ⟨a, F, hF, h1⟩ ⟨b, F', hF', h2⟩ hab
    have h3 : ∀ x ∈ U, F x * F' x = 0 := fun x hx => by
      have h4 := congrFun (congrArg Subtype.val hab) ⟨x, hx⟩
      have h5 : a ⟨x, hx⟩ * b ⟨x, hx⟩ = 0 := h4
      rwa [h1, h2] at h5
    rcases eqOn_zero_or_of_mul hU hc hF hF' h3 with h | h
    · exact Or.inl (Subtype.ext (funext fun x => (h1 x).trans (h x x.2)))
    · exact Or.inr (Subtype.ext (funext fun x => (h2 x).trans (h x x.2)))⟩
  exact NoZeroDivisors.to_isDomain _

/-- An analytic function as an element of the ring. -/
def toAn (F : (ι → ℝ) → ℂ) (hF : AnalyticOnNhd ℝ F U) : anRing U := ⟨fun x => F x, F, hF, fun _ => rfl⟩

theorem isAlgebraic_toAn {F : (ι → ℝ) → ℂ} (hF : AnalyticOnNhd ℝ F U) :
    IsAlgebraic (MvPolynomial ι ℝ) (toAn F hF) ↔ IsAlgAnalytic U F := by
  rw [← isAlgebraic_algHom_iff (anRing U).val Subtype.val_injective]
  exact ⟨fun h => ⟨hF, h⟩, fun h => h.2⟩

/-- **The twisting element is algebraic.** If a matrix of analytic algebraic functions is
`∑ w, ev w • Pr w` with analytic values and projectors, then `∑ w, z w • Pr w` has analytic algebraic
entries whenever all `z w` are analytic and algebraic. -/
theorem isAlgAnalytic_twisting_element {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (hU : IsOpen U) (hc : IsPreconnected U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {M : (ι → ℝ) → Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i j, IsAlgAnalytic U fun x => M x i j)
    {ev : W → (ι → ℝ) → ℂ} (hev : ∀ w, AnalyticOnNhd ℝ (ev w) U)
    {Pr : W → (ι → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hPr : ∀ w i j, AnalyticOnNhd ℝ (fun x => Pr w x i j) U)
    (horth : ∀ x ∈ U, ∀ w w', Pr w x * Pr w' x = if w = w' then Pr w x else 0)
    (hsum : ∀ x ∈ U, ∑ w, Pr w x = 1) (hdec : ∀ x ∈ U, M x = ∑ w, ev w x • Pr w x)
    (hne : ∀ w, Pr w x₀ ≠ 0) (hdist : Function.Injective fun w => ev w x₀)
    {z : W → (ι → ℝ) → ℂ} (hz : ∀ w, IsAlgAnalytic U (z w)) (i j : Fin n) :
    IsAlgAnalytic U fun x => (∑ w, z w x • Pr w x) i j := by
  have : IsDomain (anRing U) := isDomain_anRing hU hc ⟨x₀, hx₀⟩
  let M' : Matrix (Fin n) (Fin n) (anRing U) := fun i j => toAn _ (hM i j).1
  let ev' : W → anRing U := fun w => toAn _ (hev w)
  let Pr' : W → Matrix (Fin n) (Fin n) (anRing U) := fun w i j => toAn _ (hPr w i j)
  let z' : W → anRing U := fun w => toAn _ (hz w).1
  let e : U → (anRing U →+* ℂ) := fun x => (Pi.evalRingHom (fun _ : U => ℂ) x).comp (anRing U).val
  have hext : ∀ a b : anRing U, (∀ x, e x a = e x b) → a = b := fun a b h =>
    Subtype.ext (funext h)
  have horth' : ∀ w w', Pr' w * Pr' w' = if w = w' then Pr' w else 0 := by
    intro w w'
    ext1 i j
    refine hext _ _ fun x => ?_
    have h1 := congrFun (congrFun (horth x x.2 w w') i) j
    rw [Matrix.mul_apply] at h1 ⊢
    rw [ringHom_sum]
    simp only [map_mul]
    refine h1.trans ?_
    split_ifs
    · rfl
    · simp
  have hsum' : ∑ w, Pr' w = 1 := by
    ext1 i j
    refine hext _ _ fun x => ?_
    have h1 := congrFun (congrFun (hsum x x.2) i) j
    rw [Matrix.sum_apply] at h1 ⊢
    rw [ringHom_sum]
    refine h1.trans ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdec' : M' = ∑ w, ev' w • Pr' w := by
    ext1 i j
    refine hext _ _ fun x => ?_
    have h1 := congrFun (congrFun (hdec x x.2) i) j
    rw [Matrix.sum_apply] at h1 ⊢
    rw [ringHom_sum]
    refine h1.trans ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl
  have hne' : ∀ w, Pr' w ≠ 0 := by
    intro w h
    apply hne w
    ext i j
    exact congrArg (e ⟨x₀, hx₀⟩) (congrFun (congrFun h i) j)
  have hdist' : Function.Injective ev' := fun w w' h => hdist (congrArg (e ⟨x₀, hx₀⟩) h)
  have h1 := isAlgebraic_twisting_element (A := MvPolynomial ι ℝ) M'
    (fun i j => (isAlgebraic_toAn _).mpr (hM i j)) ev' Pr' horth' hsum' hdec' hne' hdist' z'
    (fun w => (isAlgebraic_toAn _).mpr (hz w)) i j
  have h2 : AnalyticOnNhd ℝ (fun x => (∑ w, z w x • Pr w x) i j) U := by
    have h3 : (fun x => (∑ w, z w x • Pr w x) i j) = fun x => ∑ w, z w x * Pr w x i j := by
      funext x; simp [Matrix.sum_apply]
    rw [h3]
    exact Finset.analyticOnNhd_fun_sum _ fun w _ => (hz w).1.mul (hPr w i j)
  rw [← isAlgebraic_toAn h2]
  convert h1 using 1
  refine hext _ _ fun x => ?_
  rw [Matrix.sum_apply, ringHom_sum]
  change (∑ w, z w x • Pr w x) i j = _
  rw [Matrix.sum_apply]
  rfl

end Matrix

end GoldmanDenseOrbits.Span
