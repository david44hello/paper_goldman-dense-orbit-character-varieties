-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Ring

public section

namespace GoldmanDenseOrbits
open Module Set

section
variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

/-- The symmetric mixed product of two linear forms, linear in the second. -/
private noncomputable def mixedForm (f : Dual ℝ N) :
    Dual ℝ N →ₗ[ℝ] LinearMap.BilinForm ℝ N where
  toFun g := (LinearMap.lsmul ℝ ℝ).compl₁₂ f g + (LinearMap.lsmul ℝ ℝ).compl₁₂ g f
  map_add' u v := by
    ext x y
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply, smul_eq_mul]
    ring
  map_smul' r u := by
    ext x y
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
      RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

private theorem mixedForm_apply (f g : Dual ℝ N) (x y : N) :
    mixedForm f g x y = f x * g y + g x * f y := rfl

private noncomputable def pullForm (e : N ≃ₗ[ℝ] N) :
    LinearMap.BilinForm ℝ N →ₗ[ℝ] LinearMap.BilinForm ℝ N where
  toFun B := B.compl₁₂ e.toLinearMap e.toLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

variable (P : RootPairing ι ℝ M N)

private theorem rootSq_eval (i : ι) (x y : N) :
    rootSq P i x y = P.toLinearMap (P.root i) x * P.toLinearMap (P.root i) y := rfl

private theorem reflect_pairing (j : ι) (v : M) (x : N) :
    P.toLinearMap v (P.coreflection j x) = P.toLinearMap (P.reflection j v) x := by
  simp only [RootPairing.coreflection_apply, RootPairing.reflection_apply, map_sub,
    map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    RootPairing.root', RootPairing.coroot', LinearMap.flip_apply]
  rw [mul_comm]

/-- Pulling back by a coreflection permutes the generating squares. -/
private theorem pull_rootSq_span (j : ι) :
    Submodule.span ℝ (range (rootSq P)) ≤
      (Submodule.span ℝ (range (rootSq P))).comap (pullForm (P.coreflection j)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  refine ⟨P.reflectionPerm j i, ?_⟩
  ext x y
  change rootSq P _ x y = rootSq P i (P.coreflection j x) (P.coreflection j y)
  rw [rootSq_eval, rootSq_eval, P.root_reflectionPerm, reflect_pairing, reflect_pairing]

/-- If the Cartan entry is nonzero the mixed term is isolated by a
difference of squares. No assumption on its absolute value is needed. -/
private theorem adjacent_mixed (i j : ι) (hij : P.pairing i j ≠ 0) :
    mixedForm (P.root' i) (P.root' j) ∈ Submodule.span ℝ (range (rootSq P)) := by
  let S := Submodule.span ℝ (range (rootSq P))
  have hs (k : ι) : rootSq P k ∈ S := Submodule.subset_span (mem_range_self k)
  apply (S.smul_mem_iff hij).mp
  have he : P.pairing i j • mixedForm (P.root' i) (P.root' j) =
      rootSq P i + (P.pairing i j)^2 • rootSq P j + (-1 : ℝ) • rootSq P (P.reflectionPerm j i) := by
    ext x y
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      rootSq_eval, mixedForm_apply, P.root_reflectionPerm, P.reflection_apply_root,
      map_sub, map_smul, smul_eq_mul, RootPairing.root']
    ring
  rw [he]
  apply S.add_mem
  · exact S.add_mem (hs i) (S.smul_mem ((P.pairing i j)^2) (hs j))
  · exact S.smul_mem (-1 : ℝ) (hs (P.reflectionPerm j i))

/-- For a fixed root, the vectors whose mixed products are available form
a nonzero invariant subspace. A reflection fixing the root acts by pullback.
For all other reflections the missing direction is already available. -/
private theorem root_mixed [P.IsIrreducible] (i : ι) (v : M) :
    mixedForm (P.root' i) (P.toLinearMap v) ∈ Submodule.span ℝ (range (rootSq P)) := by
  let S := Submodule.span ℝ (range (rootSq P))
  let U := S.comap ((mixedForm (P.root' i)).comp P.toLinearMap)
  suffices U = ⊤ by
    change v ∈ U
    rw [this]
    exact Submodule.mem_top
  apply RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P := P)
  · intro j
    rw [Module.End.mem_invtSubmodule]
    intro w hw
    change P.reflection j w ∈ U
    by_cases hij : P.pairing i j = 0
    · have he : mixedForm (P.root' i) (P.toLinearMap (P.reflection j w)) =
          pullForm (P.coreflection j) (mixedForm (P.root' i) (P.toLinearMap w)) := by
        ext x y
        change mixedForm _ _ x y =
          mixedForm (P.root' i) (P.toLinearMap w) (P.coreflection j x) (P.coreflection j y)
        simp only [mixedForm_apply, RootPairing.root', reflect_pairing, P.reflection_apply_root,
          hij, zero_smul, sub_zero]
      change mixedForm (P.root' i) (P.toLinearMap (P.reflection j w)) ∈ S
      rw [he]
      exact pull_rootSq_span P j hw
    · rw [P.reflection_apply]
      have hroot : P.root j ∈ U := adjacent_mixed P i j hij
      exact U.sub_mem hw (U.smul_mem _ hroot)
  · intro he
    have hroot : P.root i ∈ U := adjacent_mixed P i i (by simp)
    rw [he] at hroot
    exact P.ne_zero i ((Submodule.mem_bot ℝ).mp hroot)

private theorem all_mixed [P.IsIrreducible] (hspan : Submodule.span ℝ (range P.root) = ⊤)
    (f g : Dual ℝ N) : mixedForm f g ∈ Submodule.span ℝ (range (rootSq P)) := by
  let S := Submodule.span ℝ (range (rootSq P))
  have hle : Submodule.span ℝ (range P.root) ≤
      S.comap ((mixedForm g).comp P.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change mixedForm g (P.root' i) ∈ S
    have he : mixedForm g (P.root' i) = mixedForm (P.root' i) g := by
      ext x y
      rw [mixedForm_apply, mixedForm_apply, add_comm]
    rw [he]
    simpa only [LinearMap.apply_symm_toPerfPair_self] using
      root_mixed P i (P.toLinearMap.toPerfPair.symm g)
  rw [hspan] at hle
  have h := hle (Submodule.mem_top (x := P.toLinearMap.toPerfPair.symm f))
  change mixedForm g (P.toLinearMap (P.toLinearMap.toPerfPair.symm f)) ∈ S at h
  rw [LinearMap.apply_symm_toPerfPair_self] at h
  have he : mixedForm f g = mixedForm g f := by
    ext x y
    rw [mixedForm_apply, mixedForm_apply, add_comm]
  rw [he]
  exact h

end

/-- Irreducibility propagates the mixed terms to all pairs. A finite basis
then expands twice each symmetric form as a sum of these terms. -/
theorem lem51_root_squares_span_proved {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (hspan : Submodule.span ℝ (range P.root) = ⊤) :
    Submodule.span ℝ (range (rootSq P)) = symmBilinForms ℝ N := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩ x y
    rw [rootSq_eval, rootSq_eval, mul_comm]
  · have : Module.Finite ℝ M := Module.Finite.of_fg_top <|
      hspan ▸ Submodule.fg_span (R := ℝ) (finite_range P.root)
    have : Module.Finite ℝ N := Module.Finite.of_injective P.flip.toLinearMap
      P.flip.toLinearMap.toPerfPair.injective
    intro B hB
    change ∀ x y, B x y = B y x at hB
    let b := finBasis ℝ N
    have decomp (x y : N) : ∑ i, b.coord i x * B (b i) y = B x y := by
      calc
        _ = B (∑ i, b.coord i x • b i) y := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        _ = B x y := by simp only [Basis.coord_apply, Basis.sum_repr]
    let S := Submodule.span ℝ (range (rootSq P))
    apply (S.smul_mem_iff (show (2 : ℝ) ≠ 0 by norm_num)).mp
    have he : (2 : ℝ) • B = ∑ i, mixedForm (b.coord i) (B (b i)) := by
      ext x y
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, mixedForm_apply,
        Finset.sum_add_distrib]
      simp_rw [mul_comm (B (b _) x)]
      rw [decomp, decomp, hB x y, two_mul]
    rw [he]
    exact S.sum_mem fun _ _ ↦ all_mixed P hspan _ _

end GoldmanDenseOrbits
