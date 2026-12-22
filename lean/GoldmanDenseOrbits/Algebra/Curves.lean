-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import GoldmanDenseOrbits.Main.TwistGroup

/-!
# Curves meeting once

* `flipClass g`: a mapping class with `a_1 ↦ b_1`, `b_1 ↦ a_1⁻¹`. So `b_1` is a nonseparating curve and the pair
  `(b_1, a_1⁻¹)` is again a standard pair.
* `slideClass g k`: a mapping class with `a_1 ↦ a_1 ^ k b_1`.
* `connected_of_curves`: vectors attached to curves are connected if those of curves meeting once are. Of
  Lickorish's generators only the twist about `b_1` moves `a_1`, and `a_1` and its image both meet `b_1` once.
-/

@[expose] public section

open scoped commutatorElement
open Set

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {g : ℕ}

/-- Inner automorphisms are mapping classes. -/
def innerClass (w : FreeGroup (Gen g)) : mcg g := ⟨MulAut.conj w, isConj_iff.mpr ⟨w, rfl⟩⟩

theorem innerClass_apply (w x : FreeGroup (Gen g)) :
    (innerClass w : MulAut (FreeGroup (Gen g))) x = w * x * w⁻¹ := rfl

theorem mcg_mul_apply (φ ψ : mcg g) (x : FreeGroup (Gen g)) :
    ((φ * ψ : mcg g) : MulAut (FreeGroup (Gen g))) x =
      (φ : MulAut (FreeGroup (Gen g))) ((ψ : MulAut (FreeGroup (Gen g))) x) := rfl

variable [NeZero g]

theorem twistA_a : (twistA (0 : Fin g) : MulAut (FreeGroup (Gen g))) (genA 0) = genA 0 := by
  simp [twistA, genA]

theorem twistA_b : (twistA (0 : Fin g) : MulAut (FreeGroup (Gen g))) (genB 0) = genB 0 * genA 0 := by
  simp [twistA, genB]

theorem twistA_inv_a : ((twistA (0 : Fin g))⁻¹ : mcg g).1 (genA 0) = genA 0 :=
  (MulEquiv.symm_apply_eq (twistA (0 : Fin g)).1).mpr twistA_a.symm

theorem twistA_inv_b : ((twistA (0 : Fin g))⁻¹ : mcg g).1 (genB 0) = genB 0 * (genA 0)⁻¹ :=
  (MulEquiv.symm_apply_eq (twistA (0 : Fin g)).1).mpr (by
    rw [map_mul, map_inv, twistA_a, twistA_b, mul_inv_cancel_right])

theorem twistB_a : (twistB (0 : Fin g) : MulAut (FreeGroup (Gen g))) (genA 0) = genA 0 * genB 0 := by
  simp [twistB, genA]

theorem twistB_b : (twistB (0 : Fin g) : MulAut (FreeGroup (Gen g))) (genB 0) = genB 0 := by
  simp [twistB, genB]

/-- The mapping class `a_1 ↦ b_1`, `b_1 ↦ a_1⁻¹`. -/
def flipClass (g : ℕ) [NeZero g] : mcg g :=
  innerClass (genA 0)⁻¹ * (twistA 0)⁻¹ * twistB 0 * (twistA 0)⁻¹

theorem flipClass_a : (flipClass g : MulAut (FreeGroup (Gen g))) (genA 0) = genB 0 := by
  rw [flipClass, mcg_mul_apply, mcg_mul_apply, mcg_mul_apply, twistA_inv_a, twistB_a, map_mul,
    twistA_inv_a, twistA_inv_b, innerClass_apply]
  group

theorem flipClass_b : (flipClass g : MulAut (FreeGroup (Gen g))) (genB 0) = (genA 0)⁻¹ := by
  rw [flipClass, mcg_mul_apply, mcg_mul_apply, mcg_mul_apply, twistA_inv_b]
  simp only [map_mul, map_inv, twistB_a, twistB_b, twistA_inv_a, twistA_inv_b, innerClass_apply]
  group

theorem twistA_pow_b (k : ℕ) :
    ((twistA (0 : Fin g) ^ k : mcg g) : MulAut (FreeGroup (Gen g))) (genB 0) = genB 0 * genA 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mcg_mul_apply, ih, map_mul, map_pow, twistA_a, twistA_b, pow_succ', mul_assoc]

/-- A mapping class with `a_1 ↦ a_1 ^ k b_1`. -/
def slideClass (g : ℕ) [NeZero g] (k : ℕ) : mcg g :=
  innerClass (genA 0 ^ k) * twistA 0 ^ k * flipClass g

theorem slideClass_a (k : ℕ) :
    (slideClass g k : MulAut (FreeGroup (Gen g))) (genA 0) = genA 0 ^ k * genB 0 := by
  rw [slideClass, mcg_mul_apply, mcg_mul_apply, flipClass_a, twistA_pow_b, innerClass_apply]
  group

/-! ### The curves -/

theorem curve_flip (ψ : mcg g) : curve (ψ * flipClass g) = curveB ψ := by
  rw [curve, curveB, mcg_mul_apply, flipClass_a]

theorem curveB_flip (ψ : mcg g) : curveB (ψ * flipClass g) = (curve ψ)⁻¹ := by
  rw [curve, curveB, mcg_mul_apply, flipClass_b, map_inv, map_inv]

theorem curve_slide (ψ : mcg g) (k : ℕ) : curve (ψ * slideClass g k) = curve ψ ^ k * curveB ψ := by
  rw [curve, curve, curveB, mcg_mul_apply, slideClass_a, map_mul, map_pow, map_mul, map_pow]

theorem curve_eq_of_fix {τ : mcg g} (h : (τ : MulAut (FreeGroup (Gen g))) (genA 0) = genA 0)
    (ψ : mcg g) : curve (ψ * τ) = curve ψ := by
  rw [curve, curve, mcg_mul_apply, h]

/-! ### Connectivity -/

/-- Lickorish's generators other than the twist about `b_1` fix `a_1`. -/
theorem lickorish_fix {τ : mcg g} (h : τ ∈ lickorishTwists g) :
    (τ : MulAut (FreeGroup (Gen g))) (genA 0) = genA 0 ∨ τ = twistB 0 := by
  rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
  · left; simp [twistA, genA]
  · by_cases hi : i = 0
    · right; rw [hi]
    · left; simp [twistB, genA, Ne.symm hi]
  · left
    have hj : (0 : Fin g) ≠ j := by
      rintro rfl
      simp at hij
    simp [twistC, twistCFun, genA, hj]

/-- Let vectors be attached to the elements of the surface group, invariantly under conjugation, and let
any two vectors of a curve have a common neighbour at every curve that meets it once, and vice versa.
Then the vectors of all nonseparating curves are connected. -/
theorem connected_of_curves (hgen : LickorishGenerate g) {E : Type*} (r : E → E → Prop)
    (hr : ∀ a b, r a b → r b a) (X : SurfaceGroup g → Set E) (hconj : ∀ x w, X (w * x * w⁻¹) = X x)
    (h1 : ∀ ψ : mcg g, ∀ e ∈ X (curve ψ), ∀ e' ∈ X (curve ψ), ∃ f ∈ X (curveB ψ), r e f ∧ r e' f)
    (h2 : ∀ ψ : mcg g, ∀ f ∈ X (curveB ψ), ∃ e ∈ X (curve ψ), r e f) (ψ ψ' : mcg g) :
    ∀ e ∈ X (curve ψ), ∀ e' ∈ X (curve ψ'), Relation.ReflTransGen r e e' := by
  -- the relation on elements of the surface group
  let C : SurfaceGroup g → SurfaceGroup g → Prop := fun x y =>
    ((X x).Nonempty ↔ (X y).Nonempty) ∧ ∀ e ∈ X x, ∀ e' ∈ X y, Relation.ReflTransGen r e e'
  have hsymm : ∀ e e', Relation.ReflTransGen r e e' → Relation.ReflTransGen r e' e := by
    intro e e' h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (hr _ _ hbc) ih
  have Csymm : ∀ x y, C x y → C y x := fun x y h =>
    ⟨h.1.symm, fun e he e' he' => hsymm _ _ (h.2 e' he' e he)⟩
  have Ctrans : ∀ x y z, C x y → C y z → C x z := by
    intro x y z hxy hyz
    refine ⟨hxy.1.trans hyz.1, fun e he e' he' => ?_⟩
    obtain ⟨f, hf⟩ := hxy.1.mp ⟨e, he⟩
    exact (hxy.2 e he f hf).trans (hyz.2 f hf e' he')
  have Crefl : ∀ φ : mcg g, C (curve φ) (curve φ) := by
    refine fun φ => ⟨Iff.rfl, fun e he e' he' => ?_⟩
    obtain ⟨f, -, hf, hf'⟩ := h1 φ e he e' he'
    exact .tail (.single hf) (hr _ _ hf')
  have Cflip : ∀ φ : mcg g, C (curve φ) (curveB φ) := by
    refine fun φ => ⟨⟨fun ⟨e, he⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩, fun e he f hf => ?_⟩
    · obtain ⟨f, hf, -⟩ := h1 φ e he e he
      exact ⟨f, hf⟩
    · obtain ⟨e, he, -⟩ := h2 φ f hf
      exact ⟨e, he⟩
    · obtain ⟨e', he', h'⟩ := h2 φ f hf
      exact ((Crefl φ).2 e he e' he').tail h'
  -- a generator does not leave the class
  have Cgen : ∀ τ ∈ lickorishTwists g, ∀ φ : mcg g, C (curve φ) (curve (φ * τ)) := by
    intro τ hτ φ
    rcases lickorish_fix hτ with h | rfl
    · rw [curve_eq_of_fix h]; exact Crefl φ
    · have h3 : curveB (φ * twistB 0) = curveB φ := by rw [curveB, curveB, mcg_mul_apply, twistB_b]
      have h4 := Cflip (φ * twistB 0)
      rw [h3] at h4
      exact Ctrans _ _ _ (Cflip φ) (Csymm _ _ h4)
  have Cclosure : ∀ τ ∈ Subgroup.closure (lickorishTwists g), ∀ φ : mcg g,
      C (curve φ) (curve (φ * τ)) := by
    intro τ hτ
    induction hτ using Subgroup.closure_induction with
    | mem τ hτ => exact Cgen τ hτ
    | one => intro φ; rw [mul_one]; exact Crefl φ
    | mul a b _ _ ha hb => intro φ; rw [← mul_assoc]; exact Ctrans _ _ _ (ha φ) (hb _)
    | inv a _ ha =>
      intro φ
      have h3 := ha (φ * a⁻¹)
      rw [inv_mul_cancel_right] at h3
      exact Csymm _ _ h3
  -- every curve is reached from `a_1`
  have Call : ∀ φ : mcg g, C (curve 1) (curve φ) := by
    intro φ
    obtain ⟨τ, hτ, w, hw⟩ := hgen φ
    have h3 : curve φ = PresentedGroup.mk {relator g} w * curve τ *
        (PresentedGroup.mk {relator g} w)⁻¹ := by
      rw [curve, hw, map_mul, map_mul, map_inv]; rfl
    have h4 := Cclosure τ hτ 1
    rw [one_mul] at h4
    have h5 : X (curve φ) = X (curve τ) := by rw [h3, hconj]
    refine ⟨by rw [h5]; exact h4.1, by rw [h5]; exact h4.2⟩
  exact (Ctrans _ _ _ (Csymm _ _ (Call ψ)) (Call ψ')).2

end GoldmanDenseOrbits.MaximalAlgebra
