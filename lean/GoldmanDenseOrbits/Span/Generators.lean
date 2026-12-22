-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Defs

/-!
# Lickorish's generators are twists about nonseparating curves

Two of Lickorish's curves that meet once satisfy the braid relation, so their twists are conjugate. The
chain `a_1, b_1, c_1, b_2, …` reaches every curve. So each of the `3g - 1` twists, or its inverse, is
`ψ * twistA 0 * ψ⁻¹` for a mapping class `ψ`.
-/

@[expose] public section

namespace GoldmanDenseOrbits.Span

variable {g : ℕ}

theorem mcg_ext {φ ψ : mcg g} (h : ∀ s, (φ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s) =
    (ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s)) : φ = ψ := by
  apply Subtype.ext
  apply MulEquiv.toMonoidHom_injective
  ext s
  exact h s

theorem twistA_apply (i : Fin g) (x : FreeGroup (Gen g)) :
    (twistA i : MulAut (FreeGroup (Gen g))) x =
      FreeGroup.lift (Function.update FreeGroup.of (i, true) (genB i * genA i)) x := rfl

theorem twistB_inv_apply (i : Fin g) (x : FreeGroup (Gen g)) :
    ((twistB i)⁻¹ : mcg g).1 x =
      FreeGroup.lift (Function.update FreeGroup.of (i, false) (genA i * (genB i)⁻¹)) x := rfl

theorem twistC_apply (i j : Fin g) (hij : (i : ℕ) + 1 = j) (x : FreeGroup (Gen g)) :
    (twistC i j hij : MulAut (FreeGroup (Gen g))) x =
      FreeGroup.lift (twistCFun i j (curveC i j)) x := rfl

/-- The braid relation for `a_i` and `b_i`. -/
theorem braid_AB (i : Fin g) :
    twistA i * (twistB i)⁻¹ * twistA i = (twistB i)⁻¹ * twistA i * (twistB i)⁻¹ := by
  refine mcg_ext fun s => ?_
  change (twistA i).1 (((twistB i)⁻¹ : mcg g).1 ((twistA i).1 _)) =
    ((twistB i)⁻¹ : mcg g).1 ((twistA i).1 (((twistB i)⁻¹ : mcg g).1 _))
  simp only [twistA_apply, twistB_inv_apply]
  obtain ⟨k, _ | _⟩ := s <;> rcases eq_or_ne k i with rfl | hk <;>
    simp [genA, genB, mul_assoc, *]

/-- The braid relation for `c_i` and `b_i`. -/
theorem braid_CB (i j : Fin g) (hij : (i : ℕ) + 1 = j) :
    (twistB i)⁻¹ * twistC i j hij * (twistB i)⁻¹ = twistC i j hij * (twistB i)⁻¹ * twistC i j hij := by
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  refine mcg_ext fun s => ?_
  change ((twistB i)⁻¹ : mcg g).1 ((twistC i j hij).1 (((twistB i)⁻¹ : mcg g).1 _)) =
    (twistC i j hij).1 (((twistB i)⁻¹ : mcg g).1 ((twistC i j hij).1 _))
  simp only [twistC_apply, twistB_inv_apply]
  obtain ⟨k, _ | _⟩ := s <;> rcases eq_or_ne k i with rfl | hk <;>
    rcases eq_or_ne k j with rfl | hk' <;>
    simp_all [twistCFun, curveC, genA, genB, hne.symm] <;> group

/-- The braid relation for `c_i` and `b_{i+1}`. -/
theorem braid_CB' (i j : Fin g) (hij : (i : ℕ) + 1 = j) :
    twistC i j hij * (twistB j)⁻¹ * twistC i j hij = (twistB j)⁻¹ * twistC i j hij * (twistB j)⁻¹ := by
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  refine mcg_ext fun s => ?_
  change (twistC i j hij).1 (((twistB j)⁻¹ : mcg g).1 ((twistC i j hij).1 _)) =
    ((twistB j)⁻¹ : mcg g).1 ((twistC i j hij).1 (((twistB j)⁻¹ : mcg g).1 _))
  simp only [twistC_apply, twistB_inv_apply]
  obtain ⟨k, _ | _⟩ := s <;> rcases eq_or_ne k i with rfl | hk <;>
    rcases eq_or_ne k j with rfl | hk' <;>
    simp_all [twistCFun, curveC, genA, genB, hne.symm] <;> group

section

variable [NeZero g]

/-- `φ` is the twist about the image of `a_1` under a mapping class. -/
def IsTwist (φ : mcg g) : Prop := ∃ ψ : mcg g, φ = twist ψ

theorem IsTwist.of_braid {a b : mcg g} (ha : IsTwist a) (h : a * b * a = b * a * b) : IsTwist b := by
  obtain ⟨ψ, rfl⟩ := ha
  refine ⟨twist ψ * b * ψ, ?_⟩
  have h1 : b = twist ψ * b * twist ψ * (twist ψ * b)⁻¹ := by
    rw [h, mul_assoc b, mul_inv_cancel_right]
  calc b = twist ψ * b * twist ψ * (twist ψ * b)⁻¹ := h1
    _ = _ := by simp only [twist, mul_inv_rev, mul_assoc]

theorem isTwist_twistB_inv (i : Fin g) : IsTwist (twistB i)⁻¹ := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero =>
    have h0 : IsTwist (twistA (0 : Fin g)) := ⟨1, by simp [twist]⟩
    exact h0.of_braid (braid_AB 0)
  | succ i ih =>
    have hi' : i < g := by omega
    have h1 := (ih hi').of_braid (braid_CB ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl)
    exact h1.of_braid (braid_CB' ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl)

/-- Every twist of Lickorish or its inverse is a twist about the image of `a_1`. -/
theorem lickorish_isTwist {φ : mcg g} (h : φ ∈ lickorishTwists g) :
    ∃ ψ : mcg g, φ = twist ψ ∨ φ = (twist ψ)⁻¹ := by
  rcases h with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
  · obtain ⟨ψ, hψ⟩ := (isTwist_twistB_inv i).of_braid (braid_AB i).symm
    exact ⟨ψ, Or.inl hψ⟩
  · obtain ⟨ψ, hψ⟩ := isTwist_twistB_inv i
    exact ⟨ψ, Or.inr (inv_eq_iff_eq_inv.mp hψ)⟩
  · obtain ⟨ψ, hψ⟩ := (isTwist_twistB_inv i).of_braid (braid_CB i j hij)
    exact ⟨ψ, Or.inl hψ⟩

end

end GoldmanDenseOrbits.Span
