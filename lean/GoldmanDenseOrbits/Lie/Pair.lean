-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairSpans
public import GoldmanDenseOrbits.Lie.PairDense

/-!
# Pairs in general position

A pair is in general position if countably many polynomials do not vanish at it. The polynomials are those
that detect generic elements, applied to each member of the pair, and four determinants: for the squares of
the vectors of the fixed algebra (Lemma 5.1), for the pairing of the two fixed algebras in both orders, and
for the density of the generated group. All of them are invariant under simultaneous conjugation.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits

open PairPos

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

namespace PairPos

theorem PolyFun.eval_fst (p : MvPolynomial (Fin n × Fin n × Bool) ℝ) :
    PolyFun fun A _ : G => MvPolynomial.eval (matCoords (toMat A)) p :=
  ⟨MvPolynomial.rename (fun s => (false, s)) p, fun A B => by rw [MvPolynomial.eval_rename]; rfl⟩

theorem PolyFun.eval_snd (p : MvPolynomial (Fin n × Fin n × Bool) ℝ) :
    PolyFun fun _ B : G => MvPolynomial.eval (matCoords (toMat B)) p :=
  ⟨MvPolynomial.rename (fun s => (true, s)) p, fun A B => by rw [MvPolynomial.eval_rename]; rfl⟩

/-- Countably many polynomial functions, invariant and not identically zero, that force a good pair. -/
theorem goodPairStmt_of_family {ι : Type} [Countable ι] [Nonempty ι] (f : ι → G → G → ℝ)
    (h1 : ∀ i, PolyFun (f i)) (h2 : ∀ i, ∀ a A B : G, f i (a * A * a⁻¹) (a * B * a⁻¹) = f i A B)
    (h3 : ∀ i, ∃ A B : G, f i A B ≠ 0) (h4 : ∀ A B : G, (∀ i, f i A B ≠ 0) → IsGoodPair A B) :
    GoodPairStmt G := by
  choose p hp using h1
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨fun k => p (e k), fun k a A B => ?_, fun k => ?_, fun A B h => h4 A B fun i => ?_⟩
  · rw [hp, hp, h2]
  · obtain ⟨A, B, h⟩ := h3 (e k)
    exact ⟨A, B, by rwa [hp]⟩
  · obtain ⟨k, rfl⟩ := he i
    have h5 := h k
    rwa [hp] at h5

end PairPos

/-- Lemma 5.1 and the general position of pairs: countably many polynomials, invariant under simultaneous
conjugation and not identically zero, such that every pair at which none of them vanishes is good. -/
theorem goodPair (hL : LieFacts G) (hgen : GenericStmt G)
    (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) (hconn : ConnectedSpace G) : GoodPairStmt G := by
  have : CompactSpace G := compactSpace_of_isClosed hG
  obtain ⟨A₀, hA₀⟩ := exists_generic hL hgen
  obtain ⟨q, hq1, hq2, hq3⟩ := hgen
  obtain ⟨B₁, N, k, k', hN, hB₁⟩ := exists_pSq hL hA₀
  obtain ⟨s, B₂, hB₂⟩ := exists_pDense hL hA₀
  let f : (ℕ ⊕ ℕ) ⊕ Fin 4 → G → G → ℝ := fun i A B => match i with
    | .inl (.inl m) => MvPolynomial.eval (matCoords (toMat A)) (q m)
    | .inl (.inr m) => MvPolynomial.eval (matCoords (toMat B)) (q m)
    | .inr 0 => pSq A (fun j => A ^ k j * B) (fun j => A ^ k' j * B)
    | .inr 1 => pPair A B
    | .inr 2 => pPair B A
    | .inr 3 => pDense s A B
  refine goodPairStmt_of_family f ?_ ?_ ?_ ?_
  · rintro ((m | m) | i)
    · exact .eval_fst _
    · exact .eval_snd _
    · fin_cases i
      · exact .pSq PolyG.fst (fun j => (PolyG.fst.zpow (k j)).mul PolyG.snd)
          (fun j => (PolyG.fst.zpow (k' j)).mul PolyG.snd)
      · exact .pPair PolyG.fst PolyG.snd
      · exact .pPair PolyG.snd PolyG.fst
      · exact .pDense s
  · rintro ((m | m) | i) a A B
    · exact hq1 m a A
    · exact hq1 m a B
    · fin_cases i
      · have h1 : ∀ i : ℤ, (a * A * a⁻¹) ^ i * (a * B * a⁻¹) = a * (A ^ i * B) * a⁻¹ := fun i => by
          rw [conj_zpow]; group
        change pSq (a * A * a⁻¹) (fun j => (a * A * a⁻¹) ^ k j * (a * B * a⁻¹))
          (fun j => (a * A * a⁻¹) ^ k' j * (a * B * a⁻¹)) = _
        simp only [h1]
        exact pSq_conj hL a A _ _
      · exact pPair_conj hL a A B
      · exact pPair_conj hL a B A
      · exact pDense_conj hL s a A B
  · rintro ((m | m) | i)
    · obtain ⟨h, hh⟩ := hq2 m
      exact ⟨h, 1, hh⟩
    · obtain ⟨h, hh⟩ := hq2 m
      exact ⟨1, h, hh⟩
    · fin_cases i
      · exact ⟨A₀, B₁, hB₁⟩
      · exact ⟨A₀, A₀, pPair_self hL hA₀.regular⟩
      · exact ⟨A₀, A₀, pPair_self hL hA₀.regular⟩
      · exact ⟨A₀, B₂, hB₂⟩
  · intro A B h
    have hA : IsGenericElt A := hq3 A fun m => h (.inl (.inl m))
    have hB : IsGenericElt B := hq3 B fun m => h (.inl (.inr m))
    refine ⟨hA, hB, dense_of_pDense hL hA hB (h (.inr 3)), fun W hW e he => ?_, fun W hW e he h1 => ?_,
      fun W hW e he h1 => ?_⟩
    · exact spans_of_pSq hL hA₀ hA hN (h (.inr 0)) W hW e he
    · exact pairing_of_pPair hL (h (.inr 1)) W hW e he h1
    · exact pairing_of_pPair hL (h (.inr 2)) W hW e he fun f hf => by rw [ip_comm]; exact h1 f hf

end GoldmanDenseOrbits
