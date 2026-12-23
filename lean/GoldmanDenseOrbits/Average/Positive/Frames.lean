-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.NullSets

/-!
# Analytic frames for the common kernel of analytic functionals

For any set of linear functionals on `𝕜^ι` whose coefficients are analytic on a connected open set, the
common kernel is, off the zero set of one analytic function, the kernel of finitely many of them and the
range of one analytic matrix.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All entries are analytic on `U`. -/
def AnMat {κ ι : Type*} (U : Set E) (M : E → Matrix κ ι 𝕜) : Prop :=
  ∀ i j, AnalyticOnNhd ℝ (fun t => M t i j) U

namespace AnMat

variable {κ ι τ : Type*} {U : Set E}

theorem const (M : Matrix κ ι 𝕜) : AnMat U fun _ : E => M := fun _ _ _ _ => analyticAt_const

theorem mono {V : Set E} {M : E → Matrix κ ι 𝕜} (h : AnMat U M) (hV : V ⊆ U) : AnMat V M :=
  fun i j => (h i j).mono hV

theorem congr {M N : E → Matrix κ ι 𝕜} (h : AnMat U M) (hU : IsOpen U) (hMN : ∀ t ∈ U, M t = N t) :
    AnMat U N := fun i j => (h i j).congr hU fun t ht => by simp only [hMN t ht]

theorem add {M N : E → Matrix κ ι 𝕜} (h : AnMat U M) (h' : AnMat U N) :
    AnMat U fun t => M t + N t := fun i j => (h i j).add (h' i j)

theorem sub {M N : E → Matrix κ ι 𝕜} (h : AnMat U M) (h' : AnMat U N) :
    AnMat U fun t => M t - N t := fun i j => (h i j).sub (h' i j)

theorem mul [Fintype ι] {M : E → Matrix κ ι 𝕜} {N : E → Matrix ι τ 𝕜} (h : AnMat U M)
    (h' : AnMat U N) : AnMat U fun t => M t * N t := by
  intro i j t ht
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (h i k t ht).mul (h' k j t ht)

theorem smul {f : E → 𝕜} {M : E → Matrix κ ι 𝕜} (hf : AnalyticOnNhd ℝ f U) (h : AnMat U M) :
    AnMat U fun t => f t • M t := fun i j => hf.mul (h i j)

theorem pow [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι 𝕜} (h : AnMat U M) (m : ℕ) :
    AnMat U fun t => M t ^ m := by
  induction m with
  | zero => simpa using const 1
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem star {M : E → Matrix κ ι 𝕜} (h : AnMat U M) : AnMat U fun t => (M t)ᴴ := by
  intro i j t ht
  exact ((RCLike.conjCLE (K := 𝕜) : 𝕜 →L[ℝ] 𝕜).analyticAt _).comp (h j i t ht)

theorem det [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι 𝕜} (h : AnMat U M) :
    AnalyticOnNhd ℝ (fun t => (M t).det) U := by
  intro t ht
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => h _ _ t ht)

theorem adjugate [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι 𝕜} (h : AnMat U M) :
    AnMat U fun t => (M t).adjugate := by
  intro i j
  simp only [Matrix.adjugate_apply]
  refine det fun k l => ?_
  rcases eq_or_ne k j with rfl | hk
  · simp only [Matrix.updateRow_self]
    exact fun _ _ => analyticAt_const
  · simpa only [Matrix.updateRow_ne hk] using h k l

end AnMat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear independence at one point is detected by an analytic determinant. -/
theorem exists_det_of_linearIndependent {U : Set E} {r : ℕ} (v : E → Fin r → ι → 𝕜)
    (hv : ∀ i j, AnalyticOnNhd ℝ (fun t => v t i j) U) {t₁ : E} (h : LinearIndependent 𝕜 (v t₁)) :
    ∃ B : Matrix ι (Fin r) 𝕜, (Matrix.of (v t₁) * B).det ≠ 0 ∧
      AnalyticOnNhd ℝ (fun t => (Matrix.of (v t) * B).det) U ∧
      ∀ t, (Matrix.of (v t) * B).det ≠ 0 → LinearIndependent 𝕜 (v t) := by
  have hinj : LinearMap.ker (Fintype.linearCombination 𝕜 (v t₁)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Fintype.linearCombination_apply] at hc
    exact funext (Fintype.linearIndependent_iff.mp h c hc)
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hv' : AnMat U fun t => Matrix.of (v t) := hv
  refine ⟨Matrix.of fun k j => Λ (Pi.single k 1) j, ?_, (hv'.mul (AnMat.const _)).det, ?_⟩
  · have h1 : Matrix.of (v t₁) * (Matrix.of fun k j => Λ (Pi.single k 1) j) = 1 := by
      ext i j
      have h2 : Λ (v t₁ i) = Pi.single i 1 := by
        have h3 := LinearMap.congr_fun hΛ (Pi.single i 1)
        rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h3
        exact h3
      have h4 : v t₁ i = ∑ k, v t₁ i k • (Pi.single k 1 : ι → 𝕜) := by
        ext l; simp [Pi.single_apply]
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h5 := congrFun h2 j
      rw [h4, map_sum] at h5
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h5
      simp only [Matrix.of_apply]
      rw [h5]
      simp [eq_comm]
    rw [h1]; simp
  · intro t ht
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h6 : c ᵥ* (Matrix.of (v t) * Matrix.of fun k j => Λ (Pi.single k 1) j) = 0 := by
      rw [← Matrix.vecMul_vecMul]
      have h7 : c ᵥ* Matrix.of (v t) = 0 := by
        rw [← hc]; ext l; simp [Matrix.vecMul, dotProduct]
      rw [h7, Matrix.zero_vecMul]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero ht h6) i

/-- **Analytic frames.** -/
theorem exists_frame {A : Type*} {U : Set E} (hne : U.Nonempty) (ℓ : A → E → ι → 𝕜)
    (hℓ : ∀ a j, AnalyticOnNhd ℝ (fun t => ℓ a t j) U) :
    ∃ (r : ℕ) (α : Fin r → A) (Ξ : E → Matrix ι ι 𝕜) (δ : E → 𝕜),
      AnalyticOnNhd ℝ δ U ∧ (∃ t ∈ U, δ t ≠ 0) ∧ AnMat U Ξ ∧ ∀ t ∈ U, δ t ≠ 0 → ∀ x : ι → 𝕜,
        ((∀ i, ℓ (α i) t ⬝ᵥ x = 0) → ∀ a, ℓ a t ⬝ᵥ x = 0) ∧
        ((∀ a, ℓ a t ⬝ᵥ x = 0) ↔ ∃ y, Ξ t *ᵥ y = x) := by
  let R : Set ℕ := {r | ∃ α : Fin r → A, ∃ t ∈ U, LinearIndependent 𝕜 fun i => ℓ (α i) t}
  have hR0 : R.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨0, Fin.elim0, t, ht, linearIndependent_empty_type⟩
  have hRb : BddAbove R := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro r ⟨α, t, -, h⟩
    simpa using h.fintype_card_le_finrank
  obtain ⟨r, hrR, hrmax⟩ : ∃ r ∈ R, ∀ k ∈ R, k ≤ r :=
    ⟨sSup R, Nat.sSup_mem hR0 hRb, fun k hk => le_csSup hRb hk⟩
  obtain ⟨α, t₁, ht₁, hind⟩ := hrR
  let l : E → Fin r → ι → 𝕜 := fun t i => ℓ (α i) t
  let L : E → Matrix (Fin r) ι 𝕜 := fun t => Matrix.of (l t)
  have hL : AnMat U L := fun i j => hℓ (α i) j
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_det_of_linearIndependent l (fun i j => hℓ (α i) j) hind
  refine ⟨r, α, fun t => (L t * B).det • 1 - B * (L t * B).adjugate * L t, fun t => (L t * B).det,
    hB2, ⟨t₁, ht₁, hB1⟩, ?_, ?_⟩
  · exact (AnMat.smul hB2 (AnMat.const 1)).sub
      (((AnMat.const B).mul (hL.mul (AnMat.const B)).adjugate).mul hL)
  intro t ht hδ x
  have hspan : (∀ i, ℓ (α i) t ⬝ᵥ x = 0) → ∀ a, ℓ a t ⬝ᵥ x = 0 := by
    intro hx a
    have hmem : ℓ a t ∈ Submodule.span 𝕜 (range (l t)) := by
      by_contra hcon
      have h1 : LinearIndependent 𝕜 (Fin.cons (ℓ a t) (l t) : Fin (r + 1) → ι → 𝕜) :=
        (hB3 t hδ).finCons hcon
      have h2 : r + 1 ∈ R := by
        refine ⟨Fin.cons a α, t, ht, ?_⟩
        convert h1 using 1
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [l]
      have := hrmax _ h2
      omega
    refine Submodule.span_induction (p := fun v _ => v ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩; exact hx i
    · simp
    · intro u v _ _ hu hv; rw [add_dotProduct, hu, hv, add_zero]
    · intro c u _ hu; rw [smul_dotProduct, hu, smul_zero]
  refine ⟨hspan, ?_, ?_⟩
  · intro hx
    have hLx : L t *ᵥ x = 0 := funext fun i => hx (α i)
    refine ⟨((L t * B).det)⁻¹ • x, ?_⟩
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul (L t), hLx, smul_zero,
      Matrix.mulVec_zero, sub_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
      mul_inv_cancel₀ hδ, one_smul]
  · rintro ⟨y, rfl⟩
    refine hspan fun i => ?_
    have h3 : L t * ((L t * B).det • 1 - B * (L t * B).adjugate * L t) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, sub_self]
    have h4 := congrFun (Matrix.mulVec_mulVec y (L t)
      ((L t * B).det • 1 - B * (L t * B).adjugate * L t)) i
    rw [h3, Matrix.zero_mulVec] at h4
    exact h4

end GoldmanDenseOrbits.Positive
