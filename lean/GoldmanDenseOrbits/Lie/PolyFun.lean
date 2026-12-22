-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# Polynomial functions on the group and the rank of `M h - 1`

* `polyFun G`: the real polynomial functions of the matrix coordinates, as functions on `G`.
* `polyFunK G 𝕜`: the functions to `𝕜 = ℝ, ℂ` with polynomial real and imaginary parts.
* `exists_rank_poly`: for a unitary representation `M` with polynomial entries, one polynomial class
  function that is not identically zero detects the elements `h` with the smallest space of vectors
  fixed by `M h`. It is a coefficient of the characteristic polynomial of `(M h - 1)ᴴ (M h - 1)`.
-/

@[expose] public noncomputable section

open Matrix

namespace GoldmanDenseOrbits.GeneralPosition

variable {n : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))

/-! ### Polynomial functions -/

/-- The polynomial functions on `G` in the real and imaginary parts of the entries. -/
def polyFun : Subalgebra ℝ (G → ℝ) :=
  (MvPolynomial.aeval (R := ℝ)
    fun (s : Fin n × Fin n × Bool) (h : G) => matCoords (toMat h) s).range

theorem aeval_matCoords_apply (q : MvPolynomial (Fin n × Fin n × Bool) ℝ) (h : G) :
    MvPolynomial.aeval (R := ℝ) (fun (s : Fin n × Fin n × Bool) (h : G) => matCoords (toMat h) s) q h =
      MvPolynomial.eval (matCoords (toMat h)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

variable {G}

theorem mem_polyFun {f : G → ℝ} : f ∈ polyFun G ↔ ∃ q : MvPolynomial (Fin n × Fin n × Bool) ℝ,
    ∀ h : G, MvPolynomial.eval (matCoords (toMat h)) q = f h := by
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, fun h => by rw [← aeval_matCoords_apply]; exact congrFun hq h⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, funext fun h => (aeval_matCoords_apply G q h).trans (hq h)⟩

/-- Induction over polynomial functions: a subalgebra with the coordinates contains all of them. -/
theorem polyFun_le (A : Subalgebra ℝ (G → ℝ))
    (hA : ∀ s, (fun h : G => matCoords (toMat h) s) ∈ A) : polyFun G ≤ A := by
  rintro _ ⟨q, rfl⟩
  change MvPolynomial.aeval _ q ∈ A
  induction q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p s hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact A.mul_mem hp (hA s)

theorem coord_mem_polyFun (s : Fin n × Fin n × Bool) :
    (fun h : G => matCoords (toMat h) s) ∈ polyFun G :=
  mem_polyFun.mpr ⟨MvPolynomial.X s, fun h => by simp⟩

theorem continuous_toMat : Continuous (toMat : G → Mat n) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_matCoords (s : Fin n × Fin n × Bool) :
    Continuous fun A : Mat n => matCoords A s := by
  obtain ⟨i, j, b⟩ := s
  cases b
  · exact Complex.continuous_re.comp (continuous_apply_apply i j)
  · exact Complex.continuous_im.comp (continuous_apply_apply i j)

theorem continuous_of_mem_polyFun {f : G → ℝ} (hf : f ∈ polyFun G) : Continuous f := by
  let A : Subalgebra ℝ (G → ℝ) :=
    { carrier := {f | Continuous f}
      mul_mem' := fun h1 h2 => h1.mul h2
      add_mem' := fun h1 h2 => h1.add h2
      algebraMap_mem' := fun r => continuous_const }
  exact polyFun_le A (fun s => (continuous_matCoords s).comp continuous_toMat) hf

variable (G) (𝕜 : Type*) [RCLike 𝕜]

/-- The functions with polynomial real and imaginary parts. -/
def polyFunK : Subalgebra ℝ (G → 𝕜) where
  carrier := {f | (fun h => RCLike.re (f h)) ∈ polyFun G ∧ (fun h => RCLike.im (f h)) ∈ polyFun G}
  mul_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor
    · have := sub_mem (mul_mem h1 h3) (mul_mem h2 h4)
      simpa [Pi.mul_def, Pi.sub_def] using! this
    · have := add_mem (mul_mem h1 h4) (mul_mem h2 h3)
      simpa [Pi.mul_def, Pi.add_def] using! this
  add_mem' := by
    rintro f g ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor
    · simpa [Pi.add_def] using! add_mem h1 h3
    · simpa [Pi.add_def] using! add_mem h2 h4
  algebraMap_mem' := by
    intro r
    constructor
    · simpa [Pi.algebraMap_def] using! (polyFun G).algebraMap_mem r
    · have h0 : (fun _ : G => (0 : ℝ)) ∈ polyFun G := (polyFun G).zero_mem
      convert! h0 using 2
      simp

variable {G 𝕜}

theorem const_mem_polyFunK (c : 𝕜) : (fun _ : G => c) ∈ polyFunK G 𝕜 :=
  ⟨(polyFun G).algebraMap_mem (RCLike.re c), (polyFun G).algebraMap_mem (RCLike.im c)⟩

theorem star_mem_polyFunK {f : G → 𝕜} (hf : f ∈ polyFunK G 𝕜) :
    (fun h => star (f h)) ∈ polyFunK G 𝕜 := by
  refine ⟨by simpa using! hf.1, ?_⟩
  simpa [Pi.neg_def] using! neg_mem hf.2

theorem sum_mem_polyFunK {ι : Type*} (s : Finset ι) {f : ι → G → 𝕜}
    (hf : ∀ i ∈ s, f i ∈ polyFunK G 𝕜) : (fun h => ∑ i ∈ s, f i h) ∈ polyFunK G 𝕜 := by
  have := sum_mem (S := polyFunK G 𝕜) hf
  convert! this using 1
  ext h; simp

theorem prod_mem_polyFunK {ι : Type*} (s : Finset ι) {f : ι → G → 𝕜}
    (hf : ∀ i ∈ s, f i ∈ polyFunK G 𝕜) : (fun h => ∏ i ∈ s, f i h) ∈ polyFunK G 𝕜 := by
  have := prod_mem (S := polyFunK G 𝕜) hf
  convert! this using 1
  ext h; simp

theorem ofReal_mem_polyFunK {f : G → ℝ} (hf : f ∈ polyFun G) :
    (fun h => (f h : 𝕜)) ∈ polyFunK G 𝕜 :=
  have h0 : (fun _ : G => (0 : ℝ)) ∈ polyFun G := (polyFun G).zero_mem
  ⟨by simpa using! hf, by simpa only [RCLike.ofReal_im] using h0⟩

theorem normSq_mem_polyFun {f : G → 𝕜} (hf : f ∈ polyFunK G 𝕜) :
    (fun h => RCLike.normSq (f h)) ∈ polyFun G := by
  have := add_mem (mul_mem hf.1 hf.1) (mul_mem hf.2 hf.2)
  simpa [RCLike.normSq_apply, Pi.mul_def, Pi.add_def] using! this

theorem entry_mem_polyFunK (i j : Fin n) : (fun h : G => toMat h i j) ∈ polyFunK G ℂ :=
  ⟨coord_mem_polyFun (i, j, false), coord_mem_polyFun (i, j, true)⟩

section Mat

variable {ι : Type*} [Fintype ι]

theorem matMul_mem_polyFunK {A B : G → Matrix ι ι 𝕜} (hA : ∀ i j, (fun h => A h i j) ∈ polyFunK G 𝕜)
    (hB : ∀ i j, (fun h => B h i j) ∈ polyFunK G 𝕜) (i j : ι) :
    (fun h => (A h * B h) i j) ∈ polyFunK G 𝕜 := by
  simp only [Matrix.mul_apply]
  exact sum_mem_polyFunK _ fun k _ => mul_mem (hA i k) (hB k j)

/-- The entries of `h ^ m` are polynomial in those of `h`. -/
theorem pow_entry_mem_polyFunK (m : ℕ) (i j : Fin n) :
    (fun h : G => toMat (h ^ m) i j) ∈ polyFunK G ℂ := by
  induction m generalizing i j with
  | zero => simpa using const_mem_polyFunK _
  | succ m ih =>
    simp only [pow_succ, toMat_mul]
    exact matMul_mem_polyFunK ih entry_mem_polyFunK i j

/-- Polynomial functions of `h ^ m` are polynomial in `h`. -/
theorem comp_pow_mem_polyFun {f : G → ℝ} (hf : f ∈ polyFun G) (m : ℕ) :
    (fun h => f (h ^ m)) ∈ polyFun G := by
  let A : Subalgebra ℝ (G → ℝ) :=
    { carrier := {f | (fun h => f (h ^ m)) ∈ polyFun G}
      mul_mem' := fun h1 h2 => (polyFun G).mul_mem h1 h2
      add_mem' := fun h1 h2 => (polyFun G).add_mem h1 h2
      algebraMap_mem' := fun r => (polyFun G).algebraMap_mem r }
  refine polyFun_le A ?_ hf
  rintro ⟨i, j, b⟩
  cases b
  · exact (pow_entry_mem_polyFunK m i j).1
  · exact (pow_entry_mem_polyFunK m i j).2

variable [DecidableEq ι]

/-- The coefficients of the characteristic polynomial are polynomial in the entries. -/
theorem charpoly_coeff_mem_polyFunK {N : G → Matrix ι ι 𝕜}
    (hN : ∀ i j, (fun h => N h i j) ∈ polyFunK G 𝕜) (k : ℕ) :
    (fun h => (N h).charpoly.coeff k) ∈ polyFunK G 𝕜 := by
  let N' : Matrix ι ι (polyFunK G 𝕜) := Matrix.of fun i j => ⟨_, hN i j⟩
  let ev (h : G) : polyFunK G 𝕜 →+* 𝕜 :=
    (Pi.evalRingHom (fun _ : G => 𝕜) h).comp (polyFunK G 𝕜).toSubring.subtype
  have h1 (h : G) : N h = N'.map (ev h) := by ext i j; rfl
  have h2 : (fun h => (N h).charpoly.coeff k) = ((N'.charpoly.coeff k : polyFunK G 𝕜) : G → 𝕜) := by
    funext h
    rw [h1, Matrix.charpoly_map, Polynomial.coeff_map]
    rfl
  rw [h2]
  exact (N'.charpoly.coeff k).2

end Mat

/-! ### The multiplicity of the root zero of a Hermitian matrix -/

section Hermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

open Polynomial in
theorem charpoly_factor (hA : A.IsHermitian) : ∃ Q : Polynomial 𝕜, Q.coeff 0 ≠ 0 ∧
    A.charpoly = X ^ (Fintype.card ι - A.rank) * Q := by
  classical
  let Z := Finset.univ.filter fun i => hA.eigenvalues i = 0
  let Y := Finset.univ.filter fun i => ¬ hA.eigenvalues i = 0
  refine ⟨∏ i ∈ Y, (X - C (hA.eigenvalues i : 𝕜)), ?_, ?_⟩
  · rw [Polynomial.coeff_zero_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simpa using (Finset.mem_filter.mp hi).2
  · have h1 : A.rank = Y.card := by
      rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have h2 : Z.card + Y.card = Fintype.card ι := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have h3 : Fintype.card ι - A.rank = Z.card := by omega
    rw [h3, hA.charpoly_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => hA.eigenvalues i = 0), ← Finset.prod_const]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
    simp

theorem coeff_charpoly_ne_zero (hA : A.IsHermitian) :
    A.charpoly.coeff (Fintype.card ι - A.rank) ≠ 0 := by
  obtain ⟨Q, h1, h2⟩ := charpoly_factor hA
  rw [h2, Polynomial.coeff_X_pow_mul']
  simpa using h1

theorem le_of_coeff_charpoly_ne_zero (hA : A.IsHermitian) {k : ℕ} (hk : A.charpoly.coeff k ≠ 0) :
    Fintype.card ι - A.rank ≤ k := by
  obtain ⟨Q, h1, h2⟩ := charpoly_factor hA
  rw [h2, Polynomial.coeff_X_pow_mul'] at hk
  by_contra h
  simp [h] at hk

end Hermitian

/-! ### Detecting the smallest fixed space -/

section Detect

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped ComplexOrder in
/-- A polynomial class function that detects the largest rank of `M h - 1`. -/
theorem exists_rank_poly (M : G →* Matrix ι ι 𝕜) (hstar : ∀ h, (M h)ᴴ = M h⁻¹)
    (hM : ∀ i j, (fun h => M h i j) ∈ polyFunK G 𝕜) :
    ∃ f ∈ polyFun G, (∀ a h, f (a * h * a⁻¹) = f h) ∧ (∃ h, f h ≠ 0) ∧
      ∀ h, f h ≠ 0 → ∀ k, (M k - 1).rank ≤ (M h - 1).rank := by
  let N : G → Matrix ι ι 𝕜 := fun h => (M h - 1)ᴴ * (M h - 1)
  have hN : ∀ h, (N h).IsHermitian := fun h => Matrix.isHermitian_conjTranspose_mul_self _
  have hrank : ∀ h, (N h).rank = (M h - 1).rank := fun h => Matrix.rank_conjTranspose_mul_self _
  have hle : ∀ h, (N h).rank ≤ Fintype.card ι := fun h => Matrix.rank_le_card_width _
  -- the smallest multiplicity of the root zero
  obtain ⟨h₀, hmin⟩ : ∃ h₀, ∀ h, Fintype.card ι - (N h₀).rank ≤ Fintype.card ι - (N h).rank := by
    obtain ⟨h₀, h1⟩ := Nat.sInf_mem (Set.range_nonempty fun h => Fintype.card ι - (N h).rank)
    exact ⟨h₀, fun h => (le_of_eq h1).trans (Nat.sInf_le ⟨h, rfl⟩)⟩
  have hentry : ∀ i j, (fun h => N h i j) ∈ polyFunK G 𝕜 := by
    have h1 : ∀ i j, (fun h => (M h - 1) i j) ∈ polyFunK G 𝕜 := fun i j =>
      (polyFunK G 𝕜).sub_mem (hM i j) (const_mem_polyFunK ((1 : Matrix ι ι 𝕜) i j))
    exact matMul_mem_polyFunK (fun i j => star_mem_polyFunK (h1 j i)) h1
  have hconj : ∀ a h, (N (a * h * a⁻¹)).charpoly = (N h).charpoly := by
    intro a h
    have ha : M a⁻¹ * M a = 1 := by rw [← map_mul]; simp
    have ha' : M a * M a⁻¹ = 1 := by rw [← map_mul]; simp
    have h1 : M (a * h * a⁻¹) - 1 = M a * (M h - 1) * M a⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, ha', map_mul, map_mul]
    have h2 : N (a * h * a⁻¹) = M a * N h * M a⁻¹ := by
      simp only [N, h1, conjTranspose_mul, hstar, inv_inv]
      calc _ = M a * (M h - 1)ᴴ * (M a⁻¹ * M a) * (M h - 1) * M a⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [ha]; simp only [mul_assoc, one_mul]
    rw [h2, Matrix.charpoly_mul_comm, ← mul_assoc, ha, one_mul]
  refine ⟨fun h => RCLike.normSq ((N h).charpoly.coeff (Fintype.card ι - (N h₀).rank)),
    normSq_mem_polyFun (charpoly_coeff_mem_polyFunK hentry _), fun a h => ?_, ⟨h₀, ?_⟩, ?_⟩
  · simp only [hconj]
  · simpa using coeff_charpoly_ne_zero (hN h₀)
  · intro h hh k
    have h1 := le_of_coeff_charpoly_ne_zero (hN h) (by simpa using hh)
    have h2 := hmin k
    have h3 := hle h
    have h4 := hle k
    rw [← hrank, ← hrank]
    omega

end Detect

end GoldmanDenseOrbits.GeneralPosition
