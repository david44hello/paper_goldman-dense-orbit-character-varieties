-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Regular
public import GoldmanDenseOrbits.Proofs.UnitaryBasis

/-!
# The order of an element modulo an isolated set of powers

Let `A` be a unitary matrix and `k ≥ 1`, and suppose that the identity is not a limit of powers `A ^ l`
with `l` not divisible by `k`. Then `exp (2πi / k)` is a product of eigenvalues of `A` and their inverses.
The proof approximates the function that is `1` at the powers `A ^ l` with `k ∣ l` and `0` at the others
by a polynomial, and compares averages over `l`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.Necessity

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- The sequences `j ↦ ∑ c_i μ_i ^ j` with `μ_i` in the field `F` and of norm one. -/
def expAlg (F : Subfield ℂ) : Subalgebra ℂ (ℕ → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ μ ∈ F, ‖μ‖ = 1 ∧ f = fun j => μ ^ j}

theorem mem_span_of_mem_expAlg {F : Subfield ℂ} {f : ℕ → ℂ} (hf : f ∈ expAlg F) :
    f ∈ Submodule.span ℂ {f : ℕ → ℂ | ∃ μ ∈ F, ‖μ‖ = 1 ∧ f = fun j => μ ^ j} := by
  let S : Submonoid (ℕ → ℂ) :=
    { carrier := {f | ∃ μ ∈ F, ‖μ‖ = 1 ∧ f = fun j => μ ^ j}
      one_mem' := ⟨1, F.one_mem, by simp, by ext; simp⟩
      mul_mem' := by
        rintro _ _ ⟨μ, h1, h2, rfl⟩ ⟨ν, h3, h4, rfl⟩
        exact ⟨μ * ν, F.mul_mem h1 h3, by simp [h2, h4], by ext; simp [mul_pow]⟩ }
  have h1 : f ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (ℕ → ℂ))) := hf
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at h1
  exact h1

/-- The averages against `ζ` vanish when `ζ` is not in the field. -/
theorem cesaro_zero {F : Subfield ℂ} {f : ℕ → ℂ} (hf : f ∈ expAlg F) {ζ : ℂ} (hζ : ζ ∉ F) (h1 : ‖ζ‖ = 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ζ⁻¹ ^ j * f j) atTop (𝓝 0) := by
  have hs := mem_span_of_mem_expAlg hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem f h =>
    obtain ⟨μ, hμ, hμ1, rfl⟩ := h
    have hζ0 : ζ ≠ 0 := by rintro rfl; simp at h1
    have hq : ζ⁻¹ * μ ≠ 1 := fun h => hζ (by
      have : μ = ζ := by rw [← mul_one ζ, ← h, mul_inv_cancel_left₀ hζ0]
      exact this ▸ hμ)
    have hq1 : ‖ζ⁻¹ * μ‖ = 1 := by simp [h1, hμ1]
    simp_rw [← mul_pow, geom_sum_eq hq]
    refine squeeze_zero_norm (a := fun N : ℕ => (N : ℝ)⁻¹ * (2 / ‖ζ⁻¹ * μ - 1‖)) (fun N => ?_) ?_
    · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_div]
      gcongr
      calc _ ≤ ‖(ζ⁻¹ * μ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hq1]; norm_num
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (2 / ‖ζ⁻¹ * μ - 1‖)
  | zero => simp
  | add f f' _ _ h h' =>
    have h2 := h.add h'
    simpa [mul_add, Finset.sum_add_distrib] using h2
  | smul r f _ h =>
    have h2 := h.const_mul r
    simp only [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The powers of a diagonalized unitary matrix. -/
theorem pow_apply {A U : Mat n} {d : Fin n → ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hd : star U * A * U = Matrix.diagonal d) (j : ℕ) (a b : Fin n) :
    (A ^ j) a b = ∑ i, (U a i * star (U b i)) * d i ^ j := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hA : A = U * Matrix.diagonal d * star U := by
    rw [← hd]
    calc A = (U * star U) * A * (U * star U) := by rw [h2]; simp
      _ = _ := by simp only [mul_assoc]
  have hj : A ^ j = U * Matrix.diagonal (d ^ j) * star U := by
    induction j with
    | zero => simp [h2]
    | succ j ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [hA]
      calc _ = U * Matrix.diagonal (d ^ j) * (star U * U) * Matrix.diagonal d * star U := by
            simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one, mul_assoc U, Matrix.diagonal_mul_diagonal, pow_succ]; rfl
  rw [hj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Pi.pow_apply]
  ring

theorem norm_eigenvalue {A U : Mat n} {d : Fin n → ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ) (hd : star U * A * U = Matrix.diagonal d) (i : Fin n) :
    ‖d i‖ = 1 := by
  have h1 : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [← hd]
    have h2 : star U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hU)
    exact mul_mem (mul_mem h2 hA) hU
  have h2 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp h1) i) i
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h2
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply] at h2
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
  have h3 : ‖d i‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3

/-- Polynomials in the entries of the powers of `A` are combinations of the sequences `μ ^ j`. -/
theorem polyFun_pow_mem {F : Subfield ℂ} {A U : Mat n} {d : Fin n → ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hd : star U * A * U = Matrix.diagonal d) (hF : ∀ i, d i ∈ F) {p : Mat n → ℝ} (hp : p ∈ polyFun (Mat n)) :
    (fun j : ℕ => ((p (A ^ j) : ℝ) : ℂ)) ∈ expAlg F := by
  have hgen : ∀ μ ∈ F, ‖μ‖ = 1 → (fun j : ℕ => μ ^ j) ∈ expAlg F := fun μ h1 h2 =>
    Algebra.subset_adjoin ⟨μ, h1, h2, rfl⟩
  have hnorm := norm_eigenvalue hU hA hd
  have hent : ∀ a b, (fun j : ℕ => (A ^ j) a b) ∈ expAlg F := by
    intro a b
    have h1 : (fun j : ℕ => (A ^ j) a b) = ∑ i, (U a i * star (U b i)) • fun j : ℕ => d i ^ j := by
      ext j; simp [pow_apply hU hd j a b, Finset.sum_apply]
    rw [h1]
    exact sum_mem fun i _ => Subalgebra.smul_mem _ (hgen _ (hF i) (hnorm i)) _
  have hent' : ∀ a b, (fun j : ℕ => star ((A ^ j) a b)) ∈ expAlg F := by
    intro a b
    have h1 : (fun j : ℕ => star ((A ^ j) a b)) =
        ∑ i, star (U a i * star (U b i)) • fun j : ℕ => (d i)⁻¹ ^ j := by
      ext j
      rw [pow_apply hU hd j a b, star_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', star_pow, Pi.smul_apply, smul_eq_mul]
      congr 2
      rw [RCLike.star_def, Complex.inv_eq_conj (hnorm i)]
    rw [h1]
    exact sum_mem fun i _ => Subalgebra.smul_mem _ (hgen _ (F.inv_mem (hF i)) (by simp [hnorm i])) _
  have hcoord : ∀ i, (fun j : ℕ => ((matCoord i (A ^ j) : ℝ) : ℂ)) ∈ expAlg F := by
    rintro ⟨a, b, _ | _⟩
    · have h1 : (fun j : ℕ => ((matCoord (a, b, false) (A ^ j) : ℝ) : ℂ)) =
          (1 / 2 : ℂ) • ((fun j : ℕ => (A ^ j) a b) + fun j : ℕ => star ((A ^ j) a b)) := by
        ext j
        change (((A ^ j) a b).re : ℂ) = (1 / 2 : ℂ) * ((A ^ j) a b + star ((A ^ j) a b))
        rw [RCLike.star_def, Complex.re_eq_add_conj]; ring
      rw [h1]
      exact Subalgebra.smul_mem _ (add_mem (hent a b) (hent' a b)) _
    · have h1 : (fun j : ℕ => ((matCoord (a, b, true) (A ^ j) : ℝ) : ℂ)) =
          (1 / (2 * Complex.I) : ℂ) • ((fun j : ℕ => (A ^ j) a b) - fun j : ℕ => star ((A ^ j) a b)) := by
        ext j
        change (((A ^ j) a b).im : ℂ) = (1 / (2 * Complex.I) : ℂ) * ((A ^ j) a b - star ((A ^ j) a b))
        rw [RCLike.star_def, Complex.im_eq_sub_conj]; ring
      rw [h1]
      exact Subalgebra.smul_mem _ (sub_mem (hent a b) (hent' a b)) _
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ℓ, rfl⟩ := hx
    have h1 : (fun j : ℕ => ((ℓ (A ^ j) : ℝ) : ℂ)) =
        ∑ i, ((ℓ (matVec i) : ℝ) : ℂ) • fun j : ℕ => ((matCoord i (A ^ j) : ℝ) : ℂ) := by
      ext j
      conv_lhs => rw [mat_expand (A ^ j)]
      simp [Finset.sum_apply, mul_comm]
    rw [h1]
    exact sum_mem fun i _ => Subalgebra.smul_mem _ (hcoord i) _
  | algebraMap r => exact Subalgebra.algebraMap_mem _ (r : ℂ)
  | add x y _ _ hx hy =>
    have h1 : (fun j : ℕ => (((x + y) (A ^ j) : ℝ) : ℂ)) =
        (fun j : ℕ => ((x (A ^ j) : ℝ) : ℂ)) + fun j : ℕ => ((y (A ^ j) : ℝ) : ℂ) := by ext j; simp
    rw [h1]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have h1 : (fun j : ℕ => (((x * y) (A ^ j) : ℝ) : ℂ)) =
        (fun j : ℕ => ((x (A ^ j) : ℝ) : ℂ)) * fun j : ℕ => ((y (A ^ j) : ℝ) : ℂ) := by ext j; simp
    rw [h1]; exact mul_mem hx hy

/-- Counting the multiples of `k` with the weights `ζ⁻¹ ^ j`, where `ζ ^ k = 1`. -/
theorem sum_weights {k : ℕ} (hk : 0 < k) {ζ : ℂ} (hζ : ζ ^ k = 1) (N : ℕ) :
    ∑ j ∈ Finset.range (k * N), ζ⁻¹ ^ j * (if k ∣ j then 1 else 0) = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_eq_single_of_mem 0 (by simp [hk])]
    · simp [pow_mul, hζ]
    · intro j hj hj0
      have h1 : ¬ k ∣ k * N + j := fun h =>
        hj0 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right (dvd_mul_right k N)).mp h) (Finset.mem_range.mp hj))
      simp [h1]

/-- If the identity is not a limit of powers `A ^ l` with `k ∤ l`, then the root of unity `exp (2πi / k)`
lies in every field that contains the eigenvalues of `A`. -/
theorem rootOfUnity_mem [CompactSpace G] {A : G} {k : ℕ} (hk : 0 < k)
    (h : (1 : G) ∉ closure {z : G | ∃ l : ℤ, ¬ (k : ℤ) ∣ l ∧ z = A ^ l}) {U : Mat n} {d : Fin n → ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (hd : star U * toMat A * U = Matrix.diagonal d)
    {F : Subfield ℂ} (hF : ∀ i, d i ∈ F) : Complex.exp (2 * Real.pi * Complex.I / k) ∈ F := by
  by_contra hζ
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k) with hζdef
  have hprim : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  have hζ1 : ‖ζ‖ = 1 := hprim.norm'_eq_one hk.ne'
  let C₀ : Set G := closure {z : G | ∃ l : ℤ, ¬ (k : ℤ) ∣ l ∧ z = A ^ l}
  let C₁ : Set G := closure {z : G | ∃ l : ℤ, (k : ℤ) ∣ l ∧ z = A ^ l}
  have hdis : ∀ z ∈ C₀, z ∉ C₁ := by
    intro z hz hz'
    refine h ?_
    have h1 := map_mem_closure₂ (f := fun a b : G => a * b⁻¹) (by fun_prop) hz hz'
      (u := {z : G | ∃ l : ℤ, ¬ (k : ℤ) ∣ l ∧ z = A ^ l}) (by
        rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
        exact ⟨l - m, fun h => hl (by simpa using dvd_add h hm), by rw [zpow_sub]⟩)
    simpa using h1
  have hc₀ : CompactSpace C₀ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hc₁ : CompactSpace C₁ := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hv : ∀ C : Set G, (fun z : C => toMat (z : G)) ∈ vf (contAlg C) (Mat n) := fun C =>
    vf_subst (fun z : C => (z : G)) (fun _ hc => Continuous.comp hc continuous_subtype_val) vf_toMat
  obtain ⟨p, hp, h0, h1⟩ := exists_poly_near (hv C₀) (hv C₁)
    (fun z z' h => hdis z z.2 (by rw [toMat_injective h]; exact z'.2))
    (show (0 : ℝ) < 1 / (2 * k) by positivity)
  have hpow : ∀ j : ℕ, toMat (A ^ j) = toMat A ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, toMat_mul, ih]
  have hclose : ∀ j : ℕ, |p (toMat A ^ j) - if k ∣ j then 1 else 0| ≤ 1 / (2 * k) := by
    intro j
    split_ifs with hj
    · have h2 := h1 ⟨A ^ j, subset_closure ⟨j, Int.natCast_dvd_natCast.mpr hj, by simp⟩⟩
      rw [hpow] at h2; exact h2.le
    · have h2 := h0 ⟨A ^ j, subset_closure ⟨j, fun h => hj (Int.natCast_dvd_natCast.mp h), by simp⟩⟩
      rw [hpow] at h2; simpa using h2.le
  have hmem := polyFun_pow_mem (F := F) hU (A : Matrix.unitaryGroup (Fin n) ℂ).2 hd hF hp
  have hlim := (cesaro_zero hmem hζ hζ1).comp (tendsto_id.const_mul_atTop' hk)
  have hbound : ∀ N : ℕ, 0 < N → 1 / (2 * k : ℝ) ≤ ‖((k * N : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ Finset.range (k * N), ζ⁻¹ ^ j * ((p (toMat A ^ j) : ℝ) : ℂ)‖ := by
    intro N hN
    set S := ∑ j ∈ Finset.range (k * N), ζ⁻¹ ^ j * ((p (toMat A ^ j) : ℝ) : ℂ)
    have h2 : ‖S - N‖ ≤ (k * N : ℕ) * (1 / (2 * k)) := by
      rw [← sum_weights hk hprim.pow_eq_one N, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ j ∈ Finset.range (k * N), ‖ζ⁻¹ ^ j * ((p (toMat A ^ j) : ℝ) : ℂ) -
          ζ⁻¹ ^ j * (if k ∣ j then 1 else 0)‖ ≤ 1 / (2 * k) := by
        intro j _
        rw [← mul_sub, norm_mul, norm_pow, norm_inv, hζ1, inv_one, one_pow, one_mul]
        have h4 : ((p (toMat A ^ j) : ℝ) : ℂ) - (if k ∣ j then 1 else 0) =
            ((p (toMat A ^ j) - if k ∣ j then 1 else 0 : ℝ) : ℂ) := by split_ifs <;> simp
        rw [h4, Complex.norm_real, Real.norm_eq_abs]
        exact hclose j
      refine (Finset.sum_le_sum h3).trans ?_
      simp
    have hkN : (0 : ℝ) < (k * N : ℕ) := by exact_mod_cast Nat.mul_pos hk hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h5 : (N : ℝ) - ‖S - N‖ ≤ ‖S‖ := by
      have h6 := norm_sub_norm_le (N : ℂ) (N - S)
      rw [sub_sub_cancel, Complex.norm_natCast, norm_sub_rev] at h6
      exact h6
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, le_div_iff₀ hkN]
    push_cast at h2 ⊢
    have h7 : (k : ℝ) * N * (1 / (2 * k)) = N / 2 := by field_simp
    rw [h7] at h2
    rw [mul_comm, h7]
    linarith
  have hfin := (tendsto_norm_zero.comp hlim).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * k) by positivity))
  obtain ⟨N, hN, hN0⟩ := (hfin.and (eventually_gt_atTop 0)).exists
  exact absurd hN (not_lt.mpr (hbound N hN0))

end GoldmanDenseOrbits.Necessity
