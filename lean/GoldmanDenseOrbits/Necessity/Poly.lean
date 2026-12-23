-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Polynomial functions, vector-valued functions with coefficients in an algebra, and averages

* `polyFun E`: the polynomial functions on a real vector space `E`.
* `vf 𝒜 F`: the functions with values in `F` whose coefficients lie in an algebra `𝒜` of real functions.
* `exists_poly_near`: a polynomial is close to `0` on one compact set and close to `1` on another.
* `exists_mean`: the invariant mean of a compact group.
* `exists_avg`: the average of a polynomial over a compact family of linear maps is a polynomial.
-/

@[expose] public noncomputable section

open scoped Topology
open MeasureTheory Set

namespace GoldmanDenseOrbits.Necessity

/-! ### Functions with coefficients in an algebra -/

section VF

variable {X : Type*} (𝒜 : Subalgebra ℝ (X → ℝ))
variable {F F' F'' : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F']
  [AddCommGroup F''] [Module ℝ F'']

/-- The functions `∑ c_i v_i` with coefficients `c_i` in the algebra `𝒜` and vectors `v_i`. -/
def vf (F : Type*) [AddCommGroup F] [Module ℝ F] : Submodule ℝ (X → F) :=
  Submodule.span ℝ {f | ∃ c ∈ 𝒜, ∃ v : F, f = fun x => c x • v}

variable {𝒜}

theorem vf_smul_const {c : X → ℝ} (hc : c ∈ 𝒜) (v : F) : (fun x => c x • v) ∈ vf 𝒜 F :=
  Submodule.subset_span ⟨c, hc, v, rfl⟩

theorem vf_const (v : F) : (fun _ : X => v) ∈ vf 𝒜 F := by
  simpa using vf_smul_const (𝒜 := 𝒜) (one_mem 𝒜) v

theorem vf_add {f f' : X → F} (hf : f ∈ vf 𝒜 F) (hf' : f' ∈ vf 𝒜 F) : (fun x => f x + f' x) ∈ vf 𝒜 F :=
  add_mem hf hf'

theorem vf_sub {f f' : X → F} (hf : f ∈ vf 𝒜 F) (hf' : f' ∈ vf 𝒜 F) : (fun x => f x - f' x) ∈ vf 𝒜 F :=
  sub_mem hf hf'

theorem vf_neg {f : X → F} (hf : f ∈ vf 𝒜 F) : (fun x => - f x) ∈ vf 𝒜 F := neg_mem hf

theorem vf_sum {ι : Type*} (s : Finset ι) {f : ι → X → F} (hf : ∀ i ∈ s, f i ∈ vf 𝒜 F) :
    (fun x => ∑ i ∈ s, f i x) ∈ vf 𝒜 F := by
  have h : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
  rw [h]; exact sum_mem hf

theorem vf_comp (L : F →ₗ[ℝ] F') {f : X → F} (hf : f ∈ vf 𝒜 F) : (fun x => L (f x)) ∈ vf 𝒜 F' := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, hc, v, rfl⟩ := h
    simpa using vf_smul_const hc (L v)
  | zero => simpa using vf_const (𝒜 := 𝒜) (0 : F')
  | add f f' _ _ h h' => simpa using vf_add h h'
  | smul r f _ h => simpa [Pi.smul_def] using Submodule.smul_mem _ r h

theorem vf_smul {c : X → ℝ} (hc : c ∈ 𝒜) {f : X → F} (hf : f ∈ vf 𝒜 F) : (fun x => c x • f x) ∈ vf 𝒜 F := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, hd, v, rfl⟩ := h
    simpa [smul_smul] using vf_smul_const (mul_mem hc hd) v
  | zero => simpa using vf_const (𝒜 := 𝒜) (0 : F)
  | add f f' _ _ h h' => simpa using vf_add h h'
  | smul r f _ h =>
    have h1 : (fun x => c x • (r • f) x) = r • fun x => c x • f x := by
      ext x; simp only [Pi.smul_apply]; rw [smul_comm]
    rw [h1]; exact Submodule.smul_mem _ r h

theorem vf_bilin (B : F →ₗ[ℝ] F' →ₗ[ℝ] F'') {f : X → F} {f' : X → F'} (hf : f ∈ vf 𝒜 F)
    (hf' : f' ∈ vf 𝒜 F') : (fun x => B (f x) (f' x)) ∈ vf 𝒜 F'' := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d, hd, v, rfl⟩ := h
    simpa using vf_smul hd (vf_comp (B v) hf')
  | zero => simpa using vf_const (𝒜 := 𝒜) (0 : F'')
  | add f f' _ _ h h' => simpa using vf_add h h'
  | smul r f _ h => simpa [Pi.smul_def] using Submodule.smul_mem _ r h

theorem vf_real {f : X → ℝ} : f ∈ vf 𝒜 ℝ ↔ f ∈ 𝒜 := by
  constructor
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨c, hc, v, rfl⟩ := h
      have h1 : (fun x => c x • v) = v • c := by ext x; simp [mul_comm]
      rw [h1]; exact 𝒜.smul_mem hc v
    | zero => exact zero_mem _
    | add f f' _ _ h h' => exact add_mem h h'
    | smul r f _ h => exact 𝒜.smul_mem h r
  · intro hf
    simpa using vf_smul_const hf (1 : ℝ)

theorem vf_dual {f : X → F} (hf : f ∈ vf 𝒜 F) (ℓ : Module.Dual ℝ F) : (fun x => ℓ (f x)) ∈ 𝒜 :=
  vf_real.mp (vf_comp ℓ hf)

theorem vf_of_dual [FiniteDimensional ℝ F] {f : X → F}
    (h : ∀ ℓ : Module.Dual ℝ F, (fun x => ℓ (f x)) ∈ 𝒜) : f ∈ vf 𝒜 F := by
  let b := Module.finBasis ℝ F
  have h1 : f = fun x => ∑ i, b.coord i (f x) • b i := by ext x; simp [b.sum_repr]
  rw [h1]
  exact vf_sum _ fun i _ => vf_smul_const (h (b.coord i)) (b i)

theorem vf_pi {ι : Type*} [Finite ι] {f : X → ι → F} (h : ∀ i, (fun x => f x i) ∈ vf 𝒜 F) :
    f ∈ vf 𝒜 (ι → F) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : f = fun x => ∑ i, LinearMap.single ℝ (fun _ => F) i (f x i) := by
    ext x j; simp [Finset.sum_apply, Pi.single_apply]
  rw [h1]
  exact vf_sum _ fun i _ => vf_comp _ (h i)

theorem vf_mul {R : Type*} [Ring R] [Algebra ℝ R] {f f' : X → R} (hf : f ∈ vf 𝒜 R) (hf' : f' ∈ vf 𝒜 R) :
    (fun x => f x * f' x) ∈ vf 𝒜 R := vf_bilin (LinearMap.mul ℝ R) hf hf'

theorem vf_pow {R : Type*} [Ring R] [Algebra ℝ R] {f : X → R} (hf : f ∈ vf 𝒜 R) (k : ℕ) :
    (fun x => f x ^ k) ∈ vf 𝒜 R := by
  induction k with
  | zero => simpa using vf_const (𝒜 := 𝒜) (1 : R)
  | succ k ih => simpa [pow_succ] using vf_mul ih hf

/-- Substitution. -/
theorem vf_subst {Y : Type*} {ℬ : Subalgebra ℝ (Y → ℝ)} (u : Y → X) (hu : ∀ c ∈ 𝒜, (fun y => c (u y)) ∈ ℬ)
    {f : X → F} (hf : f ∈ vf 𝒜 F) : (fun y => f (u y)) ∈ vf ℬ F := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, hc, v, rfl⟩ := h
    exact vf_smul_const (hu c hc) v
  | zero => simpa using vf_const (𝒜 := ℬ) (0 : F)
  | add f f' _ _ h h' => simpa using vf_add h h'
  | smul r f _ h => simpa [Pi.smul_def] using Submodule.smul_mem _ r h

/-- A finite expression. -/
theorem vf_exists_sum {f : X → F} (hf : f ∈ vf 𝒜 F) :
    ∃ (m : ℕ) (c : Fin m → X → ℝ) (v : Fin m → F), (∀ i, c i ∈ 𝒜) ∧ ∀ x, f x = ∑ i, c i x • v i := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨c, hc, v, rfl⟩ := h
    exact ⟨1, fun _ => c, fun _ => v, fun _ => hc, fun x => by simp⟩
  | zero => exact ⟨0, fun _ => 0, fun _ => 0, fun i => i.elim0, fun x => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨m, c, v, hc, h1⟩ := h
    obtain ⟨m', c', v', hc', h1'⟩ := h'
    refine ⟨m + m', Fin.append c c', Fin.append v v', fun i => ?_, fun x => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact hc i
      · rw [Fin.append_right]; exact hc' i
    · simp [Fin.sum_univ_add, h1, h1']
  | smul r f _ h =>
    obtain ⟨m, c, v, hc, h1⟩ := h
    exact ⟨m, fun i => r • c i, v, fun i => 𝒜.smul_mem (hc i) r, fun x => by
      simp [h1, Finset.smul_sum, mul_smul]⟩

/-- The determinant of a matrix with coefficients in the algebra. -/
theorem det_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (h : ∀ i j, (fun x => M x i j) ∈ 𝒜) : (fun x => (M x).det) ∈ 𝒜 := by
  have h1 : (fun x => (M x).det) =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i, fun x => M x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def]
  rw [h1]
  exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => h _ _) _

end VF

/-! ### Continuous functions as an algebra -/

section ContAlg

/-- The algebra of continuous real functions. -/
def contAlg (K : Type*) [TopologicalSpace K] : Subalgebra ℝ (K → ℝ) where
  carrier := {f | Continuous f}
  mul_mem' h h' := Continuous.mul h h'
  one_mem' := continuous_const
  add_mem' h h' := Continuous.add h h'
  zero_mem' := continuous_const
  algebraMap_mem' _ := continuous_const

theorem mem_contAlg {K : Type*} [TopologicalSpace K] {f : K → ℝ} : f ∈ contAlg K ↔ Continuous f := Iff.rfl

end ContAlg

/-! ### Polynomial functions -/

section Poly

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The polynomial functions on a real vector space. -/
def polyFun (E : Type*) [AddCommGroup E] [Module ℝ E] : Subalgebra ℝ (E → ℝ) :=
  Algebra.adjoin ℝ (range fun (ℓ : Module.Dual ℝ E) (y : E) => ℓ y)

theorem polyFun_dual (ℓ : Module.Dual ℝ E) : (fun y => ℓ y) ∈ polyFun E :=
  Algebra.subset_adjoin ⟨ℓ, rfl⟩

/-- Functions with coefficients in an algebra can be substituted in a polynomial. -/
theorem polyFun_subst {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {f : X → E} (hf : f ∈ vf 𝒜 E)
    {p : E → ℝ} (hp : p ∈ polyFun E) : (fun x => p (f x)) ∈ 𝒜 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨ℓ, rfl⟩ := hx; exact vf_dual hf ℓ
  | algebraMap r => exact 𝒜.algebraMap_mem r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem vf_id [FiniteDimensional ℝ E] : (fun y : E => y) ∈ vf (polyFun E) E :=
  vf_of_dual fun ℓ => polyFun_dual ℓ

/-- Two disjoint compact families of vectors are separated by a polynomial, up to any `ε`. -/
theorem exists_poly_near [FiniteDimensional ℝ E] {K₀ K₁ : Type*} [TopologicalSpace K₀] [CompactSpace K₀]
    [TopologicalSpace K₁] [CompactSpace K₁] {e₀ : K₀ → E} {e₁ : K₁ → E}
    (h₀ : e₀ ∈ vf (contAlg K₀) E) (h₁ : e₁ ∈ vf (contAlg K₁) E) (hd : ∀ k k', e₀ k ≠ e₁ k')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ polyFun E, (∀ k, |p (e₀ k)| < ε) ∧ ∀ k, |p (e₁ k) - 1| < ε := by
  classical
  let b := Module.finBasis ℝ E
  let c : E → Fin (Module.finrank ℝ E) → ℝ := fun y => b.equivFun y
  have hc₀ : Continuous fun k => c (e₀ k) := continuous_pi fun i => vf_dual h₀ (b.coord i)
  have hc₁ : Continuous fun k => c (e₁ k) := continuous_pi fun i => vf_dual h₁ (b.coord i)
  let C₀ : Set (Fin (Module.finrank ℝ E) → ℝ) := range fun k => c (e₀ k)
  let C₁ : Set (Fin (Module.finrank ℝ E) → ℝ) := range fun k => c (e₁ k)
  have hC₀ : IsCompact C₀ := isCompact_range hc₀
  have hC₁ : IsCompact C₁ := isCompact_range hc₁
  have hdis : ∀ y ∈ C₀, y ∉ C₁ := by
    rintro _ ⟨k, rfl⟩ ⟨k', h⟩
    exact hd k k' (b.equivFun.injective h.symm)
  let X := ↥(C₀ ∪ C₁)
  have : CompactSpace X := isCompact_iff_compactSpace.mp (hC₀.union hC₁)
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {f | ∃ p ∈ polyFun E, ∀ x : X, f x = p (b.equivFun.symm x.1)}
      mul_mem' := by
        rintro f f' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
        exact ⟨p * p', mul_mem hp hp', fun x => by simp [h, h']⟩
      add_mem' := by
        rintro f f' ⟨p, hp, h⟩ ⟨p', hp', h'⟩
        exact ⟨p + p', add_mem hp hp', fun x => by simp [h, h']⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℝ _ r, Subalgebra.algebraMap_mem _ r, fun x => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := by
      by_contra h
      push Not at h
      exact hxy (Subtype.ext (funext h))
    refine ⟨_, ⟨⟨fun z : X => z.1 i, (continuous_apply i).comp continuous_subtype_val⟩, ?_, rfl⟩, hi⟩
    refine ⟨_, polyFun_dual (b.coord i), fun z => ?_⟩
    have h1 := congrFun (b.equivFun.apply_symm_apply z.1) i
    exact h1.symm
  let S : Set X := {x | x.1 ∈ C₁}
  have hS : IsClopen S := by
    refine ⟨hC₁.isClosed.preimage continuous_subtype_val, ?_⟩
    have h1 : S = (Subtype.val ⁻¹' C₀)ᶜ := by
      ext x
      simp only [S, mem_ofPred_eq, mem_compl_iff, mem_preimage]
      exact ⟨fun h h' => hdis _ h' h, fun h => x.2.resolve_left h⟩
    rw [h1, isOpen_compl_iff]
    exact hC₀.isClosed.preimage continuous_subtype_val
  obtain ⟨⟨f, p, hp, hfp⟩, hf⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (S.indicator fun _ => (1 : ℝ)) (continuous_const.indicator (by simp [hS.frontier_eq])) ε hε
  refine ⟨p, hp, fun k => ?_, fun k => ?_⟩
  · have h1 := hf ⟨c (e₀ k), Or.inl ⟨k, rfl⟩⟩
    have h2 : (⟨c (e₀ k), Or.inl ⟨k, rfl⟩⟩ : X) ∉ S := hdis _ ⟨k, rfl⟩
    simp only [Set.indicator_of_notMem h2, sub_zero, Real.norm_eq_abs] at h1
    rw [hfp] at h1
    simpa [c] using h1
  · have h1 := hf ⟨c (e₁ k), Or.inr ⟨k, rfl⟩⟩
    have h2 : (⟨c (e₁ k), Or.inr ⟨k, rfl⟩⟩ : X) ∈ S := ⟨k, rfl⟩
    simp only [Set.indicator_of_mem h2, Real.norm_eq_abs] at h1
    rw [hfp] at h1
    simpa [c] using h1

/-- The invariant mean on a compact group. -/
theorem exists_mean (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] :
    ∃ I : C(K, ℝ) →ₗ[ℝ] ℝ, I 1 = 1 ∧ (∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ I f) ∧
      (∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → (∃ x, f x ≠ 0) → 0 < I f) ∧
      ∀ (k : K) (f f' : C(K, ℝ)), (∀ x, f' x = f (k * x)) → I f' = I f := by
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hint : ∀ f : C(K, ℝ), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨⟨⟨fun f => ∫ x, f x ∂μ, fun f f' => integral_add (hint f) (hint f')⟩,
    fun r f => integral_const_mul r f⟩, ?_, fun f hf => integral_nonneg hf, fun f hf hx => ?_, ?_⟩
  · change ∫ x, (1 : ℝ) ∂μ = 1
    simp
  · obtain ⟨x, hx⟩ := hx
    exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hf hx
  · intro k f f' h
    change ∫ x, f' x ∂μ = ∫ x, f x ∂μ
    simp_rw [h]
    exact integral_mul_left_eq_self (fun x => f x) k

/-- The average of a polynomial over a compact family of linear maps is a polynomial. -/
theorem exists_avg {K : Type*} [TopologicalSpace K] (I : C(K, ℝ) →ₗ[ℝ] ℝ)
    {L : K → Module.End ℝ E} (hL : L ∈ vf (contAlg K) (Module.End ℝ E)) {p : E → ℝ} (hp : p ∈ polyFun E) :
    ∃ q ∈ polyFun E, ∀ y, ∃ f : C(K, ℝ), (∀ k, f k = p (L k y)) ∧ q y = I f := by
  have key : ∃ (ι : Type) (_ : Fintype ι) (a : ι → C(K, ℝ)) (c : ι → E → ℝ), (∀ i, c i ∈ polyFun E) ∧
      ∀ k y, p (L k y) = ∑ i, a i k * c i y := by
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ℓ, rfl⟩ := hx
      obtain ⟨m, c, v, hc, h⟩ := vf_exists_sum hL
      refine ⟨Fin m, inferInstance, fun i => ⟨c i, hc i⟩, fun i y => ℓ (v i y),
        fun i => polyFun_dual (ℓ ∘ₗ v i), fun k y => ?_⟩
      simp only [h, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
      rfl
    | algebraMap r =>
      exact ⟨Unit, inferInstance, fun _ => 1, fun _ => algebraMap ℝ _ r,
        fun _ => Subalgebra.algebraMap_mem _ r, fun k y => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨ι, _, a, c, hc, h⟩ := hx
      obtain ⟨ι', _, a', c', hc', h'⟩ := hy
      refine ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim c c', ?_, fun k y => ?_⟩
      · rintro (i | i)
        · exact hc i
        · exact hc' i
      · simp [h, h']
    | mul x y _ _ hx hy =>
      obtain ⟨ι, _, a, c, hc, h⟩ := hx
      obtain ⟨ι', _, a', c', hc', h'⟩ := hy
      refine ⟨ι × ι', inferInstance, fun i => a i.1 * a' i.2, fun i => c i.1 * c' i.2,
        fun i => mul_mem (hc _) (hc' _), fun k y => ?_⟩
      simp only [Pi.mul_apply, h, h', Finset.sum_mul_sum, Fintype.sum_prod_type, ContinuousMap.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  obtain ⟨ι, _, a, c, hc, h⟩ := key
  refine ⟨∑ i, I (a i) • c i, sum_mem fun i _ => Subalgebra.smul_mem _ (hc i) _, fun y => ?_⟩
  refine ⟨∑ i, c i y • a i, fun k => ?_, ?_⟩
  · simp [h, mul_comm]
  · simp [Finset.sum_apply, mul_comm]

end Poly

/-! ### Linear independence and ranks -/

section Rank

variable {X : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)}

/-- Linear independence at one point persists where a function of the algebra does not vanish. -/
theorem exists_indep {T : Type*} {N : ℕ} (m : Fin N → X → T → ℝ) (hm : ∀ j t, (fun x => m j x t) ∈ 𝒜)
    {x₀ : X} (h : LinearIndependent ℝ fun j => m j x₀) :
    ∃ f ∈ 𝒜, f x₀ ≠ 0 ∧ ∀ x, f x ≠ 0 → LinearIndependent ℝ fun j => m j x := by
  let a : T → Fin N → ℝ := fun t j => m j x₀ t
  have hspan : Submodule.span ℝ (range a) = ⊤ := by
    by_contra hne
    obtain ⟨c, hc, hc'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    refine hc ?_
    have h1 : ∑ j, c (Pi.single j 1) • m j x₀ = 0 := by
      ext t
      have h2 : c (a t) = 0 := hc' (Submodule.subset_span ⟨t, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ c (a t)] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, smul_eq_mul, mul_comm]
      congr 2
      ext i
      simp [Pi.single_apply, eq_comm]
    have h2 := Fintype.linearIndependent_iff.mp h _ h1
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    simpa using h2 j
  obtain ⟨v, hv, -, hv'⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range a)
  have hN : Module.finrank ℝ (Submodule.span ℝ (range a)) = N := by rw [hspan]; simp
  choose t ht using hv
  let e : Fin N ≃ Fin (Module.finrank ℝ (Submodule.span ℝ (range a))) := finCongr hN.symm
  refine ⟨fun x => (Matrix.of fun i j => m j x (t (e i))).det, det_mem fun i j => hm _ _, ?_, ?_⟩
  · have h1 : LinearIndependent ℝ (Matrix.of fun i j => m j x₀ (t (e i))).row := by
      have h2 := hv'.comp e e.injective
      convert h2 using 1
      ext i j
      exact congrFun (ht (e i)) j
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp h1)).ne_zero
  · intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : (Matrix.of fun i j => m j x (t (e i))).mulVec c = 0 := by
      ext i
      have h2 := congrFun hc (t (e i))
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h2
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hx h1)

/-- The dimension of the kernel does not grow where a function of the algebra does not vanish. -/
theorem exists_finrank_ker_le {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] {A : X → E →ₗ[ℝ] F} (hA : A ∈ vf 𝒜 (E →ₗ[ℝ] F)) (x₀ : X) :
    ∃ f ∈ 𝒜, f x₀ ≠ 0 ∧ ∀ x, f x ≠ 0 →
      Module.finrank ℝ (LinearMap.ker (A x)) ≤ Module.finrank ℝ (LinearMap.ker (A x₀)) := by
  let b := Module.finBasis ℝ (LinearMap.range (A x₀))
  have hb : ∀ j, ∃ e, A x₀ e = b j := fun j => (b j).2
  choose e he using hb
  have h1 : LinearIndependent ℝ fun j => A x₀ (e j) := by
    simp_rw [he]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have h2 : LinearIndependent ℝ fun j => (fun ℓ : Module.Dual ℝ F => ℓ (A x₀ (e j))) := by
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc
    refine h1 c ((Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun ℓ => ?_)
    simpa [Finset.sum_apply] using congrFun hc ℓ
  obtain ⟨f, hf, h0, h3⟩ := exists_indep (𝒜 := 𝒜)
    (fun j x (ℓ : Module.Dual ℝ F) => ℓ (A x (e j)))
    (fun j ℓ => vf_dual (vf_comp (LinearMap.applyₗ (e j)) hA) ℓ) h2
  refine ⟨f, hf, h0, fun x hx => ?_⟩
  have h4 : LinearIndependent ℝ fun j => A x (e j) := by
    have h5 := h3 x hx
    rw [Fintype.linearIndependent_iff] at h5 ⊢
    intro c hc
    refine h5 c (funext fun ℓ => ?_)
    have h6 := congrArg ℓ hc
    simpa [Finset.sum_apply] using h6
  have h5 : LinearIndependent ℝ fun j => (⟨A x (e j), e j, rfl⟩ : LinearMap.range (A x)) :=
    LinearIndependent.of_comp (Submodule.subtype _) h4
  have h6 := h5.fintype_card_le_finrank
  rw [Fintype.card_fin] at h6
  have h7 := LinearMap.finrank_range_add_finrank_ker (A x)
  have h8 := LinearMap.finrank_range_add_finrank_ker (A x₀)
  omega

end Rank

/-- A polynomial function is a polynomial in the coordinates. -/
theorem exists_mvPolynomial {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (κ : ι → Module.Dual ℝ E) (v : ι → E) (hκ : ∀ y, y = ∑ i, κ i y • v i) {p : E → ℝ}
    (hp : p ∈ polyFun E) : ∃ P : MvPolynomial ι ℝ, ∀ y, MvPolynomial.eval (fun i => κ i y) P = p y := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ℓ, rfl⟩ := hx
    refine ⟨∑ i, MvPolynomial.C (ℓ (v i)) * MvPolynomial.X i, fun y => ?_⟩
    conv_rhs => rw [hκ y]
    simp [mul_comm]
  | algebraMap r => exact ⟨MvPolynomial.C r, fun y => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun y => by simp [hP, hQ]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P * Q, fun y => by simp [hP, hQ]⟩

/-- Substituting functions of an algebra in a polynomial. -/
theorem eval_mem {X ι : Type*} {𝒜 : Subalgebra ℝ (X → ℝ)} {c : X → ι → ℝ}
    (hc : ∀ i, (fun x => c x i) ∈ 𝒜) (P : MvPolynomial ι ℝ) :
    (fun x => MvPolynomial.eval (c x) P) ∈ 𝒜 := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.eval_C]; exact 𝒜.algebraMap_mem r
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hp (hc i)

end GoldmanDenseOrbits.Necessity
