-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Defs
public import GoldmanDenseOrbits.Proofs.Deductions
public import GoldmanDenseOrbits.Proofs.Transfer
public import GoldmanDenseOrbits.Proofs.RankOne
public import GoldmanDenseOrbits.Proofs.RootSquares
public import GoldmanDenseOrbits.Proofs.Arith
public import GoldmanDenseOrbits.Proofs.Sec10Matrices
public import GoldmanDenseOrbits.Proofs.LieSpan
public import GoldmanDenseOrbits.Proofs.Sec10Circle
public import GoldmanDenseOrbits.Proofs.DenseEven
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.RootSystem.Irreducible
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Paper statements for "Goldman's dense orbit problem for compact Lie group character varieties"

One declaration per formalized claim, named by the section of the paper and citing it.

Theorems 1.1 and 1.2 concern the components of the character variety `Hom(π₁(S), G)/G` of a
closed oriented surface `S` of genus at least two with values in a compact connected Lie group
`G`, the action of subgroups of the mapping class group `Mod(S)` through Dehn twists, and the
normalized symplectic volume. Their proofs also use the symplectic and stratification results of
Goldman and Huebschmann, the ergodicity theorem of Pickrell and Xia, and the theory of mapping
class groups. These objects and results are not formalized here, and Theorems 1.1 and 1.2 are not
formalized as stated.

The declarations below are:
* the deduction of Lemma 8.1 (ergodicity of `Λ`) from ergodicity of the full group, generation
  by twists and the twist averages (16), stated for an abstract group action;
* the measure-theoretic deduction of §9.1 that completes the proofs of Theorems 1.1 and 1.2,
  stated for an abstract group action with the paper's inputs (Proposition 9.1, Lemma 8.1,
  the kernels (16), the full support of `μ` from §2.2 and the necessity argument of §7) taken
  as explicit hypotheses;
* the remark of §1 that every finite-index subgroup satisfies (1);
* the root-system step of Lemma 5.1 (the squares of the roots span all symmetric forms);
* the linear-algebra step of §6.2 (rank-one operators along a connected pairing graph generate
  the full endomorphism algebra);
* the arithmetic step of Lemma 7.1 (a uniform exponent for roots of unity of bounded degree);
* the explicit computations of §10 for the genus-two `SU(3)` example, and the density in `SU(3)` of the
  image of the even subgroup of `Δ`.
-/

@[expose] public section

namespace GoldmanDenseOrbits

open MeasureTheory Measure Set Matrix Complex ProbabilityTheory MulAction TopologicalSpace
open scoped ENNReal Topology

/-! ## Lemma 8.1: ergodicity of the subgroup -/

/-- Lemma 8.1 (deduction). Let a group `G` (the mapping class group) act by homeomorphisms on a
metrizable space `X` with an ergodic probability `μ` ([PX, Corollary (0.2)]), let the elements
`t c` (the Dehn twists about nonseparating simple curves) generate `G` ([FM, Theorems 4.11 and
4.14]), and let `Λ` contain the powers `t c ^ m c` (condition (1)). Suppose that from every point
the Cesàro averages of the powers `t c ^ m c` converge weakly to a Markov kernel `K c` (display
(16)), and that for `μ`-almost every point the Cesàro averages of `t c` itself converge to the
same limit (the paper's step "there the kernel agrees with the average for exponent one"). Then
`μ` is ergodic for `Λ`. -/
theorem lem81_deduction {G X C : Type*} [Group G] [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul G X μ]
    (Λ : Subgroup G) (t : C → G) (m : C → ℕ)
    (K : C → Kernel X X) [∀ c, IsMarkovKernel (K c)]
    (hgen : Subgroup.closure (range t) = ⊤) (hmem : ∀ c, t c ^ m c ∈ Λ)
    (hw : ∀ c x, Filter.Tendsto
      (fun n ↦ (empiricalMeasure (t c ^ m c • ·) x n).toProbabilityMeasure)
      Filter.atTop (𝓝 (K c x).toProbabilityMeasure))
    (hu : ∀ c, ∀ᵐ x ∂μ, Filter.Tendsto
      (fun n ↦ (empiricalMeasure (t c • ·) x n).toProbabilityMeasure)
      Filter.atTop (𝓝 (K c x).toProbabilityMeasure)) :
    ErgodicSMul Λ X μ :=
  ergodic_of_common_limits (μ := μ) Λ t m K hgen hmem hw hu

/-! ## §9.1: completion of the proofs of Theorems 1.1 and 1.2 -/

/-- §9.1 with §7 (deduction of Theorem 1.1). For a group `Λ` acting by homeomorphisms on `X`,
an ergodic probability `μ` of full support (Lemma 8.1, §2.2), kernels whose distributions from
`x` live on the orbit closure of `x` (display (16)), a criterion `P` from which some kernel
distribution is not singular to `μ` (Proposition 9.1), and continuous tests `p` for which real
Zariski density of an orbit implies `P` (§7): ordinary density, real Zariski density and `P` are
equivalent for every point. -/
theorem thm11_deduction {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction Λ X] [ContinuousConstSMul Λ X]
    [MeasurableConstSMul Λ X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ] (hfull : μ.support = univ)
    (K : Word → Kernel X X) (hK : ∀ w x, ∀ᵐ y ∂(K w x), y ∈ closure (orbit Λ x))
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x) (x : X) :
    (Dense (orbit Λ x) ↔ RealZariskiDense p (orbit Λ x)) ∧
      (RealZariskiDense p (orbit Λ x) ↔ P x) :=
  thm11_deduction_proved (Λ := Λ) μ hfull K hK P smooth p hp necessity x

/-- §9.1 (deduction of the first sentence of Theorem 1.2). Under the inputs of
`thm11_deduction`, a countable family of kernels preserving every finite `Λ`-invariant measure
(display (16) and its compositions), and a second countable space: `μ` gives full mass to the
points with dense orbit, and it is the only `Λ`-invariant probability doing so. -/
theorem thm12_unique_deduction {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction Λ X]
    [ContinuousConstSMul Λ X] [MeasurableConstSMul Λ X] [Countable Word]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ] (hfull : μ.support = univ)
    (K : Word → Kernel X X)
    (stationary : ∀ ρ : Measure X, IsFiniteMeasure ρ → SMulInvariantMeasure Λ X ρ →
      ∀ w, (K w).Invariant ρ)
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x) :
    (∀ᵐ x ∂μ, Dense (orbit Λ x)) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → SMulInvariantMeasure Λ X ν →
        (∀ᵐ x ∂ν, Dense (orbit Λ x)) → ν = μ :=
  thm12_unique_deduction_proved (Λ := Λ) μ hfull K stationary P smooth p hp necessity

/-- §9.1 (deduction of the second sentence of Theorem 1.2). Under the inputs of
`thm12_unique_deduction`, every ergodic `Λ`-invariant probability `ν ≠ μ` is supported in the
zero set of one test `p i` that does not vanish everywhere. -/
theorem thm12_dichotomy_deduction {Λ X Word Label : Type*} [Group Λ] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MulAction Λ X]
    [ContinuousConstSMul Λ X] [MeasurableConstSMul Λ X] [Countable Word]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Λ X μ]
    (K : Word → Kernel X X)
    (stationary : ∀ ρ : Measure X, IsFiniteMeasure ρ → SMulInvariantMeasure Λ X ρ →
      ∀ w, (K w).Invariant ρ)
    (P : X → Prop) (smooth : ∀ x, P x → ∃ w, ¬ (K w x ⟂ₘ μ))
    (p : Label → X → ℝ) (hp : ∀ i, Continuous (p i))
    (necessity : ∀ x, RealZariskiDense p (orbit Λ x) → P x)
    (ν : Measure X) [IsProbabilityMeasure ν] [ErgodicSMul Λ X ν] (hne : ν ≠ μ) :
    ∃ i, (∀ y ∈ ν.support, p i y = 0) ∧ ∃ z, p i z ≠ 0 :=
  thm12_dichotomy_deduction_proved (Λ := Λ) μ K stationary P smooth p hp necessity ν hne

/-! ## §1: finite-index subgroups -/

/-- §1, after Theorem 1.1: "Any finite-index subgroup satisfies (1)", i.e. it contains a
positive power of every element. -/
theorem sec1_finite_index_pow {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ m : ℕ, 0 < m ∧ g ^ m ∈ H :=
  sec1_finite_index_pow_proof H g

/-! ## Lemma 5.1: squares of roots -/

/-- Lemma 5.1, root-system step: for a finite irreducible reduced crystallographic root system
whose roots span, the squares `α ⊗ α` of the roots span all symmetric bilinear forms on the
coroot side. -/
theorem lem51_root_squares_span {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (hspan : Submodule.span ℝ (range P.root) = ⊤) :
    Submodule.span ℝ (range (rootSq P)) = symmBilinForms ℝ N :=
  lem51_root_squares_span_proved P hspan

/-! ## §6.2: products of rank-one operators -/

/-- §6.2: on a finite-dimensional real space with a nondegenerate alternating form `ω`, if a
spanning set `W` is connected for the relation `ω(a, b) ≠ 0`, the rank-one operators
`v ↦ ω(w, v) w`, `w ∈ W`, generate the full endomorphism algebra. -/
theorem sec62_rankOne_generate {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (halt : ∀ a b, ω a b = -ω b a)
    (hnd : ∀ a, (∀ b, ω a b = 0) → a = 0) (W : Set V) (hspan : Submodule.span ℝ W = ⊤)
    (hconn : ∀ w ∈ W, ∀ w' ∈ W,
      Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ ω a b ≠ 0) w w') :
    Algebra.adjoin ℝ (rankOneOp ω '' W) = ⊤ :=
  sec62_rankOne_generate_proved ω halt hnd W hspan hconn

/-! ## Lemma 7.1: a uniform exponent -/

/-- Lemma 7.1, arithmetic step: for each bound `B`, finitely many `m` have `φ(m) ≤ B`, a
positive `M` divisible by all of them exists, and every such `M` kills every complex root of
unity whose degree over `ℚ` is at most `B`. -/
theorem lem71_uniform_exponent (B : ℕ) :
    {m : ℕ | 0 < m ∧ m.totient ≤ B}.Finite ∧
      (∃ M : ℕ, 0 < M ∧ ∀ m, 0 < m → m.totient ≤ B → m ∣ M) ∧
      ∀ M : ℕ, (∀ m, 0 < m → m.totient ≤ B → m ∣ M) →
        ∀ ζ : ℂ, IsOfFinOrder ζ → (minpoly ℚ ζ).natDegree ≤ B → ζ ^ M = 1 :=
  lem71_uniform_exponent_proof B

/-! ## §10: a dense image with a proper orbit closure -/

/-- §10: for a unit vector `v`, `s(v) = 2 v v^* - I` lies in `SU(3)`, is an involution, fixes
`v` and negates the orthogonal complement of `v` (eigenvalues `1, -1, -1`). -/
theorem sec10_s_mem_SU3 (v : Fin 3 → ℂ) (hv : star v ⬝ᵥ v = 1) :
    sMat v ∈ specialUnitaryGroup (Fin 3) ℂ ∧ sMat v * sMat v = 1 ∧ sMat v *ᵥ v = v ∧
      ∀ w, star v ⬝ᵥ w = 0 → sMat v *ᵥ w = -w :=
  sec10_s_mem_SU3_proof v hv

/-- §10, "The relations hold": the images `s_1, s_1, s_2, s_2, s_3, s_3` of the six generators
of `Δ` have product one. -/
theorem sec10_relations (v : Fin 3 → Fin 3 → ℂ) (hv : ∀ j, star (v j) ⬝ᵥ v j = 1) :
    sMat (v 0) * sMat (v 0) * sMat (v 1) * sMat (v 1) * sMat (v 2) * sMat (v 2) = 1 :=
  sec10_relations_proof v hv

/-- §10: in the orthonormal eigenbasis, the plane vectors are unit vectors and `s_1 s_2` is the
circle element of angle `2(α - β)`, with `s_2 s_1` its inverse and powers along the circle. -/
theorem sec10_s1s2_circle (α β : ℝ) :
    star (planeVec α) ⬝ᵥ planeVec α = 1 ∧
      sMat (planeVec α) * sMat (planeVec β) = circleMat (2 * (α - β)) ∧
      sMat (planeVec β) * sMat (planeVec α) = circleMat (-(2 * (α - β))) ∧
      ∀ n : ℕ, (sMat (planeVec α) * sMat (planeVec β)) ^ n = circleMat (n * (2 * (α - β))) :=
  sec10_s1s2_circle_proof α β

/-- §10: when `(α - β)/π` is irrational, the subgroup generated by `s_1 s_2` is dense in the
circle `diag(e^{-iθ}, e^{iθ}, 1)`. -/
theorem sec10_circle_dense (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) :
    closure (range fun n : ℤ => circleMat (n * (2 * (α - β)))) = range circleMat :=
  sec10_circle_dense_proof α β hirr

/-- §10: for a real unit vector `v = (a, b, c)`,
`s(v) X_0 s(v)^{-1} = i (D - 2(v v^* D + D v v^*) + 4(a^2 - b^2) v v^*)`. -/
theorem sec10_Y_formula (a b c : ℝ) (habc : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    sMat (realVec a b c) * X0 * (sMat (realVec a b c))⁻¹ =
      I • (Dmat - (2 : ℂ) • (vecMulVec (realVec a b c) (star (realVec a b c)) * Dmat +
          Dmat * vecMulVec (realVec a b c) (star (realVec a b c))) +
        ((4 * (a ^ 2 - b ^ 2) : ℝ) : ℂ) • vecMulVec (realVec a b c) (star (realVec a b c))) :=
  sec10_Y_formula_proof a b c habc

/-- §10, display (19): for `v_3 = (1/√2, 1/2, 1/2)`, `4(a^2 - b^2) = 1` and
`Y_{12} = i/(2√2)`, `Y_{13} = -i/(2√2)`, `Y_{23} = 3i/4`. -/
theorem sec10_Y_entries :
    4 * ((1 / Real.sqrt 2) ^ 2 - (1 / 2 : ℝ) ^ 2) = 1 ∧
      Ymat 0 1 = I / ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
      Ymat 0 2 = -I / ((2 * Real.sqrt 2 : ℝ) : ℂ) ∧
      Ymat 1 2 = 3 * I / 4 :=
  sec10_Y_entries_proof

/-- §10: `(ad X_0)^2` has eigenvalue `0` on diagonal matrices, `-4` on the `12` root plane and
`-1` on the off-block matrices. -/
theorem sec10_adX0_sq :
    (∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsDiag → comm X0 (comm X0 M) = 0) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) → M i j = 0) →
          comm X0 (comm X0 M) = (-4 : ℂ) • M) ∧
      (∀ M : Matrix (Fin 3) (Fin 3) ℂ, (∀ i j, (i = 2 ↔ j = 2) → M i j = 0) →
          comm X0 (comm X0 M) = -M) :=
  sec10_adX0_sq_proof

/-- §10: `[U(e_1), U(i e_1)] = 2i diag(1, 0, -1)`. -/
theorem sec10_bracket_U :
    comm (Uoff ![1, 0]) (Uoff ![I, 0]) = (2 * I) • diagonal ![(1 : ℂ), 0, -1] :=
  sec10_bracket_U_proof

/-- §10: the real Lie algebra generated by `X_0` and `Y` is `su(3)`. -/
theorem sec10_lieSpan_su3 :
    lieClosure {X0, Ymat} = su3 :=
  sec10_lieSpan_su3_proved

/-- §10: for `(α - β)/π` irrational, the image of the even subgroup of `Δ` is dense in `SU(3)`. The
generators `q_j` map to the involutions `s_1, s_1, s_2, s_2, s_3, s_3`, so the even words are generated, as a
monoid, by the pair products `s_i s_j`; the closure of the monoid they generate is all of `SU(3)`. Here
`s_1 = s(planeVec α)`, `s_2 = s(planeVec β)` and `s_3 = s(v_3)` in the orthonormal eigenbasis. -/
theorem sec10_dense_even (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) :
    let s : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
      ![sMat (planeVec α), sMat (planeVec β), sMat v3]
    closure (↑(Submonoid.closure (Set.range fun ij : Fin 3 × Fin 3 ↦ s ij.1 * s ij.2)) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) :=
  sec10_dense_even_proved α β hirr

/-- §10: for `t/π` irrational, the element with eigenvalues `e^{it}, e^{it}, e^{-2it}` lies in
`SU(3)` and is not conjugate to its inverse, even in `GL_3(ℂ)`. -/
theorem sec10_inverse_not_conj (t : ℝ) (ht : Irrational (t / Real.pi)) :
    gMat t ∈ specialUnitaryGroup (Fin 3) ℂ ∧
      ¬ ∃ g : GL (Fin 3) ℂ, (g : Matrix (Fin 3) (Fin 3) ℂ) * gMat t * (g⁻¹ : GL (Fin 3) ℂ) =
        (gMat t)⁻¹ :=
  sec10_inverse_not_conj_proof t ht

end GoldmanDenseOrbits
