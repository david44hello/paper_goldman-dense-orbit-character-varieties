-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# Polynomial functions of a pair

A function of `A, B ∈ G` is polynomial if it is the restriction of a real polynomial in the real and
imaginary parts of the entries. Polynomial dependence passes to matrix-valued and operator-valued functions,
and to traces, determinants and coefficients of characteristic polynomials.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- The variables: real and imaginary parts of the entries of two matrices. -/
abbrev PVar (n : ℕ) := Bool × Fin n × Fin n × Bool

/-- A real function on pairs which is the restriction of a polynomial. -/
def PolyFun (f : G → G → ℝ) : Prop :=
  ∃ p : MvPolynomial (PVar n) ℝ, ∀ A B : G, MvPolynomial.eval (pairCoords (toMat A) (toMat B)) p = f A B

namespace PolyFun

theorem const (c : ℝ) : PolyFun (fun _ _ : G => c) := ⟨MvPolynomial.C c, fun _ _ => by simp⟩

theorem add {f g : G → G → ℝ} (hf : PolyFun f) (hg : PolyFun g) : PolyFun fun A B => f A B + g A B := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun A B => by simp [hp, hq]⟩

theorem mul {f g : G → G → ℝ} (hf : PolyFun f) (hg : PolyFun g) : PolyFun fun A B => f A B * g A B := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun A B => by simp [hp, hq]⟩

theorem neg {f : G → G → ℝ} (hf : PolyFun f) : PolyFun fun A B => - f A B := by
  simpa using (const (G := G) (-1)).mul hf

theorem sub {f g : G → G → ℝ} (hf : PolyFun f) (hg : PolyFun g) : PolyFun fun A B => f A B - g A B := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → G → G → ℝ} (hf : ∀ i, PolyFun (f i)) :
    PolyFun fun A B => ∑ i ∈ s, f i A B := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun A B => by simp [hp]⟩

theorem prod {ι : Type*} (s : Finset ι) {f : ι → G → G → ℝ} (hf : ∀ i, PolyFun (f i)) :
    PolyFun fun A B => ∏ i ∈ s, f i A B := by
  choose p hp using hf
  exact ⟨∏ i ∈ s, p i, fun A B => by simp [hp]⟩

/-- The determinant of a matrix with polynomial entries. -/
theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : G → G → Matrix ι ι ℝ}
    (hM : ∀ i j, PolyFun fun A B => M A B i j) : PolyFun fun A B => (M A B).det := by
  choose p hp using hM
  refine ⟨(Matrix.of p).det, fun A B => ?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hp]

/-- The coefficients of the characteristic polynomial of a matrix with polynomial entries. -/
theorem charpoly_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : G → G → Matrix ι ι ℝ}
    (hM : ∀ i j, PolyFun fun A B => M A B i j) (k : ℕ) :
    PolyFun fun A B => (M A B).charpoly.coeff k := by
  choose p hp using hM
  refine ⟨(Matrix.of p).charpoly.coeff k, fun A B => ?_⟩
  have h : (Matrix.of p).map (MvPolynomial.eval (pairCoords (toMat A) (toMat B))) = M A B := by
    ext i j
    simp [hp]
  change _ = (M A B).charpoly.coeff k
  rw [← h, Matrix.charpoly_map, Polynomial.coeff_map]

theorem continuous {f : G → G → ℝ} (hf : PolyFun f) : Continuous fun x : G × G => f x.1 x.2 := by
  obtain ⟨p, hp⟩ := hf
  simp_rw [← hp]
  refine (MvPolynomial.continuous_eval p).comp ?_
  have h1 : Continuous fun h : G => toMat h := continuous_subtype_val.comp continuous_subtype_val
  refine continuous_pi fun s => ?_
  rcases s with ⟨_ | _, i, j, _ | _⟩
  · exact Complex.continuous_re.comp ((continuous_apply_apply i j).comp (h1.comp continuous_fst))
  · exact Complex.continuous_im.comp ((continuous_apply_apply i j).comp (h1.comp continuous_fst))
  · exact Complex.continuous_re.comp ((continuous_apply_apply i j).comp (h1.comp continuous_snd))
  · exact Complex.continuous_im.comp ((continuous_apply_apply i j).comp (h1.comp continuous_snd))

end PolyFun

/-! ### Matrix-valued functions -/

/-- A complex function whose real and imaginary parts are polynomial. -/
def PolyC (f : G → G → ℂ) : Prop := PolyFun (fun A B => (f A B).re) ∧ PolyFun fun A B => (f A B).im

namespace PolyC

theorem const (c : ℂ) : PolyC (fun _ _ : G => c) := ⟨.const _, .const _⟩

theorem add {f g : G → G → ℂ} (hf : PolyC f) (hg : PolyC g) : PolyC fun A B => f A B + g A B :=
  ⟨by simpa using hf.1.add hg.1, by simpa using hf.2.add hg.2⟩

theorem mul {f g : G → G → ℂ} (hf : PolyC f) (hg : PolyC g) : PolyC fun A B => f A B * g A B :=
  ⟨by simpa using (hf.1.mul hg.1).sub (hf.2.mul hg.2),
    by simpa using (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem star {f : G → G → ℂ} (hf : PolyC f) : PolyC fun A B => Star.star (f A B) :=
  ⟨by simpa using hf.1, by simpa using hf.2.neg⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → G → G → ℂ} (hf : ∀ i, PolyC (f i)) :
    PolyC fun A B => ∑ i ∈ s, f i A B :=
  ⟨by simpa using PolyFun.sum s fun i => (hf i).1, by simpa using PolyFun.sum s fun i => (hf i).2⟩

end PolyC

/-- A matrix-valued function with polynomial entries. -/
def PolyMat (F : G → G → Mat n) : Prop := ∀ i j, PolyC fun A B => F A B i j

/-- Every real functional is a combination of real and imaginary parts of entries. -/
theorem functional_eq (φ : Mat n →ₗ[ℝ] ℝ) (X : Mat n) :
    φ X = ∑ i, ∑ j, ((X i j).re * φ (Matrix.single i j 1) + (X i j).im * φ (Matrix.single i j Complex.I)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (X i j) =
      (X i j).re • Matrix.single i j (1 : ℂ) + (X i j).im • Matrix.single i j Complex.I := by
    rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
    congr 1
    simp [Complex.re_add_im]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

namespace PolyMat

theorem const (X : Mat n) : PolyMat (fun _ _ : G => X) := fun _ _ => .const _

theorem fst : PolyMat (fun A _ : G => toMat A) := fun i j =>
  ⟨⟨MvPolynomial.X (false, i, j, false), fun _ _ => by simp [pairCoords, matCoords]⟩,
    ⟨MvPolynomial.X (false, i, j, true), fun _ _ => by simp [pairCoords, matCoords]⟩⟩

theorem snd : PolyMat (fun _ B : G => toMat B) := fun i j =>
  ⟨⟨MvPolynomial.X (true, i, j, false), fun _ _ => by simp [pairCoords, matCoords]⟩,
    ⟨MvPolynomial.X (true, i, j, true), fun _ _ => by simp [pairCoords, matCoords]⟩⟩

theorem add {F H : G → G → Mat n} (hF : PolyMat F) (hH : PolyMat H) :
    PolyMat fun A B => F A B + H A B := fun i j => (hF i j).add (hH i j)

theorem mul {F H : G → G → Mat n} (hF : PolyMat F) (hH : PolyMat H) :
    PolyMat fun A B => F A B * H A B := fun i j => by
  simp only [Matrix.mul_apply]
  exact .sum _ fun k => (hF i k).mul (hH k j)

theorem star {F : G → G → Mat n} (hF : PolyMat F) : PolyMat fun A B => Star.star (F A B) := fun i j => by
  simp only [Matrix.star_apply]
  exact (hF j i).star

theorem smul {f : G → G → ℝ} {F : G → G → Mat n} (hf : PolyFun f) (hF : PolyMat F) :
    PolyMat fun A B => f A B • F A B := fun i j =>
  ⟨by simpa using hf.mul (hF i j).1, by simpa using hf.mul (hF i j).2⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → G → G → Mat n} (hF : ∀ i, PolyMat (F i)) :
    PolyMat fun A B => ∑ i ∈ s, F i A B := fun i j => by
  simp only [Matrix.sum_apply]
  exact .sum _ fun k => hF k i j

theorem apply {F : G → G → Mat n} (hF : PolyMat F) (φ : Mat n →ₗ[ℝ] ℝ) : PolyFun fun A B => φ (F A B) := by
  have h : (fun A B => φ (F A B)) = fun A B => ∑ i, ∑ j, ((F A B i j).re * φ (Matrix.single i j 1) +
      (F A B i j).im * φ (Matrix.single i j Complex.I)) := by
    funext A B; exact functional_eq φ _
  rw [h]
  exact .sum _ fun i => .sum _ fun j => ((hF i j).1.mul (.const _)).add ((hF i j).2.mul (.const _))

theorem continuous {F : G → G → Mat n} (hF : PolyMat F) : Continuous fun x : G × G => F x.1 x.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h := (hF i j).1.continuous
  have h2 := (hF i j).2.continuous
  have h3 : (fun x : G × G => F x.1 x.2 i j) =
      fun x : G × G => (((F x.1 x.2 i j).re : ℝ) : ℂ) + ((F x.1 x.2 i j).im : ℝ) * Complex.I := by
    funext x; exact (Complex.re_add_im _).symm
  rw [h3]
  exact (Complex.continuous_ofReal.comp h).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)

end PolyMat

/-- A group-valued word whose matrix is polynomial. -/
def PolyG (w : G → G → G) : Prop := PolyMat fun A B => toMat (w A B)

namespace PolyG

theorem fst : PolyG (fun A _ : G => A) := PolyMat.fst
theorem snd : PolyG (fun _ B : G => B) := PolyMat.snd
theorem const (h : G) : PolyG (fun _ _ : G => h) := PolyMat.const _

theorem mul {v w : G → G → G} (hv : PolyG v) (hw : PolyG w) : PolyG fun A B => v A B * w A B :=
  PolyMat.mul hv hw

theorem inv {w : G → G → G} (hw : PolyG w) : PolyG fun A B => (w A B)⁻¹ := PolyMat.star hw

theorem pow {w : G → G → G} (hw : PolyG w) (k : ℕ) : PolyG fun A B => w A B ^ k := by
  induction k with
  | zero => simpa using const (1 : G)
  | succ k ih => simpa [pow_succ] using ih.mul hw

theorem zpow {w : G → G → G} (hw : PolyG w) (k : ℤ) : PolyG fun A B => w A B ^ k := by
  cases k with
  | ofNat k => simpa using hw.pow k
  | negSucc k => simpa [zpow_negSucc] using (hw.pow (k + 1)).inv

end PolyG

/-! ### Operator-valued functions -/

/-- Real operators on matrices. -/
abbrev Op (n : ℕ) := Module.End ℝ (Mat n)

/-- An operator-valued function which is polynomial on every matrix. -/
def PolyOp (F : G → G → Op n) : Prop := ∀ X, PolyMat fun A B => F A B X

/-- A fixed real basis of the space of matrices. -/
def matBasis (n : ℕ) : Module.Basis (Fin (Module.finrank ℝ (Mat n))) ℝ (Mat n) := Module.finBasis ℝ (Mat n)

/-- A coordinate in the fixed basis. -/
def matCoord (n : ℕ) (a : Fin (Module.finrank ℝ (Mat n))) : Mat n →ₗ[ℝ] ℝ := (matBasis n).coord a

theorem sum_matCoord (X : Mat n) : ∑ a, matCoord n a X • matBasis n a = X := (matBasis n).sum_repr X

theorem op_apply (F : Op n) (X : Mat n) : F X = ∑ a, matCoord n a X • F (matBasis n a) := by
  conv_lhs => rw [← sum_matCoord X]
  simp

theorem toMatrix_matBasis (F : Op n) (a c : Fin (Module.finrank ℝ (Mat n))) :
    LinearMap.toMatrix (matBasis n) (matBasis n) F a c = matCoord n a (F (matBasis n c)) := by
  rw [LinearMap.toMatrix_apply]; rfl

namespace PolyOp

theorem const (F : Op n) : PolyOp (fun _ _ : G => F) := fun _ => .const _

theorem add {F H : G → G → Op n} (hF : PolyOp F) (hH : PolyOp H) : PolyOp fun A B => F A B + H A B :=
  fun X => (hF X).add (hH X)

theorem smul {f : G → G → ℝ} {F : G → G → Op n} (hf : PolyFun f) (hF : PolyOp F) :
    PolyOp fun A B => f A B • F A B := fun X => (hF X).smul hf

theorem neg {F : G → G → Op n} (hF : PolyOp F) : PolyOp fun A B => - F A B := by
  have h : (fun A B => - F A B) = fun A B => (-1 : ℝ) • F A B := by
    funext A B; exact (neg_one_smul ℝ (F A B)).symm
  rw [h]
  exact smul (.const (-1)) hF

theorem sub {F H : G → G → Op n} (hF : PolyOp F) (hH : PolyOp H) : PolyOp fun A B => F A B - H A B := by
  simpa [sub_eq_add_neg] using hF.add hH.neg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → G → G → Op n} (hF : ∀ i, PolyOp (F i)) :
    PolyOp fun A B => ∑ i ∈ s, F i A B := fun X => by
  simp only [LinearMap.sum_apply]
  exact .sum _ fun k => hF k X

theorem apply {F : G → G → Op n} {H : G → G → Mat n} (hF : PolyOp F) (hH : PolyMat H) :
    PolyMat fun A B => F A B (H A B) := by
  have h : (fun A B => F A B (H A B)) =
      fun A B => ∑ a, matCoord n a (H A B) • F A B (matBasis n a) := by
    funext A B; exact op_apply _ _
  rw [h]
  exact .sum _ fun a => .smul (hH.apply _) (hF _)

theorem mul {F H : G → G → Op n} (hF : PolyOp F) (hH : PolyOp H) : PolyOp fun A B => F A B * H A B :=
  fun X => hF.apply (hH X)

theorem pow {F : G → G → Op n} (hF : PolyOp F) (k : ℕ) : PolyOp fun A B => F A B ^ k := by
  induction k with
  | zero => simpa using const (G := G) (1 : Op n)
  | succ k ih => simpa [pow_succ] using ih.mul hF

theorem ad {w : G → G → G} (hw : PolyG w) : PolyOp fun A B => Ad (w A B) := fun X =>
  (PolyMat.mul hw (.const X)).mul hw.star

theorem entry {F : G → G → Op n} (hF : PolyOp F) (a c) : PolyFun fun A B =>
    LinearMap.toMatrix (matBasis n) (matBasis n) (F A B) a c := by
  simp only [toMatrix_matBasis]
  exact (hF _).apply _

theorem trace {F : G → G → Op n} (hF : PolyOp F) :
    PolyFun fun A B => LinearMap.trace ℝ (Mat n) (F A B) := by
  simp only [LinearMap.trace_eq_matrix_trace ℝ (matBasis n), Matrix.trace, Matrix.diag_apply]
  exact .sum _ fun a => hF.entry a a

theorem det {F : G → G → Op n} (hF : PolyOp F) : PolyFun fun A B => LinearMap.det (F A B) := by
  simp only [← LinearMap.det_toMatrix (matBasis n)]
  exact .det fun i j => hF.entry i j

theorem charpoly_coeff {F : G → G → Op n} (hF : PolyOp F) (k : ℕ) :
    PolyFun fun A B => (F A B).charpoly.coeff k := by
  simp only [← LinearMap.charpoly_toMatrix _ (matBasis n)]
  exact .charpoly_coeff (fun i j => hF.entry i j) k

end PolyOp

/-! ### Pointwise limits of operators -/

/-- Pointwise convergence of operators. -/
def TendstoOp {β : Type*} (F : β → Op n) (l : Filter β) (F₀ : Op n) : Prop :=
  ∀ X, Tendsto (fun s => F s X) l (𝓝 (F₀ X))

/-- Real functionals on matrices are continuous. -/
theorem continuous_functional (φ : Mat n →ₗ[ℝ] ℝ) : Continuous φ := by
  have h : (φ : Mat n → ℝ) = fun X => ∑ i, ∑ j,
      ((X i j).re * φ (Matrix.single i j 1) + (X i j).im * φ (Matrix.single i j Complex.I)) := by
    funext X; exact functional_eq φ X
  rw [h]
  fun_prop

theorem continuous_op (F : Op n) : Continuous F := by
  have h : (F : Mat n → Mat n) = fun X => ∑ a, matCoord n a X • F (matBasis n a) := by
    funext X; exact op_apply F X
  rw [h]
  exact continuous_finsetSum _ fun a _ => (continuous_functional _).smul continuous_const

namespace TendstoOp

variable {β : Type*} {l : Filter β} {F H : β → Op n} {F₀ H₀ : Op n}

theorem const (F : Op n) : TendstoOp (fun _ : β => F) l F := fun _ => tendsto_const_nhds

theorem add (hF : TendstoOp F l F₀) (hH : TendstoOp H l H₀) :
    TendstoOp (fun s => F s + H s) l (F₀ + H₀) := fun X => (hF X).add (hH X)

theorem sub (hF : TendstoOp F l F₀) (hH : TendstoOp H l H₀) :
    TendstoOp (fun s => F s - H s) l (F₀ - H₀) := fun X => (hF X).sub (hH X)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → β → Op n} {F₀ : ι → Op n}
    (hF : ∀ i, TendstoOp (F i) l (F₀ i)) : TendstoOp (fun x => ∑ i ∈ s, F i x) l (∑ i ∈ s, F₀ i) := fun X => by
  simp only [LinearMap.sum_apply]
  exact tendsto_finsetSum _ fun i _ => hF i X

theorem apply (hF : TendstoOp F l F₀) {X : β → Mat n} {X₀ : Mat n} (hX : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun s => F s (X s)) l (𝓝 (F₀ X₀)) := by
  rw [op_apply F₀ X₀]
  simp_rw [op_apply (F _) (X _)]
  exact tendsto_finsetSum _ fun a _ => (((continuous_functional _).tendsto _).comp hX).smul (hF _)

theorem mul (hF : TendstoOp F l F₀) (hH : TendstoOp H l H₀) :
    TendstoOp (fun s => F s * H s) l (F₀ * H₀) := fun X => hF.apply (hH X)

theorem trace (hF : TendstoOp F l F₀) :
    Tendsto (fun s => LinearMap.trace ℝ (Mat n) (F s)) l (𝓝 (LinearMap.trace ℝ (Mat n) F₀)) := by
  simp only [LinearMap.trace_eq_matrix_trace ℝ (matBasis n), Matrix.trace, Matrix.diag_apply,
    toMatrix_matBasis]
  exact tendsto_finsetSum _ fun a _ => ((continuous_functional _).tendsto _).comp (hF _)

theorem det (hF : TendstoOp F l F₀) :
    Tendsto (fun s => LinearMap.det (F s)) l (𝓝 (LinearMap.det F₀)) := by
  simp only [← LinearMap.det_toMatrix (matBasis n)]
  refine ((Continuous.matrix_det continuous_id).tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [toMatrix_matBasis]
  exact ((continuous_functional _).tendsto _).comp (hF _)

end TendstoOp

end GoldmanDenseOrbits.PairPos
