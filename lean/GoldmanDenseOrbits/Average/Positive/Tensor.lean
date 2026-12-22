-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Frames
public import GoldmanDenseOrbits.Main.Flow

/-!
# Tensor powers of a matrix, its conjugate and the unit

`tp N A` is the `N`-fold tensor power of the block matrix `diag (A, conj A, 1)`. Its entries are all
products of at most `N` entries of `A` and of their conjugates. `dtp N X` is its derivative at the
identity in the direction `X`.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n : ℕ}

/-- Entrywise derivative of a path of matrices. -/
def HD {κ ι : Type*} (A : ℝ → Matrix κ ι ℂ) (A' : Matrix κ ι ℂ) (s : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) s

namespace HD

variable {κ ι τ : Type*} {s : ℝ}

theorem const (A : Matrix κ ι ℂ) : HD (fun _ => A) 0 s := fun _ _ => hasDerivAt_const _ _

theorem mul [Fintype ι] {A : ℝ → Matrix κ ι ℂ} {A' : Matrix κ ι ℂ} {B : ℝ → Matrix ι τ ℂ}
    {B' : Matrix ι τ ℂ} (hA : HD A A' s) (hB : HD B B' s) :
    HD (fun t => A t * B t) (A' * B s + A s * B') s := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

theorem const_mul [Fintype ι] (C : Matrix κ ι ℂ) {B : ℝ → Matrix ι τ ℂ} {B' : Matrix ι τ ℂ}
    (hB : HD B B' s) : HD (fun t => C * B t) (C * B') s := by
  simpa using (const C).mul hB

theorem mul_const [Fintype ι] {A : ℝ → Matrix κ ι ℂ} {A' : Matrix κ ι ℂ} (hA : HD A A' s)
    (C : Matrix ι τ ℂ) : HD (fun t => A t * C) (A' * C) s := by
  simpa using hA.mul (const C)

theorem star {A : ℝ → Matrix κ ι ℂ} {A' : Matrix κ ι ℂ} (hA : HD A A' s) :
    HD (fun t => (A t)ᴴ) A'ᴴ s := by
  intro i j
  exact (hA j i).star

theorem unique {A : ℝ → Matrix κ ι ℂ} {A' A'' : Matrix κ ι ℂ} (h : HD A A' s) (h' : HD A A'' s) :
    A' = A'' := by
  ext i j
  exact (h i j).unique (h' i j)

theorem congr {A B : ℝ → Matrix κ ι ℂ} {A' : Matrix κ ι ℂ} (h : HD A A' s)
    (hAB : ∀ᶠ t in 𝓝 s, A t = B t) : HD B A' s := by
  intro i j
  refine (h i j).congr_of_eventuallyEq ?_
  filter_upwards [hAB] with t ht
  rw [ht]

theorem mulVec [Fintype ι] {A : ℝ → Matrix κ ι ℂ} {A' : Matrix κ ι ℂ} (h : HD A A' s) (w : ι → ℂ)
    (i : κ) : HasDerivAt (fun t => (A t *ᵥ w) i) ((A' *ᵥ w) i) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (h i j).mul_const _

/-- The straight path through `A` in the direction `X`. -/
theorem line (A X : Matrix κ ι ℂ) : HD (fun t : ℝ => A + t • X) X 0 := by
  intro i j
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (X i j)).const_add (A i j)
  simpa using h

end HD

section Exp

open scoped Matrix.Norms.Operator

/-- The derivative of a one-parameter group. -/
theorem HD.exp (X : Mat n) : HD (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  intro i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i)) j

theorem continuous_exp_mat : Continuous (NormedSpace.exp : Mat n → Mat n) :=
  NormedSpace.exp_continuous

theorem AnMat.exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {M : E → Mat n}
    (h : AnMat U M) : AnMat U fun t => NormedSpace.exp (M t) := by
  have h1 : AnalyticOnNhd ℝ M U := by
    intro t ht
    have h2 : AnalyticAt ℝ (fun t => ∑ i, ∑ j, M t i j • (Matrix.single i j 1 : Mat n)) t :=
      Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
        (h i j t ht).smul analyticAt_const
    refine h2.congr (Eventually.of_forall fun s => ?_)
    ext i j
    simp [Matrix.sum_apply, Matrix.single_apply]
    simp [ite_and]
  intro i j t ht
  have h3 := (NormedSpace.exp_analytic (𝕂 := ℝ) (M t)).comp (h1 t ht)
  let L : Mat n →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (L.toContinuousLinearMap.analyticAt _).comp h3

end Exp

/-! ### The tensor powers -/

/-- The index set of `diag (A, conj A, 1)`. -/
abbrev Hx (n : ℕ) := Fin n ⊕ (Fin n ⊕ Unit)

/-- The block matrix `diag (A, conj A, c)`. -/
def hatc (c : ℂ) (A : Mat n) : Matrix (Hx n) (Hx n) ℂ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => star (A i j)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => c
  | _, _ => 0

theorem hatc_mul (A B : Mat n) : hatc 1 (A * B) = hatc 1 A * hatc 1 B := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [hatc, Matrix.mul_apply, Fintype.sum_sum_type]

theorem hatc_one : hatc 1 (1 : Mat n) = 1 := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [hatc, Matrix.one_apply]

theorem hatc_star (A : Mat n) : hatc 1 Aᴴ = (hatc 1 A)ᴴ := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [hatc]

/-- The `N`-fold tensor power of `diag (A, conj A, 1)`. -/
def tp (N : ℕ) (A : Mat n) : Matrix (Fin N → Hx n) (Fin N → Hx n) ℂ :=
  fun f g => ∏ k, hatc 1 A (f k) (g k)

/-- The derivative of `tp N` at the identity. -/
def dtp (N : ℕ) (X : Mat n) : Matrix (Fin N → Hx n) (Fin N → Hx n) ℂ :=
  fun f g => ∑ k, (∏ l ∈ Finset.univ.erase k, (1 : Matrix (Hx n) (Hx n) ℂ) (f l) (g l)) •
    hatc 0 X (f k) (g k)

theorem tp_mul (N : ℕ) (A B : Mat n) : tp N (A * B) = tp N A * tp N B := by
  ext f g
  simp only [tp, hatc_mul, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem tp_one (N : ℕ) : tp N (1 : Mat n) = 1 := by
  ext f g
  simp only [tp, hatc_one, Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem tp_star (N : ℕ) (A : Mat n) : tp N Aᴴ = (tp N A)ᴴ := by
  ext f g
  simp [tp, hatc_star, Matrix.conjTranspose_apply]

theorem tp_pow (N : ℕ) (A : Mat n) (m : ℕ) : tp N (A ^ m) = tp N A ^ m := by
  induction m with
  | zero => simp [tp_one]
  | succ m ih => rw [pow_succ, pow_succ, tp_mul, ih]

theorem continuous_hatc (c : ℂ) (i j : Hx n) : Continuous fun A : Mat n => hatc c A i j := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [hatc] <;> fun_prop

theorem continuous_tp (N : ℕ) : Continuous (tp N : Mat n → _) := by
  refine continuous_matrix fun f g => ?_
  exact continuous_finsetProd _ fun k _ => continuous_hatc 1 _ _

theorem continuous_dtp (N : ℕ) : Continuous (dtp N : Mat n → _) := by
  refine continuous_matrix fun f g => ?_
  simp only [dtp, smul_eq_mul]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_hatc 0 _ _)

theorem AnMat.hatc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {M : E → Mat n}
    (h : AnMat U M) (c : ℂ) : AnMat U fun t => hatc c (M t) := by
  intro i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [GoldmanDenseOrbits.Positive.hatc]
  · exact h i j
  all_goals first
    | exact h.star j i
    | exact fun _ _ => analyticAt_const

theorem AnMat.tp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {M : E → Mat n}
    (h : AnMat U M) (N : ℕ) : AnMat U fun t => tp N (M t) := fun f g t ht =>
  Finset.analyticAt_fun_prod _ fun k _ => (h.hatc 1) (f k) (g k) t ht

theorem dtp_add (N : ℕ) (X Y : Mat n) : dtp N (X + Y) = dtp N X + dtp N Y := by
  ext f g
  simp only [dtp, Matrix.add_apply, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  generalize f k = i
  generalize g k = j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [hatc]

theorem dtp_smul (N : ℕ) (r : ℝ) (X : Mat n) : dtp N (r • X) = r • dtp N X := by
  ext f g
  simp only [dtp, Matrix.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm]
  congr 1
  generalize f k = i
  generalize g k = j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [hatc]

/-- `dtp N` as a real linear map. -/
def dtpL (N : ℕ) : Mat n →ₗ[ℝ] Matrix (Fin N → Hx n) (Fin N → Hx n) ℂ where
  toFun := dtp N
  map_add' := dtp_add N
  map_smul' := dtp_smul N

@[simp] theorem dtpL_apply (N : ℕ) (X : Mat n) : dtpL N X = dtp N X := rfl

/-- The derivative of the tensor power along a path through the identity. -/
theorem HD.tp {A : ℝ → Mat n} {A' : Mat n} {s : ℝ} (h : HD A A' s) (h1 : A s = 1) (N : ℕ) :
    HD (fun t => tp N (A t)) (dtp N A') s := by
  intro f g
  have h2 : ∀ i j : Hx n, HasDerivAt (fun t => hatc 1 (A t) i j) (hatc 0 A' i j) s := by
    intro i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [hatc]
    · exact h i j
    all_goals first
      | exact h.star j i
      | exact hasDerivAt_const _ _
  have h3 := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun k t => hatc 1 (A t) (f k) (g k))
    (f' := fun k => hatc 0 A' (f k) (g k)) (x := s) fun k _ => h2 _ _
  simp only [h1, hatc_one] at h3
  exact h3

theorem dtp_star (N : ℕ) (X : Mat n) : dtp N Xᴴ = (dtp N X)ᴴ := by
  have h1 := (HD.line 1 X).star.tp (by simp) N
  have h2 := ((HD.line 1 X).tp (by simp) N).star
  simp only [tp_star] at h1
  exact h1.unique h2

/-- The derivative intertwines conjugation. -/
theorem dtp_conj (N : ℕ) {A B : Mat n} (hAB : A * B = 1) (X : Mat n) :
    dtp N (A * X * B) = tp N A * dtp N X * tp N B := by
  have h1 := (((HD.line 1 X).const_mul A).mul_const B).tp (by simp [hAB]) N
  have h2 := (((HD.line 1 X).tp (by simp) N).const_mul (tp N A)).mul_const (tp N B)
  simp only [tp_mul] at h1
  exact h1.unique h2

end GoldmanDenseOrbits.Positive
