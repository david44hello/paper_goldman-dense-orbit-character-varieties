-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Algebraic independence and Jacobians: the algebraic part

Let `A` be a domain over a field `F` of characteristic zero, with derivations `δ l` and elements `s i`
such that `δ l (s i)` is `1` for `l = i` and `0` otherwise. If elements `f j` are algebraic over `F[s]`
and algebraically independent over `F`, then the matrix `δ l (f j)` has a right inverse up to a nonzero
common denominator. Conversely, such a right inverse forces algebraic independence.
-/

@[expose] public section

open MvPolynomial

namespace GoldmanDenseOrbits

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

/-- `a` satisfies a nonzero polynomial whose coefficients are polynomials in the elements `s i`. -/
def IsAlgebraicOver {σ : Type*} (F : Type*) {A : Type*} [Field F] [CommRing A] [Algebra F A]
    (s : σ → A) (a : A) : Prop :=
  ∃ Q : Polynomial (MvPolynomial σ F), Q ≠ 0 ∧
    Q.eval₂ ((aeval s : MvPolynomial σ F →ₐ[F] A) : MvPolynomial σ F →+* A) a = 0

/-- The chain rule for a derivation applied to a polynomial in several elements. -/
theorem derivation_aeval {σ : Type*} [Fintype σ] (δ : Derivation F A A) (u : σ → A)
    (P : MvPolynomial σ F) :
    δ (aeval u P) = ∑ v, aeval u (pderiv v P) * δ (u v) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring

/-- The chain rule for a polynomial in one more element, with coefficients polynomial in the `u v`. -/
theorem derivation_eval₂ {σ : Type*} [Fintype σ] (u : σ → A) (a : A)
    (Q : Polynomial (MvPolynomial σ F)) :
    ∃ m : σ → A, ∀ δ : Derivation F A A,
      δ (Q.eval₂ ((aeval u : MvPolynomial σ F →ₐ[F] A) : MvPolynomial σ F →+* A) a) =
        Q.derivative.eval₂ ((aeval u : MvPolynomial σ F →ₐ[F] A) : MvPolynomial σ F →+* A) a * δ a
          + ∑ v, m v * δ (u v) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m₁, h₁⟩ := hp
    obtain ⟨m₂, h₂⟩ := hq
    refine ⟨fun v => m₁ v + m₂ v, fun δ => ?_⟩
    simp only [Polynomial.eval₂_add, map_add, h₁ δ, h₂ δ, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n c =>
    refine ⟨fun v => a ^ n * aeval u (pderiv v c), fun δ => ?_⟩
    have h1 : ∑ v, a ^ n * aeval u (pderiv v c) * δ (u v) = a ^ n * δ (aeval u c) := by
      rw [derivation_aeval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1]
    simp only [Polynomial.derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz,
      smul_eq_mul, Derivation.leibniz_pow, RingHom.coe_coe, map_mul, map_natCast, nsmul_eq_mul]
    ring

/-- An element that is a root of a nonzero polynomial over a domain of characteristic zero is a simple
root of some polynomial. -/
theorem exists_simple_relation {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (φ : R →+* A) (hφ : Function.Injective φ) (a : A) (Q : Polynomial R) (hQ : Q ≠ 0)
    (h0 : Q.eval₂ φ a = 0) :
    ∃ Q' : Polynomial R, Q'.eval₂ φ a = 0 ∧ Q'.derivative.eval₂ φ a ≠ 0 := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    by_cases hd : Q.derivative.eval₂ φ a = 0
    · have hpos : Q.natDegree ≠ 0 := by
        intro hz
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hz
        rw [← hc, Polynomial.eval₂_C] at h0
        have : c = 0 := hφ (by rw [h0, map_zero])
        exact hQ (by rw [← hc, this, Polynomial.C_0])
      have hne : Q.derivative ≠ 0 := fun h => hpos (Polynomial.derivative_eq_zero.mp h)
      exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hpos) _ hne hd rfl
    · exact ⟨Q, h0, hd⟩

private theorem right_inverse_entry {K : Type*} [Field K] (a r m q : K) (hq : q ≠ 0) :
    a * (-r * m) = q * r * (a * (-m / q)) := by
  field_simp

/-- Linear algebra step: if `k` elements `s i`, dual to `k` derivations, are simple roots of polynomials
in at most `k` elements `u v`, then the matrix `δ l (u v)` has a right inverse up to a denominator. -/
theorem exists_right_inverse_of_relations [IsDomain A] {k : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ k) (δ : Fin k → Derivation F A A) (s : Fin k → A)
    (hs : ∀ l i, δ l (s i) = if l = i then 1 else 0) (u : σ → A) (q : Fin k → A) (m : Fin k → σ → A)
    (hq : ∀ i, q i ≠ 0) (h : ∀ i l, q i * δ l (s i) + ∑ v, m i v * δ l (u v) = 0) :
    ∃ (d : A) (c : Fin k → σ → A), d ≠ 0 ∧
      ∀ v v', ∑ l, δ l (u v) * c l v' = if v = v' then d else 0 := by
  classical
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι : Function.Injective ι := IsFractionRing.injective A K
  have hq' : ∀ i, ι (q i) ≠ 0 := fun i hi => hq i (hι (by rw [hi, map_zero]))
  let J : Matrix σ (Fin k) K := Matrix.of fun v l => ι (δ l (u v))
  let N : Matrix (Fin k) σ K := Matrix.of fun i v => -(ι (m i v)) / ι (q i)
  have hNJ : N * J = 1 := by
    ext i l
    have h1 := congrArg ι (h i l)
    rw [hs, map_add, map_mul, map_sum, map_zero] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : ∑ v, N i v * J v l = -(∑ v, ι (m i v * δ l (u v))) / ι (q i) := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [N, J, Matrix.of_apply, map_mul]
      ring
    rw [h2, div_eq_iff (hq' i)]
    by_cases hil : l = i
    · subst hil
      simp only [ite_true, map_one, mul_one] at h1
      simp only [ite_true, one_mul]
      linear_combination -h1
    · simp only [ite_eq_right hil, map_zero, mul_zero, zero_add] at h1
      rw [ite_eq_right (Ne.symm hil), h1]
      simp
  have hcard : Fintype.card (Fin k) = Fintype.card σ := by
    refine le_antisymm ?_ (by simpa using hσ)
    have h1 : (N * J).rank = Fintype.card (Fin k) := by rw [hNJ, Matrix.rank_one]
    rw [← h1]
    exact (Matrix.rank_mul_le_left N J).trans (Matrix.rank_le_card_width N)
  have hJN : J * N = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).mp hNJ
  refine ⟨∏ l, q l, fun l v' => -(∏ l' ∈ Finset.univ.erase l, q l') * m l v',
    Finset.prod_ne_zero_iff.mpr fun i _ => hq i, fun v v' => hι ?_⟩
  have h3 := congrFun (congrFun hJN v) v'
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  rw [map_sum]
  have h4 : ∀ l, ι (δ l (u v) * (-(∏ l' ∈ Finset.univ.erase l, q l') * m l v'))
      = ι (∏ l, q l) * (J v l * N l v') := by
    intro l
    have h5 : ι (∏ l, q l) = ι (q l) * ι (∏ l' ∈ Finset.univ.erase l, q l') := by
      rw [← map_mul, Finset.mul_prod_erase Finset.univ q (Finset.mem_univ l)]
    rw [h5]
    simp only [map_mul, map_neg, J, N, Matrix.of_apply]
    exact right_inverse_entry _ _ _ _ (hq' l)
  rw [Finset.sum_congr rfl fun l _ => h4 l, ← Finset.mul_sum, h3]
  split_ifs <;> simp

/-- If all partial derivatives of a polynomial vanish, it is constant (characteristic zero). -/
theorem eq_C_of_pderiv_eq_zero [CharZero F] {σ : Type*} (P : MvPolynomial σ F)
    (h : ∀ j, pderiv j P = 0) : P = C (P.coeff 0) := by
  classical
  ext n
  rw [coeff_C]
  split_ifs with hn
  · rw [hn]
  · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hn (Finsupp.ext fun j => (hcon j).symm)
    have h1 := coeff_pderiv (i := j) P (n - Finsupp.single j 1)
    rw [h j, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    have h2 : n - Finsupp.single j 1 + Finsupp.single j 1 = n :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))
    rw [h2] at h1
    rcases mul_eq_zero.mp h1.symm with h3 | h3
    · exact h3
    · exact absurd h3 (Nat.cast_add_one_ne_zero _)

/-- A partial derivative of a polynomial that is not constant has smaller total degree. -/
theorem totalDegree_pderiv_lt {σ : Type*} (P : MvPolynomial σ F) (j : σ) (hP : P.totalDegree ≠ 0) :
    (pderiv j P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff (Nat.pos_of_ne_zero hP)]
  intro n hn
  have h1 : P.coeff (n + Finsupp.single j 1) ≠ 0 := by
    intro h0
    rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
    exact hn rfl
  have h2 := le_totalDegree (mem_support_iff.mpr h1)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  exact h2

/-- Elements whose Jacobian matrix has a right inverse up to a nonzero denominator are algebraically
independent. -/
theorem algebraicIndependent_of_right_inverse [IsDomain A] [CharZero F] {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] (δ : κ → Derivation F A A) (f : ι → A) (d : A) (c : κ → ι → A)
    (hd : d ≠ 0) (h : ∀ j j', ∑ l, δ l (f j) * c l j' = if j = j' then d else 0) :
    AlgebraicIndependent F f := by
  rw [algebraicIndependent_iff]
  intro P hP
  induction hn : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have hC : P = C (P.coeff 0) := by
      by_cases h0 : P.totalDegree = 0
      · exact totalDegree_eq_zero_iff_eq_C.mp h0
      refine eq_C_of_pderiv_eq_zero P fun j' => ?_
      refine ih _ (hn ▸ totalDegree_pderiv_lt P j' h0) _ ?_ rfl
      have h1 : ∀ l, ∑ j, aeval f (pderiv j P) * δ l (f j) = 0 := fun l => by
        rw [← derivation_aeval, hP, map_zero]
      have h2 : aeval f (pderiv j' P) * d = 0 := by
        calc aeval f (pderiv j' P) * d
            = ∑ j, aeval f (pderiv j P) * ∑ l, δ l (f j) * c l j' := by
              simp_rw [h]
              simp
          _ = ∑ l, (∑ j, aeval f (pderiv j P) * δ l (f j)) * c l j' := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by simp [h1]
      exact (mul_eq_zero.mp h2).resolve_right hd
    rw [hC, aeval_C] at hP
    have h3 : P.coeff 0 = 0 := (algebraMap F A).injective (by rw [hP, map_zero])
    rw [hC, h3, C_0]

/-- For algebraically independent `w`, being algebraic over the algebra they generate is the same as
satisfying a nonzero polynomial with coefficients polynomial in `w`. -/
theorem isAlgebraic_adjoin_iff_isAlgebraicOver {σ : Type*} {w : σ → A} (hw : AlgebraicIndependent F w)
    (a : A) : IsAlgebraic (Algebra.adjoin F (Set.range w)) a ↔ IsAlgebraicOver F w a := by
  let e := hw.aevalEquiv
  have he : ∀ p, ((e p : Algebra.adjoin F (Set.range w)) : A) = aeval w p :=
    fun p => hw.algebraMap_aevalEquiv p
  constructor
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p.map (e.symm : _ →+* MvPolynomial σ F), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff e.symm.injective).mpr hp0
    · rw [Polynomial.eval₂_map, ← hp, Polynomial.aeval_def]
      congr 1
      ext x
      have := he (e.symm x)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this.symm
  · rintro ⟨Q, hQ0, hQ⟩
    refine ⟨Q.map (e : MvPolynomial σ F →+* _), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff e.injective).mpr hQ0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hQ]
      rfl

/-- Evaluating a relation in a subalgebra or in the whole algebra gives the same element. -/
theorem eval₂_aeval_coe {σ : Type*} (D : Subalgebra F A) (w : σ → D) (a : D)
    (Q : Polynomial (MvPolynomial σ F)) :
    ((Q.eval₂ ((aeval w : MvPolynomial σ F →ₐ[F] D) : MvPolynomial σ F →+* D) a : D) : A) =
      Q.eval₂ ((aeval fun v => (w v : A) : MvPolynomial σ F →ₐ[F] A) : MvPolynomial σ F →+* A) a := by
  have h1 := Polynomial.hom_eval₂ Q
    ((aeval w : MvPolynomial σ F →ₐ[F] D) : MvPolynomial σ F →+* D) (D.val : D →+* A) a
  refine h1.trans ?_
  congr 1
  ext x <;> simp

/-- **Algebraic core of the rank bound.** Algebraically independent elements that are algebraic over
`F[s]` have a Jacobian matrix with a right inverse, up to a nonzero denominator. -/
theorem exists_right_inverse_of_algebraicIndependent [IsDomain A] [CharZero F] {k : ℕ} {ι : Type*}
    [DecidableEq ι] (δ : Fin k → Derivation F A A) (s : Fin k → A)
    (hs : ∀ l i, δ l (s i) = if l = i then 1 else 0) (f : ι → A) (hf : AlgebraicIndependent F f)
    (halg : ∀ j, IsAlgebraicOver F s (f j)) :
    ∃ (d : A) (c : Fin k → ι → A), d ≠ 0 ∧
      ∀ j j', ∑ l, δ l (f j) * c l j' = if j = j' then d else 0 := by
  classical
  have hsind : AlgebraicIndependent F s :=
    algebraicIndependent_of_right_inverse δ s 1 (fun l i => if l = i then 1 else 0) one_ne_zero
      fun j j' => by simp [hs, eq_comm]
  -- a transcendence basis `u` with `range f ⊆ u ⊆ range f ∪ range s`, inside the algebra they generate
  let t : Set A := Set.range f ∪ Set.range s
  let D : Subalgebra F A := Algebra.adjoin F t
  have hfD : ∀ j, f j ∈ D := fun j => Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
  have hsD : ∀ i, s i ∈ D := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  let f' : ι → D := fun j => ⟨f j, hfD j⟩
  let s' : Fin k → D := fun i => ⟨s i, hsD i⟩
  have hval : Function.Injective D.val := Subtype.val_injective
  have hf' : AlgebraicIndependent F f' := AlgebraicIndependent.of_comp D.val (by exact hf)
  have hs' : AlgebraicIndependent F s' := AlgebraicIndependent.of_comp D.val (by exact hsind)
  have htop : Algebra.adjoin F (Set.range f' ∪ Set.range s') = ⊤ := by
    have h1 : D.val '' (Set.range f' ∪ Set.range s') = t := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
    refine Subalgebra.map_injective (f := D.val) hval ?_
    rw [AlgHom.map_adjoin, h1, Algebra.map_top, Subalgebra.range_val]
  -- every element of `D` is algebraic over `F[s']`
  have hfalg : ∀ j, IsAlgebraic (Algebra.adjoin F (Set.range s')) (f' j) := fun j => by
    rw [isAlgebraic_adjoin_iff_isAlgebraicOver hs']
    obtain ⟨Q, hQ0, hQ⟩ := halg j
    exact ⟨Q, hQ0, hval ((eval₂_aeval_coe D s' (f' j) Q).trans (hQ.trans (map_zero _).symm))⟩
  have halgD : ∀ T : Set D, Algebra.IsAlgebraic (Algebra.adjoin F (T ∪ Set.range f' ∪ Set.range s')) D :=
    fun T => ⟨fun x => by
      have hx : x ∈ Algebra.adjoin F (T ∪ Set.range f' ∪ Set.range s') := by
        have h2 : Algebra.adjoin F (Set.range f' ∪ Set.range s') ≤
            Algebra.adjoin F (T ∪ Set.range f' ∪ Set.range s') :=
          Algebra.adjoin_mono (by rw [Set.union_assoc]; exact Set.subset_union_right)
        exact h2 (htop ▸ Algebra.mem_top)
      exact isAlgebraic_algebraMap
        (⟨x, hx⟩ : Algebra.adjoin F (T ∪ Set.range f' ∪ Set.range s'))⟩
  have halgs : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range s')) D := ⟨fun x => by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := ∅ ∪ Set.range f' ∪ Set.range s') ?_ ((halgD ∅).isAlgebraic x)
    rintro y ⟨(hy | ⟨j, rfl⟩) | hy, hy'⟩
    · exact absurd hy (Set.notMem_empty y)
    · exact hfalg j
    · exact absurd hy hy'⟩
  have := halgD (Set.range f')
  obtain ⟨u, hfu, hut, hu⟩ := exists_isTranscendenceBasis_between (R := F) (Set.range f')
    (Set.range f' ∪ Set.range f' ∪ Set.range s')
    (by rw [Set.union_self]; exact Set.subset_union_left) hf'.coe_range
  have hs'b : IsTranscendenceBasis F s' := hs'.isTranscendenceBasis_iff_isAlgebraic.mpr halgs
  have hcard : Cardinal.mk u = (k : Cardinal) := by
    have h1 := (hs'b.lift_cardinalMk_eq hu).symm
    simpa using h1
  have hufin : Finite u := Cardinal.mk_lt_aleph0_iff.mp (hcard ▸ Cardinal.natCast_lt_aleph0)
  let _ : Fintype u := Fintype.ofFinite u
  have hucard : Fintype.card u ≤ k := by
    have h1 : (Fintype.card u : Cardinal) = k := by rw [← Cardinal.mk_fintype, hcard]
    exact_mod_cast h1.le
  -- a simple relation for each `s i` over the basis
  let w : u → A := fun v => ((v : D) : A)
  have hw : AlgebraicIndependent F w := hu.1.map' (f := D.val) hval
  have hrel : ∀ i, ∃ (q : A) (m : u → A), q ≠ 0 ∧ ∀ l, q * δ l (s i) + ∑ v, m v * δ l (w v) = 0 := by
    intro i
    have h1 : IsAlgebraicOver F (fun v : u => (v : D)) (s' i) :=
      (isAlgebraic_adjoin_iff_isAlgebraicOver hu.1 (s' i)).mp (hu.isAlgebraic.isAlgebraic (s' i))
    obtain ⟨Q, hQ0, hQ⟩ := h1
    have h2 : Q.eval₂ ((aeval w : MvPolynomial u F →ₐ[F] A) : MvPolynomial u F →+* A) (s i) = 0 := by
      rw [← eval₂_aeval_coe D (fun v : u => (v : D)) (s' i) Q, hQ]
      rfl
    obtain ⟨Q', hQ', hder⟩ := exists_simple_relation
      ((aeval w : MvPolynomial u F →ₐ[F] A) : MvPolynomial u F →+* A)
      (algebraicIndependent_iff_injective_aeval.mp hw) (s i) Q hQ0 h2
    obtain ⟨m, hm⟩ := derivation_eval₂ w (s i) Q'
    exact ⟨_, m, hder, fun l => by rw [← hm (δ l), hQ', map_zero]⟩
  choose q m hq hm using hrel
  obtain ⟨d, c, hd, hc⟩ := exists_right_inverse_of_relations hucard δ s hs w q m hq hm
  let e : ι → u := fun j => ⟨f' j, hfu ⟨j, rfl⟩⟩
  have he : Function.Injective e := fun j j' h => hf'.injective (congrArg Subtype.val h)
  refine ⟨d, fun l j => c l (e j), hd, fun j j' => ?_⟩
  have := hc (e j) (e j')
  simpa [he.eq_iff] using this


end GoldmanDenseOrbits
