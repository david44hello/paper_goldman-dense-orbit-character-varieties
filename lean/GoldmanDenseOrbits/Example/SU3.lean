-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Surface.Twists
public import GoldmanDenseOrbits.Paper.Statements
public import GoldmanDenseOrbits.Proofs.TracelessLog

/-!
# A dense image with a proper orbit closure

A representation of the genus-two surface group in `SU(3)` with dense image whose mapping class group
orbit lies in a proper closed subset of its component: the fixed set of the hyperelliptic involution.
-/

@[expose] public section

open scoped commutatorElement
open Matrix Set

namespace GoldmanDenseOrbits

/-! ### The hyperelliptic involution -/

/-- In a group, the relation of genus two gives this conjugation identity. -/
theorem relation_two {H : Type*} [Group H] {x₁ y₁ x₂ y₂ : H}
    (h : x₁ * y₁ * x₁⁻¹ * y₁⁻¹ * (x₂ * y₂ * x₂⁻¹ * y₂⁻¹) = 1) :
    x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹ = y₁⁻¹ * x₂ := by
  have h1 : y₁ * x₁ * y₁⁻¹ * x₁⁻¹ = x₂ * y₂ * x₂⁻¹ * y₂⁻¹ := by
    rw [← inv_eq_of_mul_eq_one_right h]; group
  calc x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹
      = y₁⁻¹ * (y₁ * x₁ * y₁⁻¹ * x₁⁻¹) * (y₂ * x₂ * y₂⁻¹) := by group
    _ = y₁⁻¹ * x₂ := by rw [h1]; group

section Commute

variable {G : Type*} [Group G]

theorem Rep.rel_two (a : Rep 2 G) :
    a.val (0, false) * a.val (0, true) * (a.val (0, false))⁻¹ * (a.val (0, true))⁻¹ *
      (a.val (1, false) * a.val (1, true) * (a.val (1, false))⁻¹ * (a.val (1, true))⁻¹) = 1 := by
  have h := a.rel
  rw [relator_two] at h
  simpa [commutatorElement_def, genA, genB] using h

/-- To show that the inverses of two mapping classes commute on characters it suffices to compare the
values of the substitutions on the generators. -/
theorem smul_comm_of_words (φ ψ : mcg 2) (u : FreeGroup (Gen 2))
    (h : ∀ (a : Rep 2 G) (s : Gen 2),
      a.hom ((φ : MulAut (FreeGroup (Gen 2))) ((ψ : MulAut (FreeGroup (Gen 2))) (.of s))) =
        a.hom (u * (ψ : MulAut (FreeGroup (Gen 2))) ((φ : MulAut (FreeGroup (Gen 2))) (.of s)) * u⁻¹))
    (x : CharSpace 2 G) : φ • ψ • x = ψ • φ • x := by
  have key : ∀ y : CharSpace 2 G, ψ⁻¹ • φ⁻¹ • y = φ⁻¹ • ψ⁻¹ • y := by
    intro y
    obtain ⟨a, rfl⟩ := CharSpace.mk_surjective y
    simp only [CharSpace.smul_mk]
    rw [CharSpace.mk_eq_mk]
    refine ⟨a.hom u, Rep.hom_injective ?_⟩
    ext s
    rw [Rep.hom_conj]
    simp only [Rep.hom_mcg, inv_inv]
    rw [h a s]
    simp
  have h2 := key (φ • ψ • x)
  rw [inv_smul_smul, inv_smul_smul] at h2
  have h3 : ψ • φ • x = ψ • φ • (φ⁻¹ • ψ⁻¹ • φ • ψ • x) := by rw [← h2]
  rw [h3, smul_inv_smul, smul_inv_smul]

theorem hyp_comm_twistA (i : Fin 2) (x : CharSpace 2 G) : hyp • twistA i • x = twistA i • hyp • x := by
  fin_cases i
  · refine smul_comm_of_words _ _ (genA 0) (fun a s => ?_) x
    obtain ⟨k, _ | _⟩ := s <;> fin_cases k <;>
      simp [hyp, twistA, hypFun, genA, genB] <;> group
  · refine smul_comm_of_words _ _ 1 (fun a s => ?_) x
    obtain ⟨k, _ | _⟩ := s <;> fin_cases k <;>
      simp [hyp, twistA, hypFun, genA, genB] <;> group

theorem hyp_comm_twistB (i : Fin 2) (x : CharSpace 2 G) : hyp • twistB i • x = twistB i • hyp • x := by
  refine smul_comm_of_words _ _ 1 (fun a s => ?_) x
  fin_cases i <;> obtain ⟨k, _ | _⟩ := s <;> fin_cases k <;>
    simp [hyp, twistB, hypFun, genA, genB] <;> group

theorem hyp_comm_twistC (hij : ((0 : Fin 2) : ℕ) + 1 = (1 : Fin 2)) (x : CharSpace 2 G) :
    hyp • twistC 0 1 hij • x = twistC 0 1 hij • hyp • x := by
  refine smul_comm_of_words _ _ 1 (fun a s => ?_) x
  have hr := relation_two a.rel_two
  have hr' : a.val (1, true) * a.val (1, false) * (a.val (1, true))⁻¹ * (a.val (1, false))⁻¹ =
      a.val (0, false) * a.val (0, true) * (a.val (0, false))⁻¹ * (a.val (0, true))⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left a.rel_two]; group
  generalize h1 : a.val (0, false) = x₁ at hr hr'
  generalize h2 : a.val (0, true) = y₁ at hr hr'
  generalize h3 : a.val (1, false) = x₂ at hr hr'
  generalize h4 : a.val (1, true) = y₂ at hr hr'
  obtain ⟨k, _ | _⟩ := s <;> fin_cases k
  · simp [hyp, twistC, twistCFun, curveC, hypFun, genA, genB]
  · simp [hyp, twistC, twistCFun, curveC, hypFun, genA, genB, h1, h2, h3, h4]
    calc _ = (x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹) * (x₁⁻¹ * y₂ * x₂⁻¹ * y₂⁻¹ * x₁) *
          (x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹)⁻¹ := by group
      _ = _ := by rw [hr]; group
  · simp [hyp, twistC, twistCFun, curveC, hypFun, genA, genB, h1, h2, h3, h4]
    calc _ = (x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹) * x₁⁻¹ := by group
      _ = _ := by rw [hr]; group
  · simp [hyp, twistC, twistCFun, curveC, hypFun, genA, genB, h1, h2, h3, h4]
    calc _ = (x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹) * (x₂⁻¹ * y₂⁻¹ * x₁) *
          (x₁ * y₁⁻¹ * x₁⁻¹ * y₂ * x₂ * y₂⁻¹)⁻¹ := by group
      _ = y₁⁻¹ * x₂ * x₁⁻¹ * (x₁ * y₁ * x₁⁻¹ * y₁⁻¹) * y₁ * x₁ * y₁⁻¹ * x₂⁻¹ * y₂⁻¹ * x₁ * x₂⁻¹ *
          y₁ := by rw [hr]; group
      _ = _ := by rw [← hr']; group

/-- The hyperelliptic involution commutes on characters with every mapping class. -/
theorem hyp_central (hgen : LickorishGenerate 2) (φ : mcg 2) (x : CharSpace 2 G) :
    hyp • φ • x = φ • hyp • x := by
  obtain ⟨ψ, hψ, h⟩ := hgen.exists_smul_eq φ
  rw [h, h]
  clear h
  induction hψ using Subgroup.closure_induction generalizing x with
  | mem ψ hψ =>
    rcases hψ with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, hij, rfl⟩
    · exact hyp_comm_twistA i x
    · exact hyp_comm_twistB i x
    · have hi : i = 0 := by omega
      have hj : j = 1 := by omega
      subst hi hj
      exact hyp_comm_twistC hij x
  | one => simp
  | mul ψ ψ' _ _ h1 h2 => rw [mul_smul, mul_smul, h1, h2]
  | inv ψ _ h1 =>
    have h2 := h1 (ψ⁻¹ • x)
    rw [smul_inv_smul] at h2
    rw [h2, inv_smul_smul]

theorem orbit_subset_hypFixed (hgen : LickorishGenerate 2) {x : CharSpace 2 G} (hx : x ∈ hypFixed G) :
    MulAction.orbit (mcg 2) x ⊆ hypFixed G := by
  rintro _ ⟨φ, rfl⟩
  change hyp • φ • x = φ • x
  rw [hyp_central hgen, show hyp • x = x from hx]

theorem isClosed_hypFixed [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] :
    IsClosed (hypFixed G) := by
  rw [← CharSpace.isQuotientMap_mk.isClosed_preimage]
  have h1 : CharSpace.mk ⁻¹' hypFixed G =
      Prod.snd '' {p : G × Rep 2 G | p.1 • p.2 = hyp • p.2} := by
    ext a
    constructor
    · intro ha
      obtain ⟨h, hh⟩ := CharSpace.mk_eq_mk.mp (show CharSpace.mk (hyp • a) = CharSpace.mk a from ha)
      exact ⟨(h, a), hh, rfl⟩
    · rintro ⟨⟨h, a⟩, hh, rfl⟩
      exact CharSpace.mk_eq_mk.mpr ⟨h, hh⟩
  rw [h1]
  refine isClosedMap_snd_of_compactSpace _ (isClosed_eq continuous_smul ?_)
  exact (continuous_const_smul hyp).comp continuous_snd

end Commute

/-! ### The representation -/

/-- Two arbitrary elements give a representation of genus two with both handles commuting. -/
def handleRep {G : Type*} [Group G] (x y : G) : Rep 2 G where
  val
    | (0, false) => x
    | (0, true) => x⁻¹
    | (1, false) => y
    | (1, true) => 1
  rel := by
    rw [relator_two]
    simp [commutatorElement_def, genA, genB]

theorem continuous_handleRep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous fun p : G × G => handleRep p.1 p.2 := by
  rw [Rep.continuous_iff]
  rintro ⟨k, _ | _⟩ <;> fin_cases k
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.inv
  · exact continuous_const

instance : IsTopologicalGroup SU3 where
  continuous_inv := by
    have h : (fun x : SU3 => ((x⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ)) = fun x => star x.1 := rfl
    refine Continuous.subtype_mk (f := fun x : SU3 => star x.1) ?_ _
    exact continuous_star.comp continuous_subtype_val

theorem isClosed_SU3 :
    IsClosed ((specialUnitaryGroup (Fin 3) ℂ : Submonoid _) : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have h1 : IsClosed (unitary (Matrix (Fin 3) (Fin 3) ℂ) : Set (Matrix (Fin 3) (Fin 3) ℂ)) :=
    isClosed_unitary
  have h2 : IsClosed {A : Matrix (Fin 3) (Fin 3) ℂ | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have h3 : ((specialUnitaryGroup (Fin 3) ℂ : Submonoid _) : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      (unitary (Matrix (Fin 3) (Fin 3) ℂ) : Set (Matrix (Fin 3) (Fin 3) ℂ)) ∩ {A | A.det = 1} := by
    ext A
    exact mem_specialUnitaryGroup_iff
  rw [h3]
  exact h1.inter h2

instance : CompactSpace SU3 := by
  refine isCompact_iff_compactSpace.mp ?_
  have h1 : IsCompact (Set.univ.pi fun _ : Fin 3 => Set.univ.pi fun _ : Fin 3 =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset isClosed_SU3 ?_
  intro A hA
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp hA).1 i j

/-- The exponential of a traceless skew-Hermitian matrix has determinant one. -/
theorem det_exp_eq_one {B : Matrix (Fin 3) (Fin 3) ℂ} (h1 : Bᴴ = -B) (h2 : B.trace = 0) :
    (NormedSpace.exp B).det = 1 := by
  have hH : (Complex.I • B).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, h1]
    simp
  let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  have hU : U * star U = 1 := (mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.2
  have hU' : star U * U = 1 := (mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU
  have hunit : IsUnit U := ⟨⟨U, star U, hU, hU'⟩, rfl⟩
  let d : Fin 3 → ℂ := fun i => -Complex.I * (hH.eigenvalues i : ℂ)
  have hB : B = U * diagonal d * U⁻¹ := by
    have h3 : Complex.I • B = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * star U :=
      hH.spectral_theorem
    have h4 : diagonal d = -Complex.I • diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      rw [← diagonal_smul]; rfl
    rw [h4, hinv, Matrix.mul_smul, Matrix.smul_mul, ← h3, smul_smul]
    simp
  have htr : ∑ i, d i = 0 := by
    rw [← trace_diagonal, ← h2]
    conv_rhs => rw [hB]
    rw [trace_mul_comm, ← mul_assoc, hinv, hU', one_mul]
  rw [hB, Matrix.exp_conj _ _ hunit, Matrix.det_conj hunit, Matrix.exp_diagonal, det_diagonal,
    Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ]
  rw [← Complex.exp_sum, htr, Complex.exp_zero]

/-- Exponentials of `su(3)` lie in `SU(3)`. -/
theorem exp_mem_SU3 {B : Matrix (Fin 3) (Fin 3) ℂ} (hB : B ∈ su3) :
    NormedSpace.exp B ∈ specialUnitaryGroup (Fin 3) ℂ := by
  obtain ⟨h1, h2⟩ := hB
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
  refine ⟨?_, det_exp_eq_one h1 h2⟩
  rw [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, h1, ← Matrix.exp_add_of_commute _ _
    (Commute.neg_right (Commute.refl B)), add_neg_cancel, NormedSpace.exp_zero]

theorem v3_unit' : star v3 ⬝ᵥ v3 = 1 := by
  have h : ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) = 1 / 2 := by
    rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [v3, realVec, dotProduct, Fin.sum_univ_three, Pi.star_apply]
  simp only [cons_val_zero, cons_val_one, cons_val, RCLike.star_def, Complex.conj_ofReal]
  push_cast
  rw [h]
  norm_num

open scoped Matrix.Norms.Operator in
instance : PreconnectedSpace SU3 := by
  rw [preconnectedSpace_iff_univ]
  have h1 : (Set.univ : Set SU3) ⊆ connectedComponent 1 := by
    rintro ⟨A, hA⟩ -
    obtain ⟨B, hB, rfl⟩ := traceless_log hA
    have hmem : ∀ t : ℝ, NormedSpace.exp (t • B) ∈ specialUnitaryGroup (Fin 3) ℂ := fun t =>
      exp_mem_SU3 (su3.smul_mem t hB)
    have h2 : IsPreconnected (range fun t : ℝ => (⟨NormedSpace.exp (t • B), hmem t⟩ : SU3)) :=
      isPreconnected_range (Continuous.subtype_mk
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)) _)
    exact h2.subset_connectedComponent ⟨0, Subtype.ext (by simp)⟩ ⟨1, Subtype.ext (by simp)⟩
  rw [Set.eq_univ_of_univ_subset h1 |>.symm]
  exact isPreconnected_connectedComponent

/-- A character given by two elements lies in the component of the trivial one. -/
theorem handleRep_mem_component (x y x' y' : SU3) :
    CharSpace.mk (handleRep x y) ∈ connectedComponent (CharSpace.mk (handleRep x' y')) := by
  have h1 : IsPreconnected (range fun p : SU3 × SU3 => CharSpace.mk (handleRep p.1 p.2)) :=
    isPreconnected_range (CharSpace.continuous_mk.comp continuous_handleRep)
  exact h1.subset_connectedComponent ⟨(x', y'), rfl⟩ ⟨(x, y), rfl⟩

/-- An element that is not conjugate to its inverse gives a character moved by the involution. -/
theorem handleRep_notMem_hypFixed {G : Type*} [Group G] (x : G) (hx : ¬ IsConj x x⁻¹) :
    CharSpace.mk (handleRep x 1) ∉ hypFixed G := by
  intro h
  have h2 : hyp • CharSpace.mk (handleRep x 1) = CharSpace.mk (handleRep x 1) := h
  have h3 : CharSpace.mk (hyp⁻¹ • handleRep x 1) = CharSpace.mk (handleRep x 1) := by
    rw [← CharSpace.smul_mk, inv_smul_eq_iff]
    exact h2.symm
  obtain ⟨u, hu⟩ := CharSpace.mk_eq_mk.mp h3
  apply hx
  rw [isConj_iff]
  refine ⟨u, ?_⟩
  have h4 := congrArg (fun r => Rep.hom r (genA 0)) hu
  have h5 : (handleRep x 1).hom (genA 0) = x := Rep.hom_of _ _
  have h6 : ((hyp : mcg 2) : MulAut (FreeGroup (Gen 2))) (genA 0) = (genA 0)⁻¹ := by
    simp [hyp, hypFun, genA]
  simp only [Rep.hom_conj, Rep.hom_mcg, inv_inv] at h4
  rw [h6, map_inv, h5] at h4
  exact h4

/-- An involution `s` with `x = s s₂` and `y = s₂ s₃` for involutions `s₂, s₃` exhibits the character of
`(x, y)` as a fixed point. -/
theorem handleRep_mem_hypFixed {G : Type*} [Group G] (s₁ s₂ s₃ : G) (h₁ : s₁ * s₁ = 1)
    (h₂ : s₂ * s₂ = 1) (h₃ : s₃ * s₃ = 1) :
    CharSpace.mk (handleRep (s₁ * s₂) (s₂ * s₃)) ∈ hypFixed G := by
  have e₁ : s₁⁻¹ = s₁ := inv_eq_of_mul_eq_one_left h₁
  have e₂ : s₂⁻¹ = s₂ := inv_eq_of_mul_eq_one_left h₂
  have e₃ : s₃⁻¹ = s₃ := inv_eq_of_mul_eq_one_left h₃
  have f₁ : ∀ z, s₁ * (s₁ * z) = z := fun z => by rw [← mul_assoc, h₁, one_mul]
  have f₂ : ∀ z, s₂ * (s₂ * z) = z := fun z => by rw [← mul_assoc, h₂, one_mul]
  have f₃ : ∀ z, s₃ * (s₃ * z) = z := fun z => by rw [← mul_assoc, h₃, one_mul]
  have h4 : hyp⁻¹ • CharSpace.mk (handleRep (s₁ * s₂) (s₂ * s₃)) =
      CharSpace.mk (handleRep (s₁ * s₂) (s₂ * s₃)) := by
    rw [CharSpace.smul_mk, CharSpace.mk_eq_mk]
    refine ⟨s₁, Rep.hom_injective ?_⟩
    ext s
    rw [Rep.hom_conj, Rep.hom_mcg, inv_inv]
    obtain ⟨k, _ | _⟩ := s <;> fin_cases k <;>
      simp [hyp, hypFun, genA, genB, handleRep, e₁, e₂, e₃, f₁, f₂, f₃, h₁, mul_assoc]
  exact (inv_smul_eq_iff.mp h4).symm

/-- Products of two out of three involutions are generated by two of them. -/
theorem pair_products_mem {G : Type*} [Group G] (H : Subgroup G) (S : Fin 3 → G)
    (hS : ∀ j, S j * S j = 1) (h01 : S 0 * S 1 ∈ H) (h12 : S 1 * S 2 ∈ H) (i j : Fin 3) :
    S i * S j ∈ H := by
  have hinv : ∀ i j, S i * S j ∈ H → S j * S i ∈ H := fun i j h => by
    have h1 := inv_mem h
    rwa [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left (hS i), inv_eq_of_mul_eq_one_left (hS j)] at h1
  have h02 : S 0 * S 2 ∈ H := by
    have h1 := mul_mem h01 h12
    rwa [mul_assoc, ← mul_assoc (S 1), hS, one_mul] at h1
  have hself : ∀ i, S i * S i ∈ H := fun i => by rw [hS]; exact one_mem H
  match i, j with
  | 0, 0 => exact hself 0
  | 1, 1 => exact hself 1
  | 2, 2 => exact hself 2
  | 0, 1 => exact h01
  | 1, 2 => exact h12
  | 0, 2 => exact h02
  | 1, 0 => exact hinv _ _ h01
  | 2, 1 => exact hinv _ _ h12
  | 2, 0 => exact hinv _ _ h02

/-- A subgroup of `SU(3)` containing the products of the three involutions is dense. -/
theorem dense_of_pair_products (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) (H : Subgroup SU3)
    (S : Fin 3 → SU3)
    (hval : ∀ j, (S j : Matrix (Fin 3) (Fin 3) ℂ) =
      (![sMat (planeVec α), sMat (planeVec β), sMat v3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) j)
    (hall : ∀ i j, S i * S j ∈ H) : Dense (H : Set SU3) := by
  have hdense := sec10_dense_even α β hirr
  have h1 : Submonoid.closure (Set.range fun ij : Fin 3 × Fin 3 ↦
      (![sMat (planeVec α), sMat (planeVec β), sMat v3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) ij.1 *
        (![sMat (planeVec α), sMat (planeVec β), sMat v3] : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) ij.2) ≤
        H.toSubmonoid.map (specialUnitaryGroup (Fin 3) ℂ).subtype := by
    rw [Submonoid.closure_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨S i * S j, hall i j, ?_⟩
    change (S i : Matrix (Fin 3) (Fin 3) ℂ) * (S j : Matrix (Fin 3) (Fin 3) ℂ) = _
    rw [hval, hval]
  intro A
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono (show _ ⊆ Subtype.val '' (H : Set SU3) from h1) ?_
  have h2 : (A : Matrix (Fin 3) (Fin 3) ℂ) ∈
      (specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := A.2
  rw [← hdense] at h2
  exact h2

/-- For `t/π` irrational the element with eigenvalues `e^{it}, e^{it}, e^{-2it}` is not conjugate to its
inverse in `SU(3)`. -/
theorem not_isConj_inv (t : ℝ) (ht : Irrational (t / Real.pi)) (x : SU3)
    (hx : (x : Matrix (Fin 3) (Fin 3) ℂ) = gMat t) : ¬ IsConj x x⁻¹ := by
  intro h
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  apply (sec10_inverse_not_conj t ht).2
  refine ⟨Units.map (specialUnitaryGroup (Fin 3) ℂ).subtype (toUnits c), ?_⟩
  have h1 := congrArg (Subtype.val : SU3 → Matrix (Fin 3) (Fin 3) ℂ) hc
  have h2 : ((x⁻¹ : SU3) : Matrix (Fin 3) (Fin 3) ℂ) = (gMat t)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← hx]
    exact congrArg (Subtype.val : SU3 → Matrix (Fin 3) (Fin 3) ℂ) (mul_inv_cancel x)
  rw [← h2, ← h1, ← hx]
  rfl

/-- **The example of Section 10.** Under the theorem of Lickorish on generators of the mapping class
group, there is a representation of the genus-two surface group in `SU(3)` with dense image whose orbit
under the whole mapping class group is contained in a closed set, the fixed set of the hyperelliptic
involution, that does not contain the component of the character. In particular the orbit is not dense in
its component. -/
theorem sec10_dense_image_orbit_not_dense (hgen : LickorishGenerate 2) :
    ∃ ρ : Rep 2 SU3, Dense (range ρ.toSurfaceGroupHom) ∧
      MulAction.orbit (mcg 2) (CharSpace.mk ρ) ⊆ hypFixed SU3 ∧ IsClosed (hypFixed SU3) ∧
      ¬ connectedComponent (CharSpace.mk ρ) ⊆ hypFixed SU3 ∧
      ¬ connectedComponent (CharSpace.mk ρ) ⊆ closure (MulAction.orbit (mcg 2) (CharSpace.mk ρ)) := by
  have hirr : Irrational ((Real.sqrt 2 * Real.pi - 0) / Real.pi) := by
    rw [sub_zero, mul_div_assoc, div_self Real.pi_ne_zero, mul_one]
    exact irrational_sqrt_two
  let α : ℝ := Real.sqrt 2 * Real.pi
  have hunit : ∀ j, star ((![planeVec α, planeVec 0, v3] : Fin 3 → Fin 3 → ℂ) j) ⬝ᵥ
      (![planeVec α, planeVec 0, v3] : Fin 3 → Fin 3 → ℂ) j = 1 := by
    intro j
    fin_cases j
    · exact (sec10_s1s2_circle α 0).1
    · exact (sec10_s1s2_circle 0 0).1
    · exact v3_unit'
  let S : Fin 3 → SU3 := fun j => ⟨sMat ((![planeVec α, planeVec 0, v3] : Fin 3 → Fin 3 → ℂ) j),
    (sec10_s_mem_SU3 _ (hunit j)).1⟩
  have hS : ∀ j, S j * S j = 1 := fun j => Subtype.ext (sec10_s_mem_SU3 _ (hunit j)).2.1
  let ρ : Rep 2 SU3 := handleRep (S 0 * S 1) (S 1 * S 2)
  have hfix : CharSpace.mk ρ ∈ hypFixed SU3 := handleRep_mem_hypFixed _ _ _ (hS 0) (hS 1) (hS 2)
  have horb := orbit_subset_hypFixed hgen hfix
  have hcl : IsClosed (hypFixed SU3) := isClosed_hypFixed
  suffices h : Dense (range ρ.toSurfaceGroupHom) ∧
      ¬ connectedComponent (CharSpace.mk ρ) ⊆ hypFixed SU3 from
    ⟨ρ, h.1, horb, hcl, h.2, fun hcon => h.2 (hcon.trans (closure_minimal horb hcl))⟩
  refine ⟨?_, fun hcon => ?_⟩
  · -- density of the image
    let H : Subgroup SU3 := ρ.toSurfaceGroupHom.range
    have hgenmem : ∀ s, ρ.val s ∈ H := fun s =>
      ⟨PresentedGroup.of s, PresentedGroup.toGroup.of (by rintro r rfl; exact ρ.rel)⟩
    refine dense_of_pair_products α 0 hirr H S (fun j => ?_)
      (pair_products_mem H S hS (hgenmem (0, false)) (hgenmem (1, false)))
    fin_cases j <;> rfl
  · -- a point of the component that is moved by the involution
    have ht : Irrational (Real.sqrt 2 * Real.pi / Real.pi) := by rwa [sub_zero] at hirr
    obtain ⟨hmem, -⟩ := sec10_inverse_not_conj _ ht
    let x : SU3 := ⟨gMat (Real.sqrt 2 * Real.pi), hmem⟩
    have hx : ¬ IsConj x x⁻¹ := not_isConj_inv _ ht x rfl
    exact handleRep_notMem_hypFixed x hx
      (hcon (handleRep_mem_component _ _ _ _))

end GoldmanDenseOrbits
