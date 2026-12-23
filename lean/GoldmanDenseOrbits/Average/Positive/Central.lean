-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Abelian

/-!
# The central directions span the centre

* Nonseparating curves generate the surface group modulo commutators.
* If the image of `ρ` in the abelian quotient is dense, a subspace of the centre that contains the
  projections of the Lie algebras of all cyclic closures is the whole centre.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Curves generate the homology -/

section Curves

variable [NeZero g] {A : Type*} [CommGroup A]

omit [NeZero g] in
theorem gen_mul_apply (ψ φ : mcg g) (s : Gen g) :
    gen (ψ * φ) s = PresentedGroup.mk {relator g} ((ψ : MulAut (FreeGroup (Gen g)))
      ((φ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))) := rfl

/-- If a homomorphism to a commutative group sends all curves `ψ(a_1)` into a subgroup `N`, then it
sends everything into `N`. -/
theorem map_mem_of_curves (f : SurfaceGroup g →* A) (N : Subgroup A) (h : ∀ ψ : mcg g, f (curve ψ) ∈ N)
    (x : SurfaceGroup g) : f x ∈ N := by
  have key : ∀ k : ℕ, ∀ i : Fin g, (i : ℕ) = k → ∀ ψ : mcg g,
      f (gen ψ (i, false)) ∈ N ∧ f (gen ψ (i, true)) ∈ N := by
    -- from the curves `ψ(a_i)` for all `ψ` to the curves `ψ(b_i)`
    have hB : ∀ i : Fin g, (∀ ψ : mcg g, f (gen ψ (i, false)) ∈ N) →
        ∀ ψ : mcg g, f (gen ψ (i, true)) ∈ N := by
      intro i hi ψ
      have h1 := hi (ψ * twistB i)
      have h2 : ((twistB i : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of (i, false)) =
          FreeGroup.of (i, false) * FreeGroup.of (i, true) := by
        change FreeGroup.lift _ (FreeGroup.of (i, false)) = _
        rw [FreeGroup.lift_apply_of, Function.update_self]
        rfl
      rw [gen_mul_apply, h2, map_mul, map_mul, map_mul] at h1
      exact (N.mul_mem_cancel_left (hi ψ)).mp h1
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Fin.ext (by simpa using hi)
      subst hi0
      exact fun ψ => ⟨h ψ, hB 0 h ψ⟩
    | succ k ih =>
      intro j hj
      let i : Fin g := ⟨k, by have := j.2; omega⟩
      have hij : (i : ℕ) + 1 = j := by simp [i, hj]
      have hne : i ≠ j := fun hcon => by rw [hcon] at hij; omega
      have hA : ∀ ψ : mcg g, f (gen ψ (j, false)) ∈ N := by
        intro ψ
        have h1 := (ih i rfl (ψ * twistC i j hij)).2
        have h2 : ((twistC i j hij : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of (i, true)) =
            (curveC i j)⁻¹ * FreeGroup.of (i, true) := by
          change FreeGroup.lift _ (FreeGroup.of (i, true)) = _
          rw [FreeGroup.lift_apply_of]
          simp [twistCFun, genB]
        have h3 := ih i rfl ψ
        rw [gen_mul_apply, h2] at h1
        simp only [curveC, genA, genB, map_mul, map_inv] at h1
        change (f (gen ψ (i, true)) * (f (gen ψ (i, false)))⁻¹ * (f (gen ψ (i, true)))⁻¹ *
          f (gen ψ (j, false)))⁻¹ * f (gen ψ (i, true)) ∈ N at h1
        have h4 := (N.mul_mem_cancel_right h3.2).mp h1
        have h5 := N.inv_mem_iff.mp h4
        exact (N.mul_mem_cancel_left (N.mul_mem (N.mul_mem h3.2 (N.inv_mem h3.1))
          (N.inv_mem h3.2))).mp h5
      exact fun ψ => ⟨hA ψ, hB j hA ψ⟩
  refine gen_induction (1 : mcg g) (p := fun x => f x ∈ N) (by simp [N.one_mem])
    (fun x y hx hy => by rw [map_mul]; exact N.mul_mem hx hy)
    (fun x hx => by rw [map_inv]; exact N.inv_mem hx) ?_ x
  rintro ⟨i, _ | _⟩
  · exact (key i i rfl 1).1
  · exact (key i i rfl 1).2

end Curves

theorem comm_group_aux {A : Type*} [CommGroup A] (a b c : A) :
    a * b * (c⁻¹ * a⁻¹) * (c * b⁻¹) = 1 := by
  calc _ = (a * a⁻¹) * (b * b⁻¹) * (c⁻¹ * c) := by ac_rfl
    _ = 1 := by simp

/-- Finite suprema of compact subgroups of a commutative topological group are compact. -/
theorem isCompact_finset_sup {A ι : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (K : ι → Subgroup A) (hK : ∀ i, IsCompact (K i : Set A)) (F : Finset ι) :
    IsCompact ((F.sup K : Subgroup A) : Set A) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F _ ih =>
    rw [Finset.sup_insert, Subgroup.mul_normal]
    exact (hK i).mul ih

/-- **The central directions span the centre.** -/
theorem centre_le_of_dense [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hL : LieFacts G) {ρ : Rep g G} (hab : AbelianTest ρ) {m : mcg g → ℕ} (hm : ∀ ψ, 0 < m ψ)
    {Z₀ : Submodule ℝ (Mat n)} (h0 : Z₀ ≤ centreAlg G)
    (h : ∀ ψ, ∀ X ∈ Lz (ρ.ev (curve ψ) ^ m ψ), orthProj (centreAlg G) X ∈ Z₀) : centreAlg G ≤ Z₀ := by
  classical
  have hcpt : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let q : G →* TopologicalAbelianization G := QuotientGroup.mk' _
  have hq : Continuous q := continuous_quotient_mk'
  have hq1 : ∀ k : G, q k = 1 ↔ k ∈ derGroup G := fun k => QuotientGroup.eq_one_iff k
  have hT2 : T2Space (TopologicalAbelianization G) := by
    have : IsClosed ((derGroup G : Subgroup G) : Set G) := Subgroup.isClosed_topologicalClosure _
    infer_instance
  -- the elements `exp Z` with `Z ∈ Z₀`
  let E₀ : Subgroup G :=
    { carrier := {e | ∃ Z ∈ Z₀, toMat e = NormedSpace.exp Z}
      one_mem' := ⟨0, Z₀.zero_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨Z, hZ, ha⟩ ⟨Z', hZ', hb⟩
        refine ⟨Z + Z', Z₀.add_mem hZ hZ', ?_⟩
        rw [toMat_mul, ha, hb, Matrix.exp_add_of_commute]
        exact centre_comm hL (h0 hZ) (h0 hZ').1
      inv_mem' := by
        rintro a ⟨Z, hZ, ha⟩
        exact ⟨-Z, Z₀.neg_mem hZ, exp_neg_eq ha⟩ }
  let rhom : SurfaceGroup g →* TopologicalAbelianization G := q.comp ρ.toSurfaceGroupHom
  let H : Subgroup (TopologicalAbelianization G) := rhom.range ⊔ E₀.map q
  -- the images of the cyclic closures
  let K : mcg g → Subgroup (TopologicalAbelianization G) := fun ψ =>
    (Subgroup.zpowers (ρ.ev (curve ψ))).topologicalClosure.map q
  have hK : ∀ ψ, IsCompact (K ψ : Set (TopologicalAbelianization G)) := fun ψ =>
    (Subgroup.isClosed_topologicalClosure _).isCompact.image hq
  have hKH : ∀ ψ, K ψ ≤ H := by
    rintro ψ _ ⟨c, hc, rfl⟩
    obtain ⟨a, ha, X, hX, hX'⟩ := exists_zpow_mul_exp hG (h := ρ.ev (curve ψ)) (c := c) hc
    have hXL := Lz_le_lieAlg hX
    let Z := orthProj (centreAlg G) X
    have hZ : Z ∈ Z₀ := h ψ X (Lz_le_Lz_pow (hm ψ) hX)
    obtain ⟨e, he⟩ := (hL.mem_iff Z).mp (h0 hZ).1 1
    rw [one_smul] at he
    obtain ⟨k, hk, hk'⟩ := exp_mem_derGroup hL (sub_centre_mem hL hXL)
    have h1 : a⁻¹ * c = e * k := by
      apply toMat_injective
      rw [hX', toMat_mul, he, hk', ← Matrix.exp_add_of_commute]
      · congr 1; simp only [Z]; abel
      · exact centre_comm hL (h0 hZ) (Submodule.sub_mem _ hXL (h0 hZ).1)
    have h2 : c = a * (e * k) := by rw [← h1, mul_inv_cancel_left]
    have h3 : q c = q a * q e := by
      rw [h2, map_mul, map_mul, (hq1 k).mpr hk, mul_one]
    change q c ∈ H
    rw [h3]
    obtain ⟨j, hj⟩ := ha
    refine Subgroup.mul_mem_sup ⟨curve ψ ^ j, ?_⟩ ⟨e, ⟨Z, hZ, he⟩, rfl⟩
    rw [map_zpow]
    change q (ρ.ev (curve ψ)) ^ j = q a
    rw [← hj]
    exact (map_zpow q _ _).symm
  -- finitely many of them contain the image of `ρ`
  have hcov : ∀ x, rhom x ∈ ⨆ F : Finset (mcg g), F.sup K := by
    refine map_mem_of_curves rhom _ fun ψ => ?_
    refine Subgroup.mem_iSup_of_mem {ψ} ?_
    rw [Finset.sup_singleton]
    exact ⟨ρ.ev (curve ψ), Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
  have hdir : Directed (· ≤ ·) fun F : Finset (mcg g) => F.sup K := fun F F' =>
    ⟨F ∪ F', Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
  choose F hF using fun s : Gen g =>
    (Subgroup.mem_iSup_of_directed hdir).mp (hcov (PresentedGroup.of s))
  let F' : Finset (mcg g) := Finset.univ.biUnion F
  have hrange : ∀ x, rhom x ∈ F'.sup K := by
    refine gen_induction (1 : mcg g) (p := fun x => rhom x ∈ F'.sup K) (by simp)
      (fun x y hx hy => by rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
      (fun x hx => by rw [map_inv]; exact Subgroup.inv_mem _ hx) fun s => ?_
    have h1 : (F s).sup K ≤ F'.sup K :=
      Finset.sup_mono (Finset.subset_biUnion_of_mem F (Finset.mem_univ s))
    exact h1 (hF s)
  have htop : ∀ a, a ∈ H := by
    intro a
    have h1 : IsClosed ((F'.sup K : Subgroup _) : Set (TopologicalAbelianization G)) :=
      (isCompact_finset_sup K hK F').isClosed
    have h2 : a ∈ closure (range rhom) := hab a
    have h3 : a ∈ F'.sup K := closure_minimal (by rintro _ ⟨x, rfl⟩; exact hrange x) h1 h2
    exact Finset.sup_le (fun ψ _ => hKH ψ) h3
  -- a line in the centre
  intro Z hZ
  choose e he using fun s : ℝ => (hL.mem_iff Z).mp hZ.1 s
  have h1 : ∀ s : ℝ, ∃ x : SurfaceGroup g, ∃ Z' ∈ Z₀, ∃ e' : G, toMat e' = NormedSpace.exp Z' ∧
      q (e s) = rhom x * q e' := by
    intro s
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨e', ⟨Z', hZ', he'⟩, rfl⟩, h2⟩ := Subgroup.mem_sup.mp (htop (q (e s)))
    exact ⟨x, Z', hZ', e', he', h2.symm⟩
  choose x Z' hZ' e' he' hqe using h1
  let P : AddSubgroup (Mat n) :=
    { carrier := {V | V ∈ centreAlg G ∧ ∃ k ∈ derGroup G, toMat k = NormedSpace.exp V}
      zero_mem' := ⟨Submodule.zero_mem _, 1, Subgroup.one_mem _, by simp⟩
      add_mem' := by
        rintro A B ⟨hA, a, ha, ha'⟩ ⟨hB, b, hb, hb'⟩
        refine ⟨Submodule.add_mem _ hA hB, a * b, Subgroup.mul_mem _ ha hb, ?_⟩
        rw [toMat_mul, ha', hb', Matrix.exp_add_of_commute]
        exact centre_comm hL hA hB.1
      neg_mem' := by
        rintro A ⟨hA, a, ha, ha'⟩
        exact ⟨Submodule.neg_mem _ hA, a⁻¹, Subgroup.inv_mem _ ha, exp_neg_eq ha'⟩ }
  have hPcl : IsClosed (P : Set (Mat n)) := by
    have h2 : IsClosed (matMonoid (derGroup G) : Set (Mat n)) :=
      isClosed_matMonoid (Subgroup.isClosed_topologicalClosure _)
    exact (Submodule.closed_of_finiteDimensional _).inter (h2.preimage continuous_exp_mat)
  have hPc : (P : Set (Mat n)).Countable := countable_of_no_line hPcl fun V hV => by
    have h3 : V ∈ centreAlg G := by simpa using (hV 1).1
    exact no_central_line hL h3 fun s => (hV s).2
  -- uncountably many parameters share the same element of the surface group
  have hSc : Countable (SurfaceGroup g) :=
    (PresentedGroup.mk_surjective ({relator g} : Set (FreeGroup (Gen g)))).countable
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ¬ {s : ℝ | x s = x₀}.Countable := by
    by_contra! hcon
    have h2 := Set.countable_iUnion hcon
    have h3 : (⋃ x₀, {s : ℝ | x s = x₀}) = univ := by ext s; simp
    rw [h3] at h2
    exact Cardinal.not_countable_real h2
  obtain ⟨s₀, hs₀⟩ : {s : ℝ | x s = x₀}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at hx₀
    exact hx₀ Set.countable_empty
  let f : ℝ → Mat n := fun s => (s - s₀) • Z - (Z' s - Z' s₀)
  have hfP : ∀ s, x s = x₀ → f s ∈ P := by
    intro s hs
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hZ)
      (h0 (Submodule.sub_mem _ (hZ' s) (hZ' s₀))), e s * (e s₀)⁻¹ * ((e' s) * (e' s₀)⁻¹)⁻¹, ?_, ?_⟩
    · rw [← hq1, map_mul, map_mul, map_inv, map_inv, map_mul, map_inv, hqe, hqe, hs, hs₀]
      simp only [_root_.mul_inv_rev, inv_inv]
      exact comm_group_aux _ _ _
    · have hc1 : ∀ A ∈ centreAlg G, ∀ B ∈ centreAlg G, Commute A B := fun A hA B hB =>
        centre_comm hL hA hB.1
      have hsZ : ∀ s : ℝ, s • Z ∈ centreAlg G := fun s => Submodule.smul_mem _ _ hZ
      have h4 : toMat (e s * (e s₀)⁻¹) = NormedSpace.exp ((s - s₀) • Z) := by
        rw [toMat_mul, exp_neg_eq (he s₀), he, ← neg_smul, ← exp_smul_add]; rfl
      have h5 : toMat ((e' s) * (e' s₀)⁻¹) = NormedSpace.exp (Z' s - Z' s₀) := by
        rw [toMat_mul, exp_neg_eq (he' s₀), he', sub_eq_add_neg, Matrix.exp_add_of_commute]
        exact hc1 _ (h0 (hZ' s)) _ (Submodule.neg_mem _ (h0 (hZ' s₀)))
      rw [toMat_mul, h4, exp_neg_eq h5]
      simp only [f]
      rw [sub_eq_add_neg ((s - s₀) • Z), Matrix.exp_add_of_commute]
      exact hc1 _ (hsZ _) _ (Submodule.neg_mem _ (h0 (Submodule.sub_mem _ (hZ' s) (hZ' s₀))))
  have hninj : ¬ InjOn f {s : ℝ | x s = x₀} := fun hinj =>
    hx₀ (Set.MapsTo.countable_of_injOn hfP hinj hPc)
  obtain ⟨s, hs, s', hs', hss, hne⟩ : ∃ s, x s = x₀ ∧ ∃ s', x s' = x₀ ∧ f s = f s' ∧ s ≠ s' := by
    by_contra! hcon
    exact hninj fun s hs s' hs' hss => hcon s hs s' hs' hss
  have h6 : (s - s') • Z = Z' s - Z' s' := by
    have h7 : (s - s') • Z = f s - f s' + (Z' s - Z' s') := by
      simp only [f, sub_smul]; abel
    rw [h7, hss, sub_self, zero_add]
  have h8 : Z = (s - s')⁻¹ • (Z' s - Z' s') := by
    rw [← h6, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  rw [h8]
  exact Z₀.smul_mem _ (Z₀.sub_mem (hZ' s) (hZ' s'))

end GoldmanDenseOrbits.Positive
