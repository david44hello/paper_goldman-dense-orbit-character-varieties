-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.LieProj
public import GoldmanDenseOrbits.Average.Positive.Torus

/-!
# Limits along an ultrafilter of cyclic Lie algebras and of fixed algebras

* If the Lie algebras of the cyclic closures of `H t` are cut out by the invariant tensors of bounded
  degree, every vector of the Lie algebra at the limit is a limit of vectors of these Lie algebras.
* At a regular limit the projection to the fixed algebra is continuous.
-/

@[expose] public noncomputable section

open Set hiding diagonal
open Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem hatc_diag (c : ℂ) {A : Mat n} (hA : ∀ i j, i ≠ j → A i j = 0) (i j : Hx n) (hij : i ≠ j) :
    hatc c A i j = 0 := by
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp only [hatc]
  · exact hA i j fun h => hij (by rw [h])
  · rw [hA i j fun h => hij (by rw [h]), star_zero]
  · exact absurd rfl hij

theorem tp_diag (N : ℕ) {A : Mat n} (hA : ∀ i j, i ≠ j → A i j = 0) (f g : Fin N → Hx n)
    (hfg : f ≠ g) : tp N A f g = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hfg
  exact Finset.prod_eq_zero (Finset.mem_univ k) (hatc_diag 1 hA _ _ hk)

theorem dtp_diag (N : ℕ) {A : Mat n} (hA : ∀ i j, i ≠ j → A i j = 0) (f g : Fin N → Hx n)
    (hfg : f ≠ g) : dtp N A f g = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hfg
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne l k with rfl | hl
  · rw [hatc_diag 0 hA _ _ hk, smul_zero]
  · have h1 : ∏ l' ∈ Finset.univ.erase l, (1 : Matrix (Hx n) (Hx n) ℂ) (f l') (g l') = 0 :=
      Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hl.symm, Finset.mem_univ k⟩)
        (Matrix.one_apply_ne hk)
    rw [h1, zero_smul]

theorem mulVec_of_diag {κ : Type*} [Fintype κ] {M : Matrix κ κ ℂ} (hM : ∀ f g, f ≠ g → M f g = 0)
    (y : κ → ℂ) (f : κ) : (M *ᵥ y) f = M f f * y f := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_single f (fun g _ hg => by rw [hM f g hg.symm, zero_mul]) (by simp)

/-- **Lower semicontinuity of the cyclic Lie algebras** under a uniform bound of the degrees. -/
theorem exists_tendsto_Lz {T : Type*} {𝒰 : Ultrafilter T} {H : T → G} {H₀ : G}
    (hH : Tendsto H 𝒰 (𝓝 H₀)) {N₀ : ℕ}
    (hN : ∀ᶠ t in 𝒰, ∀ X : Mat n, Xᴴ = -X →
      (∀ N ≤ N₀, ∀ w, tp N (toMat (H t)) *ᵥ w = w → dtp N X *ᵥ w = 0) → X ∈ Lz (H t))
    {X₀ : Mat n} (hX₀ : X₀ ∈ Lz H₀) :
    ∃ X : T → Mat n, (∀ᶠ t in 𝒰, X t ∈ Lz (H t)) ∧ Tendsto X 𝒰 (𝓝 X₀) := by
  classical
  choose k d hk hd using fun t => exists_frame_unitary (H t)
  obtain ⟨k₀, hk₀U, hklim⟩ := exists_tendsto_of_mem_compact 𝒰 (isCompact_unitary (n := n))
    (Eventually.of_forall hk)
  have hu1 : ∀ {A : Mat n}, A ∈ Matrix.unitaryGroup (Fin n) ℂ → A * Aᴴ = 1 := fun h =>
    Matrix.mem_unitaryGroup_iff.mp h
  have hu2 : ∀ {A : Mat n}, A ∈ Matrix.unitaryGroup (Fin n) ℂ → Aᴴ * A = 1 := fun h =>
    Matrix.mem_unitaryGroup_iff'.mp h
  have hHlim : Tendsto (fun t => toMat (H t)) 𝒰 (𝓝 (toMat H₀)) := (continuous_toMat.tendsto _).comp hH
  -- the diagonal forms
  let D : T → Mat n := fun t => (k t)ᴴ * toMat (H t) * k t
  let D₀ : Mat n := k₀ᴴ * toMat H₀ * k₀
  have hDlim : Tendsto D 𝒰 (𝓝 D₀) := (hklim.star.mul hHlim).mul hklim
  have hDdiag : ∀ t i j, i ≠ j → D t i j = 0 := fun t i j hij => by
    simp only [D]; rw [hd t, diagonal_apply_ne _ hij]
  have hD₀diag : ∀ i j, i ≠ j → D₀ i j = 0 := by
    intro i j hij
    have h1 : Tendsto (fun t => D t i j) 𝒰 (𝓝 (D₀ i j)) :=
      ((continuous_id.matrix_elem i j).tendsto D₀).comp hDlim
    simp only [hDdiag _ i j hij] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  let M₀ : Mat n := k₀ᴴ * X₀ * k₀
  have hM₀diag : ∀ i j, i ≠ j → M₀ i j = 0 := by
    intro i j hij
    have hd₀ : k₀ᴴ * toMat H₀ * k₀ = diagonal fun i => D₀ i i := by
      ext a b
      rcases eq_or_ne a b with rfl | hab
      · simp [D₀]
      · rw [diagonal_apply_ne _ hab]; exact hD₀diag a b hab
    have h1 := (((HD.exp X₀).const_mul k₀ᴴ).mul_const k₀) i j
    have h2 : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 0 := hasDerivAt_const _ _
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    obtain ⟨c, hc, hc'⟩ := hX₀ s
    obtain ⟨e, he⟩ := diagonal_of_mem_closure hc (hu1 hk₀U) (hu2 hk₀U) hd₀
    change (k₀ᴴ * NormedSpace.exp (s • X₀) * k₀) i j = 0
    rw [← hc', he, diagonal_apply_ne _ hij]
  have hM₀skew : M₀ᴴ = -M₀ := by
    simp only [M₀, conjTranspose_mul, conjTranspose_conjTranspose, skew_of_mem_Lz hX₀]
    simp [Matrix.mul_assoc]
  have hX₀eq : k₀ * M₀ * k₀ᴴ = X₀ := by
    calc _ = (k₀ * k₀ᴴ) * X₀ * (k₀ * k₀ᴴ) := by simp only [M₀, Matrix.mul_assoc]
      _ = X₀ := by rw [hu1 hk₀U]; simp
  have hH₀eq : k₀ * D₀ * k₀ᴴ = toMat H₀ := by
    calc _ = (k₀ * k₀ᴴ) * toMat H₀ * (k₀ * k₀ᴴ) := by simp only [D₀, Matrix.mul_assoc]
      _ = _ := by rw [hu1 hk₀U]; simp
  -- resonances at the limit
  have hres : ∀ N (f : Fin N → Hx n), dtp N M₀ f f ≠ 0 → tp N D₀ f f ≠ 1 := by
    intro N f hf h1
    apply hf
    have hinv : tp N k₀ᴴ * tp N k₀ = 1 := by rw [← tp_mul, hu2 hk₀U, tp_one]
    let w := tp N k₀ *ᵥ (Pi.single f 1 : (Fin N → Hx n) → ℂ)
    have hsingle : tp N D₀ *ᵥ (Pi.single f 1 : (Fin N → Hx n) → ℂ) = Pi.single f 1 := by
      ext g
      rw [mulVec_of_diag (tp_diag N hD₀diag)]
      rcases eq_or_ne g f with rfl | hg
      · rw [h1, one_mul]
      · simp [hg]
    have hw : tp N (toMat H₀) *ᵥ w = w := by
      rw [← hH₀eq, tp_mul, tp_mul]
      simp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.mul_one, ← Matrix.mulVec_mulVec, hsingle]
    have h2 := dtp_mulVec_eq_zero hX₀ hw
    rw [← hX₀eq, dtp_conj N (hu1 hk₀U)] at h2
    simp only [w] at h2
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv, Matrix.mul_one] at h2
    have h3 := congrArg (fun v => tp N k₀ᴴ *ᵥ v) h2
    simp only [Matrix.mulVec_zero] at h3
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul] at h3
    have h4 := congrFun h3 f
    rw [mulVec_of_diag (dtp_diag N hM₀diag)] at h4
    simpa using h4
  have hev : ∀ᶠ t in 𝒰, ∀ N ∈ Iic N₀, ∀ f : Fin N → Hx n, dtp N M₀ f f ≠ 0 → tp N (D t) f f ≠ 1 := by
    rw [eventually_all_finite (finite_Iic N₀)]
    intro N _
    rw [eventually_all]
    intro f
    by_cases hf : dtp N M₀ f f = 0
    · exact Eventually.of_forall fun t h => absurd hf h
    · have h1 : Tendsto (fun t => tp N (D t) f f) 𝒰 (𝓝 (tp N D₀ f f)) :=
        ((((continuous_tp N).matrix_elem f f)).tendsto D₀).comp hDlim
      filter_upwards [h1.eventually_ne (hres N f hf)] with t ht _ using ht
  refine ⟨fun t => k t * M₀ * (k t)ᴴ, ?_, ?_⟩
  · filter_upwards [hev, hN] with t ht hNt
    refine hNt _ ?_ fun N hNle w hw => ?_
    · simp only [conjTranspose_mul, conjTranspose_conjTranspose, hM₀skew]
      simp [Matrix.mul_assoc]
    · have hinv : tp N (k t)ᴴ * tp N (k t) = 1 := by rw [← tp_mul, hu2 (hk t), tp_one]
      have hinv' : tp N (k t) * tp N (k t)ᴴ = 1 := by rw [← tp_mul, hu1 (hk t), tp_one]
      let y := tp N (k t)ᴴ *ᵥ w
      have hy : tp N (D t) *ᵥ y = y := by
        simp only [D, y, tp_mul]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv', Matrix.mul_one, ← Matrix.mulVec_mulVec, hw]
      have hzero : dtp N M₀ *ᵥ y = 0 := by
        ext f
        rw [mulVec_of_diag (dtp_diag N hM₀diag)]
        by_cases hf : dtp N M₀ f f = 0
        · rw [hf, zero_mul]; rfl
        · have h1 := congrFun hy f
          rw [mulVec_of_diag (tp_diag N (hDdiag t))] at h1
          have h2 : (tp N (D t) f f - 1) * y f = 0 := by rw [sub_mul, h1, one_mul, sub_self]
          have h3 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (ht N hNle f hf))
          rw [h3, mul_zero]; rfl
      rw [dtp_conj N (hu1 (hk t)), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change tp N (k t) *ᵥ (dtp N M₀ *ᵥ y) = 0
      rw [hzero, Matrix.mulVec_zero]
  · have h1 := (hklim.mul (tendsto_const_nhds (x := M₀))).mul hklim.star
    rw [Matrix.star_eq_conjTranspose, hX₀eq] at h1
    exact h1

/-! ### The projection to the fixed algebra -/

/-- Matrices of bounded length form a compact set. -/
theorem isCompact_ip_le (C : ℝ) : IsCompact {X : Mat n | ip X X ≤ C} := by
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) (Real.sqrt C)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (X := Mat n) h1 ?_ fun X hX => ?_
  · exact isClosed_le (continuous_ip.comp (continuous_id.prodMk continuous_id)) continuous_const
  · intro i _ j _
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ hX)
    rw [ip_self_eq]
    exact (Finset.single_le_sum (f := fun j => ‖X i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i))

theorem ip_orthProj_self_le (W : Submodule ℝ (Mat n)) (X : Mat n) :
    ip (orthProj W X) (orthProj W X) ≤ ip X X := by
  have h1 : ip X X = ip (orthProj W X) (orthProj W X) + ip (X - orthProj W X) (X - orthProj W X) := by
    have h2 := ip_orthProj X (orthProj_mem W X)
    have h3 := ip_comm X (orthProj W X)
    rw [ip_sub_left, ip_sub_right, ip_sub_right]
    linarith
  linarith [ip_self_nonneg (X - orthProj W X)]

/-- **Continuity of the projection to the fixed algebra at a regular element.** -/
theorem tendsto_orthProj_fixAlg {T : Type*} {𝒰 : Ultrafilter T} {h : T → G} {h₀ : G}
    (hh : Tendsto h 𝒰 (𝓝 h₀)) (hreg : IsRegularElt h₀) {u : T → Mat n} {u₀ : Mat n}
    (hu : Tendsto u 𝒰 (𝓝 u₀)) :
    Tendsto (fun t => orthProj (fixAlg (h t)) (u t)) 𝒰 (𝓝 (orthProj (fixAlg h₀) u₀)) := by
  -- the limit of the fixed algebras is the fixed algebra of the limit
  have hle : limSub 𝒰 (fun t => fixAlg (h t)) ≤ fixAlg h₀ := by
    rintro X ⟨f, hf, hf'⟩
    refine mem_fixAlg.mpr ⟨?_, ?_⟩
    · refine (Submodule.closed_of_finiteDimensional (lieAlg G)).mem_of_tendsto hf' ?_
      filter_upwards [hf] with t ht using (mem_fixAlg.mp ht).1
    · refine tendsto_nhds_unique ((tendsto_Ad hh hf').congr' ?_) hf'
      filter_upwards [hf] with t ht using (mem_fixAlg.mp ht).2
  have heq : limSub 𝒰 (fun t => fixAlg (h t)) = fixAlg h₀ :=
    Submodule.eq_of_le_of_finrank_le hle
      (le_finrank_limSub 𝒰 _ _ (Eventually.of_forall fun t => hreg (h t)))
  -- a limit of the projections
  have hbound : ∀ᶠ t in 𝒰, orthProj (fixAlg (h t)) (u t) ∈ {X : Mat n | ip X X ≤ ip u₀ u₀ + 1} := by
    have h1 := (tendsto_ip hu hu).eventually (gt_mem_nhds (lt_add_one (ip u₀ u₀)))
    filter_upwards [h1] with t ht
    exact (ip_orthProj_self_le _ _).trans ht.le
  obtain ⟨P, -, hP⟩ := exists_tendsto_of_mem_compact 𝒰 (isCompact_ip_le _) hbound
  have hPeq : orthProj (fixAlg h₀) u₀ = P := by
    refine orthProj_unique (hle ⟨_, Eventually.of_forall fun t => orthProj_mem _ _, hP⟩) fun Y hY => ?_
    rw [← heq] at hY
    obtain ⟨f, hf, hf'⟩ := hY
    refine tendsto_nhds_unique (tendsto_ip (hu.sub hP) hf') ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf] with t ht
    exact (ip_sub_orthProj _ _ ht).symm
  rw [hPeq]
  exact hP

end GoldmanDenseOrbits.Positive
