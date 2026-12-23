-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.Ideals
public import GoldmanDenseOrbits.Main.Volume

/-!
# Orthogonal projections to fixed Lie spaces

* `orthProj_eq`: the defining property determines the projection. `ip_orthProj`: it is symmetric.
* `Ad_orthProj`: projections to stable subspaces commute with the adjoint action.
* `exists_frame`, `orthProj_frame`: orthonormal frames.
* `tendsto_orthProj_fixAlg`: the projection to the fixed Lie space is continuous on regular elements.
* `exists_mean`: `X = P X + (Ad h Z - Z)` for the projection `P` to the fixed Lie space of `h`.
* `sum_orthProj`: the decomposition into the centre and the simple ideals.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GoldmanDenseOrbits.MaximalAlgebra

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem ip_sub_right (X Y Z : Mat n) : ip X (Y - Z) = ip X Y - ip X Z := map_sub (ipForm n X) Y Z

theorem ip_neg_right (X Y : Mat n) : ip X (-Y) = -ip X Y := map_neg (ipForm n X) Y

theorem ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat n) (Y : Mat n) :
    ip (∑ i ∈ s, f i) Y = ∑ i ∈ s, ip (f i) Y := by
  rw [← ipForm_apply, map_sum, LinearMap.sum_apply]; rfl

theorem ip_sum_right {ι : Type*} (s : Finset ι) (f : ι → Mat n) (X : Mat n) :
    ip X (∑ i ∈ s, f i) = ∑ i ∈ s, ip X (f i) := by
  rw [← ipForm_apply, map_sum]; rfl

/-- The inner product in real coordinates. -/
theorem ip_eq_sum (X Y : Mat n) :
    ip X Y = ∑ i, ∑ j, ((X i j).re * (Y i j).re + (X i j).im * (Y i j).im) := by
  simp only [ip, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem tendsto_entry {ι : Type*} {l : Filter ι} {f : ι → Mat n} {X : Mat n} (hf : Tendsto f l (𝓝 X))
    (i j : Fin n) : Tendsto (fun m => f m i j) l (𝓝 (X i j)) :=
  ((continuous_id.matrix_elem i j).tendsto X).comp hf

theorem tendsto_ip {ι : Type*} {l : Filter ι} {f f' : ι → Mat n} {X Y : Mat n}
    (hf : Tendsto f l (𝓝 X)) (hf' : Tendsto f' l (𝓝 Y)) :
    Tendsto (fun i => ip (f i) (f' i)) l (𝓝 (ip X Y)) := by
  simp_rw [ip_eq_sum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have h1 := tendsto_entry hf i j
  have h2 := tendsto_entry hf' i j
  exact (((Complex.continuous_re.tendsto _).comp h1).mul ((Complex.continuous_re.tendsto _).comp h2)).add
    (((Complex.continuous_im.tendsto _).comp h1).mul ((Complex.continuous_im.tendsto _).comp h2))

theorem continuous_ip_self : Continuous fun X : Mat n => ip X X :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_ip tendsto_id tendsto_id

/-! ### Projections -/

/-- A vector of `K` orthogonal to `K` is zero. -/
theorem eq_zero_of_orth {K : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ K)
    (h : ∀ Y ∈ K, ip X Y = 0) : X = 0 := ip_self_eq_zero.mp (h X hX)

/-- The defining property determines the projection. -/
theorem orthProj_eq {K : Submodule ℝ (Mat n)} {X P : Mat n} (hP : P ∈ K)
    (h : ∀ Y ∈ K, ip (X - P) Y = 0) : orthProj K X = P := by
  refine sub_eq_zero.mp (eq_zero_of_orth (K.sub_mem (orthProj_mem K X) hP) fun Y hY => ?_)
  have h1 := ip_sub_orthProj K X hY
  have h2 := h Y hY
  rw [ip_sub_left] at h1 h2 ⊢
  linarith

theorem orthProj_of_mem {K : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ K) : orthProj K X = X :=
  orthProj_eq hX fun Y _ => by simp

theorem orthProj_of_orth {K : Submodule ℝ (Mat n)} {X : Mat n} (hX : ∀ Y ∈ K, ip X Y = 0) :
    orthProj K X = 0 :=
  orthProj_eq K.zero_mem fun Y hY => by rw [sub_zero]; exact hX Y hY

/-- Pairing with a vector of `K` does not see the projection. -/
theorem ip_orthProj_left {K : Submodule ℝ (Mat n)} (X : Mat n) {Y : Mat n} (hY : Y ∈ K) :
    ip (orthProj K X) Y = ip X Y := by
  have h1 := ip_sub_orthProj K X hY
  rw [ip_sub_left] at h1
  linarith

theorem ip_orthProj_right {K : Submodule ℝ (Mat n)} (X : Mat n) {Y : Mat n} (hY : Y ∈ K) :
    ip Y (orthProj K X) = ip Y X := by
  rw [ip_comm, ip_orthProj_left X hY, ip_comm]

/-- The projection is symmetric. -/
theorem ip_orthProj (K : Submodule ℝ (Mat n)) (X Y : Mat n) :
    ip (orthProj K X) Y = ip X (orthProj K Y) := by
  rw [← ip_orthProj_right Y (orthProj_mem K X), ip_orthProj_left X (orthProj_mem K Y)]

/-- The projection to a stable subspace commutes with the adjoint action. -/
theorem Ad_orthProj {K : Submodule ℝ (Mat n)} (hK : ∀ h : G, ∀ X ∈ K, Ad h X ∈ K) (h : G) (X : Mat n) :
    orthProj K (Ad h X) = Ad h (orthProj K X) := by
  refine orthProj_eq (hK h _ (orthProj_mem K X)) fun Y hY => ?_
  rw [← map_sub, ip_Ad_left]
  exact ip_sub_orthProj K X (hK _ Y hY)

/-! ### The fixed Lie space -/

theorem mem_fixAlg {h : G} {X : Mat n} : X ∈ fixAlg h ↔ X ∈ lieAlg G ∧ Ad h X = X := by
  simp [fixAlg, sub_eq_zero]

theorem Ad_inv_of_fix {h : G} {X : Mat n} (hX : Ad h X = X) : Ad h⁻¹ X = X := by
  conv_lhs => rw [← hX]
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

/-- The projection to the fixed Lie space maps stable subspaces of the Lie algebra to themselves. -/
theorem orthProj_fixAlg_mem {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) (hK : ∀ h : G, ∀ X ∈ lieAlg G,
    Ad h X ∈ lieAlg G) (h : G) {X : Mat n} (hX : X ∈ W) : orthProj (fixAlg h) X ∈ W := by
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_add_orthIn hW.1 (mem_fixAlg.mp (orthProj_mem (fixAlg h) X)).1
  have hfix := (mem_fixAlg.mp (orthProj_mem (fixAlg h) X)).2
  rw [hAB, map_add] at hfix
  have h1 : Ad h B - B = 0 := by
    have e : Ad h B - B = A - Ad h A := by rw [sub_eq_sub_iff_add_eq_add, add_comm, hfix]
    refine orthIn_inf (K := lieAlg G) (W := W) ?_ (e ▸ W.sub_mem hA (hW.2 h A hA))
    exact Submodule.sub_mem _ (Ad_mem_orthIn hK hW.2 h B hB) hB
  have hBf : B ∈ fixAlg h := mem_fixAlg.mpr ⟨hB.1, sub_eq_zero.mp h1⟩
  have h2 := ip_orthProj_left X hBf
  rw [hAB, ip_add_left, ip_comm A, hB.2 A hA, zero_add, ip_comm X, hB.2 X hX] at h2
  rw [hAB, ip_self_eq_zero.mp h2, add_zero]
  exact hA

/-- The ergodic decomposition: every vector of the Lie algebra is its projection to the fixed Lie space
plus a coboundary. -/
theorem exists_mean (hK : ∀ h : G, ∀ X ∈ lieAlg G, Ad h X ∈ lieAlg G) (h : G) {X : Mat n}
    (hX : X ∈ lieAlg G) : ∃ Z, X = orthProj (fixAlg h) X + (Ad h Z - Z) := by
  let R : Submodule ℝ (Mat n) := (lieAlg G).map (Ad h - 1)
  have hR : R ≤ lieAlg G := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact Submodule.sub_mem _ (hK h Z hZ) hZ
  obtain ⟨_, ⟨Z, hZ, rfl⟩, B, hB, hXB⟩ := exists_add_orthIn hR hX
  have hBf : B ∈ fixAlg h := by
    refine mem_fixAlg.mpr ⟨hB.1, ?_⟩
    have h1 : Ad h⁻¹ B - B = 0 := by
      refine eq_zero_of_orth (Submodule.sub_mem _ (hK _ B hB.1) hB.1) fun Y hY => ?_
      have h2 := hB.2 _ ⟨Y, hY, rfl⟩
      rw [ip_sub_left, ip_Ad_left, inv_inv]
      rw [LinearMap.sub_apply, Module.End.one_apply, ip_sub_right] at h2
      exact h2
    have h2 := Ad_inv_of_fix (sub_eq_zero.mp h1)
    rwa [inv_inv] at h2
  have hP : orthProj (fixAlg h) X = B := by
    refine orthProj_eq hBf fun Y hY => ?_
    rw [hXB, add_sub_cancel_right, LinearMap.sub_apply, Module.End.one_apply, ip_sub_left, ip_Ad_left,
      Ad_inv_of_fix (mem_fixAlg.mp hY).2, sub_self]
  exact ⟨Z, by rw [hP]; conv_lhs => rw [hXB, add_comm]
               rfl⟩

/-! ### Frames -/

/-- `Y` is an orthonormal family. -/
def IsOrtho {r : ℕ} (Y : Fin r → Mat n) : Prop := ∀ i j, ip (Y i) (Y j) = if i = j then 1 else 0

/-- Every subspace has an orthonormal basis. -/
theorem exists_frame (K : Submodule ℝ (Mat n)) {r : ℕ} (hr : Module.finrank ℝ K = r) :
    ∃ Y : Fin r → Mat n, (∀ i, Y i ∈ K) ∧ IsOrtho Y := by
  subst hr
  let core : InnerProductSpace.Core ℝ K :=
    { inner := fun x y => ip x.1 y.1
      conj_inner_symm := fun x y => ip_comm _ _
      re_inner_nonneg := fun x => ip_self_nonneg x.1
      add_left := fun x y z => ip_add_left _ _ _
      smul_left := fun x y r => ip_smul_left _ _ _
      definite := fun x h => Subtype.ext (ip_self_eq_zero.mp h) }
  let : NormedAddCommGroup K := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ K := InnerProductSpace.ofCore core.toCore
  let b := stdOrthonormalBasis ℝ K
  refine ⟨fun i => (b i).1, fun i => (b i).2, fun i j => ?_⟩
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-- The projection in an orthonormal basis. -/
theorem orthProj_frame {K : Submodule ℝ (Mat n)} {r : ℕ} (hr : Module.finrank ℝ K = r)
    {Y : Fin r → Mat n} (hYK : ∀ i, Y i ∈ K) (hY : IsOrtho Y) (X : Mat n) :
    orthProj K X = ∑ i, ip X (Y i) • Y i := by
  have hind : LinearIndependent ℝ Y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ip (∑ j, c j • Y j) (Y i) = 0 := by rw [hc, ip_zero_left]
    simpa [ip_sum_left, ip_smul_left, hY _ _] using h1
  have hspan : Submodule.span ℝ (range Y) = K := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hYK i
    · rw [finrank_span_eq_card hind, hr, Fintype.card_fin]
  refine orthProj_eq (K.sum_mem fun i _ => K.smul_mem _ (hYK i)) fun Z hZ => ?_
  rw [← hspan] at hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨i, rfl⟩ := hZ
    simp [ip_sub_left, ip_sum_left, ip_smul_left, hY _ _]
  | zero => exact ip_zero_right _
  | add A B _ _ hA hB => rw [ip_add_right, hA, hB, add_zero]
  | smul c A _ hA => rw [ip_smul_right, hA, mul_zero]

/-- The unit sphere of matrices is compact. -/
theorem isCompact_unit : IsCompact {X : Mat n | ip X X = 1} := by
  have h2 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have h3 : IsClosed {X : Mat n | ip X X = 1} :=
    isClosed_eq continuous_ip_self continuous_const
  refine h2.of_isClosed_subset h3 fun X hX => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  intro i j
  have h4 : ∑ i, ∑ j, ‖X i j‖ ^ 2 = 1 := (ip_self_eq X).symm.trans hX
  have h5 : ‖X i j‖ ^ 2 ≤ ∑ j, ‖X i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖X i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
  have h6 : ∑ j, ‖X i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (X i j)]

theorem isClosed_lieAlg : IsClosed (lieAlg G : Set (Mat n)) := Submodule.closed_of_finiteDimensional _

/-- On regular elements the projection to the fixed Lie space is continuous. -/
theorem tendsto_orthProj_fixAlg {ι : Type*} (l : Ultrafilter ι) {h : ι → G} {k : G}
    (hh : Tendsto h l (𝓝 k)) (hreg : ∀ i, IsRegularElt (h i)) (hk : IsRegularElt k)
    {f f' : ι → Mat n} {X Y : Mat n} (hf : Tendsto f l (𝓝 X)) (hf' : Tendsto f' l (𝓝 Y)) :
    Tendsto (fun i => ip (orthProj (fixAlg (h i)) (f i)) (f' i)) l
      (𝓝 (ip (orthProj (fixAlg k) X) Y)) := by
  have hr : ∀ i, Module.finrank ℝ (fixAlg (h i)) = Module.finrank ℝ (fixAlg k) := fun i =>
    le_antisymm (hreg i k) (hk (h i))
  choose Z hZK hZ using fun i => exists_frame (fixAlg (h i)) (hr i)
  have hlim : ∀ j, ∃ A : Mat n, Tendsto (fun i => Z i j) l (𝓝 A) := by
    intro j
    have h1 : ∀ i, ip (Z i j) (Z i j) = 1 := fun i => by simpa using hZ i j j
    obtain ⟨A, -, hA⟩ := isCompact_unit.ultrafilter_le_nhds (l.map fun i => Z i j)
      (tendsto_principal.mpr (Eventually.of_forall h1))
    exact ⟨A, hA⟩
  choose A hA using hlim
  have hAK : ∀ j, A j ∈ fixAlg k := by
    intro j
    refine mem_fixAlg.mpr ⟨isClosed_lieAlg.mem_of_tendsto (hA j)
      (Eventually.of_forall fun i => (mem_fixAlg.mp (hZK i j)).1), ?_⟩
    have h1 : Tendsto (fun i => Ad (h i) (Z i j)) l (𝓝 (Ad k (A j))) := by
      have h2 := (continuous_toMat.tendsto k).comp hh
      exact (h2.mul (hA j)).mul ((continuous_star.tendsto _).comp h2)
    refine tendsto_nhds_unique h1 ((hA j).congr fun i => ?_)
    exact (mem_fixAlg.mp (hZK i j)).2.symm
  have hAo : IsOrtho A := fun i j =>
    tendsto_nhds_unique (tendsto_ip (hA i) (hA j)) (tendsto_const_nhds.congr fun m => (hZ m i j).symm)
  rw [orthProj_frame rfl hAK hAo]
  simp_rw [orthProj_frame (hr _) (hZK _) (hZ _), ip_sum_left, ip_smul_left]
  exact tendsto_finsetSum _ fun j _ => (tendsto_ip hf (hA j)).mul (tendsto_ip (hA j) hf')

/-! ### The decomposition of the Lie algebra -/

/-- Every vector is the sum of its projections to the centre and to the simple ideals. -/
theorem sum_orthProj (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) :
    X = orthProj (centreAlg G) X + ∑ W ∈ hL.finite.toFinset, orthProj W X := by
  classical
  have hs : ∀ W ∈ hL.finite.toFinset, IsSimpleIdeal G W := fun W hW => by simpa using hW
  refine sub_eq_zero.mp (eq_zero_of_orth (K := lieAlg G) ?_ ?_)
  · refine Submodule.sub_mem _ hX (Submodule.add_mem _ (orthProj_mem (centreAlg G) X).1 ?_)
    exact Submodule.sum_mem _ fun W hW => (hs W hW).1.1 (orthProj_mem W X)
  · set D := X - (orthProj (centreAlg G) X + ∑ W ∈ hL.finite.toFinset, orthProj W X) with hD
    have h1 : centreAlg G ⊔ sSup {W | IsSimpleIdeal G W} ≤ LinearMap.ker (ipForm n D) := by
      refine sup_le (fun Y hY => ?_) (sSup_le fun W hW Y hY => ?_)
      · rw [LinearMap.mem_ker, ipForm_apply, hD, ip_sub_left, ip_add_left, ip_orthProj_left X hY,
          ip_sum_left, Finset.sum_eq_zero, add_zero, sub_self]
        exact fun W hW => hL.orth_centre W (hs W hW) _ (orthProj_mem W X) Y hY
      · have hW' : W ∈ hL.finite.toFinset := by simpa using hW
        rw [LinearMap.mem_ker, ipForm_apply, hD, ip_sub_left, ip_add_left, ip_sum_left,
          Finset.sum_eq_single_of_mem W hW', ip_orthProj_left X hY, ip_comm,
          ip_comm (orthProj (centreAlg G) X),
          hL.orth_centre W hW Y hY _ (orthProj_mem _ X), zero_add, ip_comm, sub_self]
        exact fun W' h' hne => hL.orth W' W (hs W' h') hW hne _ (orthProj_mem W' X) Y hY
    rw [hL.sup] at h1
    exact fun Y hY => h1 hY

end GoldmanDenseOrbits.MaximalAlgebra
