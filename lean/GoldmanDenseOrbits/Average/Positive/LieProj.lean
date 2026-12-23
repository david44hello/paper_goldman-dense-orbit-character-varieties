-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Cocycle

/-!
# Projections to the centre and to the simple ideals

Orthogonal projections to stable subspaces commute with the adjoint action, so they map cocycles to
cocycles. Every element of the Lie algebra is the sum of its projections to the centre and to the simple
ideals.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The inner product -/

theorem ip_add_right (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := map_add (ipForm n X) Y Z

theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y := map_smul (ipForm n X) r Y

theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by
  rw [ip_comm, ip_comm X, ip_comm Y]; exact map_sub (ipForm n Z) X Y

theorem ip_sub_right (X Y Z : Mat n) : ip X (Y - Z) = ip X Y - ip X Z := map_sub (ipForm n X) Y Z

theorem ip_neg_left (X Y : Mat n) : ip (-X) Y = -ip X Y := by
  rw [ip_comm, ip_comm X]; exact map_neg (ipForm n Y) X

@[simp] theorem ip_zero_left (Y : Mat n) : ip 0 Y = 0 := by simp [ip]

@[simp] theorem ip_zero_right (X : Mat n) : ip X 0 = 0 := by simp [ip]

theorem ip_sum_left {ι : Type*} (s : Finset ι) (f : ι → Mat n) (Y : Mat n) :
    ip (∑ i ∈ s, f i) Y = ∑ i ∈ s, ip (f i) Y := by
  rw [ip_comm]; simp only [ip_comm _ Y]; exact map_sum (ipForm n Y) f s

theorem continuous_ip : Continuous fun p : Mat n × Mat n => ip p.1 p.2 := by
  unfold ip
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    (continuous_fst.matrix_mul continuous_snd.star))

theorem tendsto_ip {T : Type*} {l : Filter T} {X Y : T → Mat n} {X₀ Y₀ : Mat n}
    (hX : Tendsto X l (𝓝 X₀)) (hY : Tendsto Y l (𝓝 Y₀)) :
    Tendsto (fun t => ip (X t) (Y t)) l (𝓝 (ip X₀ Y₀)) := by
  have h : Tendsto (fun t => (Matrix.trace (X t * star (Y t))).re) l
      (𝓝 (Matrix.trace (X₀ * star Y₀)).re) := by
    have h1 : Continuous fun A : Mat n => (Matrix.trace A).re :=
      Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
    exact (h1.tendsto _).comp (hX.mul hY.star)
  exact h

/-- The orthogonal projection is characterized by its defining property. -/
theorem orthProj_unique {W : Submodule ℝ (Mat n)} {X P : Mat n} (hP : P ∈ W)
    (h : ∀ Y ∈ W, ip (X - P) Y = 0) : orthProj W X = P := by
  have h1 : orthProj W X - P ∈ W := W.sub_mem (orthProj_mem W X) hP
  have h2 : ip (orthProj W X - P) (orthProj W X - P) = 0 := by
    have h3 : orthProj W X - P = (X - P) - (X - orthProj W X) := by abel
    conv_lhs => rw [h3]
    rw [ip_sub_left, ← h3, h _ h1, ip_sub_orthProj W X h1, sub_zero]
  exact sub_eq_zero.mp (ip_self_eq_zero.mp h2)

theorem orthProj_of_mem {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ W) : orthProj W X = X :=
  orthProj_unique hX fun Y _ => by simp

theorem orthProj_of_orth {W : Submodule ℝ (Mat n)} {X : Mat n} (hX : ∀ Y ∈ W, ip X Y = 0) :
    orthProj W X = 0 := orthProj_unique W.zero_mem fun Y hY => by simpa using hX Y hY

theorem ip_orthProj {W : Submodule ℝ (Mat n)} (X : Mat n) {Y : Mat n} (hY : Y ∈ W) :
    ip (orthProj W X) Y = ip X Y := by
  have h := ip_sub_orthProj W X hY
  rw [ip_sub_left] at h
  linarith

theorem Ad_inv_Ad (h : G) (X : Mat n) : Ad h (Ad h⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

theorem ip_Ad_left (h : G) (X Y : Mat n) : ip (Ad h X) Y = ip X (Ad h⁻¹ Y) := by
  conv_lhs => rw [← Ad_inv_Ad h Y]
  exact ip_Ad h _ _

theorem orthProj_Ad {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (h : G) (X : Mat n) :
    orthProj W (Ad h X) = Ad h (orthProj W X) := by
  refine orthProj_unique (hW h _ (orthProj_mem W X)) fun Y hY => ?_
  rw [← map_sub, ip_Ad_left]
  exact ip_sub_orthProj W X (hW _ _ hY)

theorem proj_mem_Z1 {W : Submodule ℝ (Mat n)} (hW : IsAdStable G W) {σ : Rep g G}
    {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) : (fun x => orthProj W (u x)) ∈ Z1 σ :=
  ⟨fun x => hW.1 (orthProj_mem W _), fun x y => by
    simp only [z1_mul hu, map_add, orthProj_Ad hW.2]⟩

/-! ### The centre -/

theorem mem_centreAlg {X : Mat n} : X ∈ centreAlg G ↔ X ∈ lieAlg G ∧ ∀ h : G, Ad h X = X := by
  simp [centreAlg, sub_eq_zero, Submodule.mem_iInf]

theorem centreAlg_stable : IsAdStable G (centreAlg G) :=
  ⟨inf_le_left, fun h X hX => by rwa [(mem_centreAlg.mp hX).2 h]⟩

/-- A matrix that commutes with a one-parameter group commutes with its generator. -/
theorem comm_of_exp_comm {A X : Mat n}
    (h : ∀ s : ℝ, A * NormedSpace.exp (s • X) = NormedSpace.exp (s • X) * A) : A * X = X * A := by
  have h1 := (HD.exp X).const_mul A
  have h2 := (HD.exp X).mul_const A
  exact h1.unique (h2.congr (Eventually.of_forall fun t => (h t).symm))

theorem centre_comm (hL : LieFacts G) {Z X : Mat n} (hZ : Z ∈ centreAlg G) (hX : X ∈ lieAlg G) :
    Z * X = X * Z := by
  refine comm_of_exp_comm fun s => ?_
  obtain ⟨h, hh⟩ := (hL.mem_iff X).mp hX s
  rw [← hh]
  exact (Ad_eq_self_iff.mp ((mem_centreAlg.mp hZ).2 h)).symm

/-! ### The simple ideals -/

/-- The part of the Lie algebra orthogonal to a simple ideal commutes with it. -/
theorem sub_orthProj_comm (hL : LieFacts G) {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    {X Y : Mat n} (hX : X ∈ lieAlg G) (hY : Y ∈ W) :
    (X - orthProj W X) * Y = Y * (X - orthProj W X) := by
  let K : Submodule ℝ (Mat n) :=
    { carrier := {Z | (∀ Y ∈ W, Z * Y = Y * Z) ∧ ∀ Y ∈ W, ip Z Y = 0}
      zero_mem' := ⟨fun Y _ => by simp, fun Y _ => by simp⟩
      add_mem' := by
        rintro A B ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨fun Y hY => by rw [add_mul, mul_add, h1 Y hY, h3 Y hY],
          fun Y hY => by rw [ip_add_left, h2 Y hY, h4 Y hY, add_zero]⟩
      smul_mem' := by
        rintro r A ⟨h1, h2⟩
        exact ⟨fun Y hY => by rw [smul_mul_assoc, mul_smul_comm, h1 Y hY],
          fun Y hY => by rw [ip_smul_left, h2 Y hY, mul_zero]⟩ }
  have hle : lieAlg G ≤ W ⊔ K := by
    rw [← hL.sup]
    refine sup_le (le_sup_of_le_right fun Z hZ => ⟨fun Y hY => ?_, fun Y hY => ?_⟩) (sSup_le ?_)
    · exact centre_comm hL hZ (hW.1.1 hY)
    · rw [ip_comm]; exact hL.orth_centre W hW Y hY Z hZ
    · intro W' hW'
      rcases eq_or_ne W' W with rfl | hne
      · exact le_sup_left
      · exact le_sup_of_le_right fun Z hZ =>
          ⟨fun Y hY => hL.commute W' W hW' hW hne Z hZ Y hY, fun Y hY => hL.orth W' W hW' hW hne Z hZ Y hY⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp (hle hX)
  have h1 : orthProj W X = A := orthProj_unique hA fun Y hY => by
    rw [← hAB, add_sub_cancel_left]; exact hB.2 Y hY
  rw [h1, ← hAB, add_sub_cancel_left]
  exact hB.1 Y hY

/-- The simple ideals as a finite set. -/
def ideals (hL : LieFacts G) : Finset (Submodule ℝ (Mat n)) := hL.finite.toFinset

theorem mem_ideals {hL : LieFacts G} {W : Submodule ℝ (Mat n)} : W ∈ ideals hL ↔ IsSimpleIdeal G W := by
  simp [ideals]

/-- **Decomposition of the Lie algebra.** -/
theorem lie_decomp (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) :
    X = orthProj (centreAlg G) X + ∑ W ∈ ideals hL, orthProj W X := by
  classical
  let D := X - (orthProj (centreAlg G) X + ∑ W ∈ ideals hL, orthProj W X)
  have hDmem : D ∈ lieAlg G := by
    refine Submodule.sub_mem _ hX (Submodule.add_mem _ (centreAlg_stable.1 (orthProj_mem _ _)) ?_)
    exact Submodule.sum_mem _ fun W hW => (mem_ideals.mp hW).1.1 (orthProj_mem _ _)
  let K : Submodule ℝ (Mat n) := LinearMap.ker (ipForm n D)
  have hle : lieAlg G ≤ K := by
    rw [← hL.sup]
    refine sup_le (fun Z hZ => ?_) (sSup_le fun W hW Y hY => ?_)
    · change ip D Z = 0
      rw [ip_sub_left, ip_add_left, ip_sum_left, ip_orthProj X hZ, Finset.sum_eq_zero, add_zero, sub_self]
      intro W hW
      exact hL.orth_centre W (mem_ideals.mp hW) _ (orthProj_mem _ _) Z hZ
    · have hW' : IsSimpleIdeal G W := hW
      change ip D Y = 0
      rw [ip_sub_left, ip_add_left, ip_sum_left, Finset.sum_eq_single W, ip_orthProj X hY, ip_comm (orthProj _ X),
        hL.orth_centre W hW' Y hY _ (orthProj_mem _ _), zero_add, sub_self]
      · intro W' hW'' hne
        exact hL.orth W' W (mem_ideals.mp hW'') hW' hne _ (orthProj_mem _ _) Y hY
      · intro h; exact absurd (mem_ideals.mpr hW') h
  have h1 : D = 0 := ip_self_eq_zero.mp (hle hDmem)
  exact sub_eq_zero.mp h1

/-- The part of the Lie algebra orthogonal to the centre lies in the sum of the simple ideals. -/
theorem sub_centre_mem (hL : LieFacts G) {X : Mat n} (hX : X ∈ lieAlg G) :
    X - orthProj (centreAlg G) X ∈ sSup {W | IsSimpleIdeal G W} := by
  have h := lie_decomp hL hX
  have h1 : X - orthProj (centreAlg G) X = ∑ W ∈ ideals hL, orthProj W X := by
    conv_lhs => rw [h]
    rw [← h]
    exact sub_eq_of_eq_add' h
  rw [h1]
  exact Submodule.sum_mem _ fun W hW => (le_sSup (a := W) (mem_ideals.mp hW)) (orthProj_mem _ _)

/-! ### The Lie algebra of a cyclic closure -/

theorem Lz_le_lieAlg {h : G} {X : Mat n} (hX : X ∈ Lz h) : X ∈ lieAlg G :=
  Submodule.subset_span fun t => by
    obtain ⟨k, -, hk⟩ := hX t
    exact ⟨k, hk⟩

theorem Lz_neg {h : G} {X : Mat n} (hX : X ∈ Lz h) : -X ∈ Lz h := fun s => by
  obtain ⟨k, hk, hk'⟩ := hX (-s)
  exact ⟨k, hk, by rw [hk', smul_neg, neg_smul]⟩

/-- Matrices that commute with `h` commute with `Lz h`. -/
theorem comm_of_mem_Lz {h : G} {Y X : Mat n} (hY : Y * toMat h = toMat h * Y) (hX : X ∈ Lz h) :
    Y * X = X * Y := by
  let H : Subgroup G :=
    { carrier := {k | Y * toMat k = toMat k * Y}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [toMat_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      inv_mem' := by
        intro a ha
        simp only [mem_ofPred_eq] at ha ⊢
        calc Y * toMat a⁻¹ = toMat a⁻¹ * (toMat a * Y) * toMat a⁻¹ := by
              rw [← mul_assoc (toMat a⁻¹), ← toMat_mul, inv_mul_cancel, toMat_one, one_mul]
          _ = toMat a⁻¹ * Y * (toMat a * toMat a⁻¹) := by rw [← ha]; simp only [mul_assoc]
          _ = _ := by rw [← toMat_mul, mul_inv_cancel, toMat_one, mul_one] }
  have hH : IsClosed (H : Set G) :=
    isClosed_eq (continuous_const.mul continuous_toMat) (continuous_toMat.mul continuous_const)
  have h1 : closure (Subgroup.zpowers h : Set G) ⊆ (H : Set G) :=
    closure_minimal ((Subgroup.zpowers_le (H := H)).mpr hY) hH
  refine comm_of_exp_comm fun s => ?_
  obtain ⟨k, hk, hk'⟩ := hX s
  rw [← hk']
  exact h1 hk

theorem toMat_pow_comm (h : G) (m : ℕ) : toMat h * toMat (h ^ m) = toMat (h ^ m) * toMat h := by
  rw [← toMat_mul, ← toMat_mul, ← pow_succ', ← pow_succ]

/-- The Lie algebra of the closure of a power of `h` consists of vectors fixed by `h`. -/
theorem Lz_pow_le_fixAlg {h : G} {m : ℕ} {X : Mat n} (hX : X ∈ Lz (h ^ m)) : X ∈ fixAlg h :=
  mem_fixAlg.mpr ⟨Lz_le_lieAlg hX, Ad_eq_self_iff.mpr (comm_of_mem_Lz (toMat_pow_comm h m) hX)⟩

/-- Passing to a power does not change the Lie algebra of the closure. -/
theorem Lz_le_Lz_pow {h : G} {m : ℕ} (hm : 0 < m) {X : Mat n} (hX : X ∈ Lz h) : X ∈ Lz (h ^ m) := by
  intro s
  obtain ⟨k, hk, hk'⟩ := hX (s / m)
  refine ⟨k ^ m, ?_, ?_⟩
  · have h1 : Continuous fun a : G => a ^ m := continuous_pow m
    refine closure_mono ?_ (image_closure_subset_closure_image h1 ⟨k, hk, rfl⟩)
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    change (h ^ m) ^ j = (h ^ j) ^ m
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  · rw [toMat_pow, hk', ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]

/-! ### The form `ω` is linear in the first variable -/

section Omega

variable (σ : Rep g G)

theorem omega_add_left (u u' v : SurfaceGroup g → Mat n) :
    omega σ (u + u') v = omega σ u v + omega σ u' v := by
  simp only [omega, Pi.add_apply, ip_add_left, Finset.sum_add_distrib]
  ring

theorem omega_smul_left (r : ℝ) (u v : SurfaceGroup g → Mat n) :
    omega σ (r • u) v = r * omega σ u v := by
  simp only [omega, Pi.smul_apply, ip_smul_left, ← Finset.mul_sum]
  ring

theorem omega_eq_zero {u v : SurfaceGroup g → Mat n} (h : ∀ x y z, ip (u x) (Ad (σ.ev y) (v z)) = 0) :
    omega σ u v = 0 := by
  simp [omega, h]

end Omega

end GoldmanDenseOrbits.Positive
