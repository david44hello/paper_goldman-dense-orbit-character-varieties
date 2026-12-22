-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Lie.PairFrame

/-!
# Squares of roots

* A functional that is constant on the operators `∑_α ‖Z_α‖² |1 - χ_α (exp x)|⁻² α ⊗ α`, for `x` off the walls,
  vanishes on `α ⊗ α` for every root `α` with `Z_α ≠ 0`: let `x` tend to a general point of the wall of `α`.
* A functional that vanishes on the squares of all roots vanishes on `e ⊗ e` for `e ∈ 𝔱 ∩ W`, `W` a simple
  ideal. For such a functional the contraction `C` of `ad e_i ad e_j` is zero on `W`. As `C` is of second
  order, this gives `∑ Λ_ij [[e_i, Z], [e_j, V]] = 0`. For a root vector `Z` this is `[Z', [Y, V]] = 0`, so `Y = 0`.
-/

@[expose] public noncomputable section

open scoped Topology
open Set Filter

namespace GoldmanDenseOrbits.PairPos

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Operators of rank one -/

/-- The operator `X ↦ ⟨x, X⟩ y`. -/
def rkOp (x y : Mat n) : Op n := (ipForm n x).smulRight y

theorem rkOp_apply (x y X : Mat n) : rkOp x y X = ip x X • y := rfl

/-- `rkOp` as a bilinear map. -/
def rkB (n : ℕ) : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] Op n :=
  LinearMap.mk₂ ℝ rkOp
    (fun a b c => LinearMap.ext fun X => by
      simp only [rkOp_apply, LinearMap.add_apply, ip_add_left, add_smul])
    (fun r a b => LinearMap.ext fun X => by
      simp only [rkOp_apply, LinearMap.smul_apply, ip_smul_left, mul_smul])
    (fun a b c => LinearMap.ext fun X => by simp only [rkOp_apply, LinearMap.add_apply, smul_add])
    (fun r a b => LinearMap.ext fun X => by simp only [rkOp_apply, LinearMap.smul_apply, smul_comm r])

theorem rkB_apply (x y : Mat n) : rkB n x y = rkOp x y := rfl

theorem rkOp_smul_smul (r : ℝ) (x : Mat n) : rkOp (r • x) (r • x) = r ^ 2 • rkOp x x := by
  rw [← rkB_apply, map_smul, map_smul, LinearMap.smul_apply, smul_smul, rkB_apply, pow_two]

theorem rkOp_zero_zero : rkOp (0 : Mat n) 0 = 0 := by rw [← rkB_apply, map_zero]

/-- A subspace has an orthonormal family that spans it. -/
theorem exists_onb (E : Submodule ℝ (Mat n)) :
    ∃ (m : ℕ) (f : Fin m → Mat n), (∀ i, f i ∈ E) ∧ ∀ x ∈ E, x = ∑ i, ip x (f i) • f i := by
  have hsym : LinearMap.IsSymm ((ipForm n).restrict E) := ⟨fun x y => ip_comm _ _⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  have hpos : ∀ i, 0 < ip (v i : Mat n) (v i) := fun i =>
    lt_of_le_of_ne (ip_self_nonneg _) fun h => v.ne_zero i (Subtype.ext (ip_self_eq_zero.mp h.symm))
  have hort : ∀ i j, i ≠ j → ip (v i : Mat n) (v j) = 0 := fun i j hij => hv hij
  refine ⟨_, fun i => (Real.sqrt (ip (v i : Mat n) (v i)))⁻¹ • (v i : Mat n),
    fun i => E.smul_mem _ (v i).2, fun x hx => ?_⟩
  have h1 : x = ∑ i, v.repr ⟨x, hx⟩ i • (v i : Mat n) := by
    have h2 := congrArg Subtype.val (v.sum_repr ⟨x, hx⟩)
    exact h2.symm.trans (by simp only [Submodule.coe_sum, Submodule.coe_smul])
  have h2 : ∀ i, ip x (v i) = v.repr ⟨x, hx⟩ i * ip (v i : Mat n) (v i) := fun i => by
    conv_lhs => rw [h1, ip_sum_left]
    rw [Finset.sum_eq_single i]
    · rw [ip_smul_left]
    · intro j _ hj
      rw [ip_smul_left, hort j i hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_smul_right, h2, smul_smul]
  congr 1
  have h3 := Real.mul_self_sqrt (hpos i).le
  have h4 : Real.sqrt (ip (v i : Mat n) (v i)) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
  field_simp
  rw [pow_two, h3]

/-! ### Squares of roots from differences -/

/-- The second order term of the compressed projections. -/
def qOp (T : Submodule ℝ (Mat n)) (U Z x : Mat n) : Op n :=
  ∑ j, ∑ k, (‖ent U Z j k‖ ^ 2 / ‖1 - Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ))‖ ^ 2) •
    rkOp (wt T U j k) (wt T U j k)

/-- `x` is off the walls: no nontrivial character has the value `1` at `exp x`. -/
def OffWalls (T : Submodule ℝ (Mat n)) (U x : Mat n) : Prop :=
  ∀ j k, wt T U j k ≠ 0 → Complex.exp (Complex.I * (ip (wt T U j k) x : ℝ)) ≠ 1

theorem exp_ne_one {r : ℝ} (h : r ≠ 0) (h1 : |r| ≤ 1) : Complex.exp (Complex.I * (r : ℝ)) ≠ 1 := by
  intro h2
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2
  have h3 : (r : ℂ) = (m : ℂ) * (2 * Real.pi) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hm]; ring
  have h4 : r = m * (2 * Real.pi) := by exact_mod_cast h3
  have h5 : m ≠ 0 := by rintro rfl; exact h (by rw [h4]; simp)
  have h6 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h5
  rw [h4, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
  nlinarith [Real.pi_gt_three]

theorem tendsto_quotient {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun s : ℝ => s ^ 2 / ‖1 - Complex.exp (Complex.I * ((c * s : ℝ) : ℂ))‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / c ^ 2)) := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((c * s : ℝ) : ℂ))) (Complex.I * c) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((c * s : ℝ) : ℂ)) (Complex.I * c) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => c * s) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
      exact h3.ofReal_comp.const_mul Complex.I
    have h4 := h2.cexp
    simpa using h4
  have h2 := h1.tendsto_slope_zero
  have h3 := (h2.norm.pow 2).inv₀ (by
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (mul_ne_zero Complex.I_ne_zero ?_))
    exact Complex.ofReal_ne_zero.mpr hc)
  have h4 : (‖Complex.I * (c : ℂ)‖ ^ 2)⁻¹ = 1 / c ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div]
  rw [h4] at h3
  refine h3.congr fun s => ?_
  simp only [zero_add, mul_zero, Complex.ofReal_zero, Complex.exp_zero]
  rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, mul_inv, inv_inv, norm_sub_rev,
    div_eq_mul_inv]

variable {T : Submodule ℝ (Mat n)} {U : Mat n}

/-- A small general point of a wall. -/
theorem exists_wall_point {a : Mat n} (ha : a ∈ T) (hne : a ≠ 0) :
    ∃ x ∈ T, ip a x = 0 ∧ (∀ j k, (¬ ∃ c : ℝ, wt T U j k = c • a) → ip (wt T U j k) x ≠ 0) ∧
      ∀ j k, |ip (wt T U j k) x| ≤ 1 / 2 := by
  have hN : ip a a ≠ 0 := fun h => hne (ip_self_eq_zero.mp h)
  obtain ⟨x, hx, h1⟩ := exists_forall_ne (T ⊓ LinearMap.ker (ipForm n a))
    (fun p : {p : Fin n × Fin n // ¬ ∃ c : ℝ, wt T U p.1 p.2 = c • a} => ipForm n (wt T U p.1.1 p.1.2))
    (fun p => by
      set w := wt T U p.1.1 p.1.2 with hw
      set c := ip a w / ip a a with hc
      have h2 : ip a (w - c • a) = 0 := by
        rw [ip_sub_right, ip_smul_right, hc, div_mul_cancel₀ _ hN, sub_self]
      refine ⟨w - c • a, ⟨T.sub_mem (wt_mem _ _ _ _) (T.smul_mem _ ha), h2⟩, ?_⟩
      rw [ipForm_apply]
      have h3 : ip w (w - c • a) = ip (w - c • a) (w - c • a) := by
        conv_rhs => rw [ip_sub_left, ip_smul_left, h2, mul_zero, sub_zero]
      rw [h3]
      intro h4
      exact p.2 ⟨c, sub_eq_zero.mp (ip_self_eq_zero.mp h4)⟩)
  set B : ℝ := 1 + ∑ j, ∑ k, |ip (wt T U j k) x| with hB
  have hB0 : 0 < B := by positivity
  have hle : ∀ j k, |ip (wt T U j k) x| ≤ B := fun j k => by
    have h2 : |ip (wt T U j k) x| ≤ ∑ k, |ip (wt T U j k) x| :=
      Finset.single_le_sum (f := fun k => |ip (wt T U j k) x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h3 : ∑ k, |ip (wt T U j k) x| ≤ ∑ j, ∑ k, |ip (wt T U j k) x| :=
      Finset.single_le_sum (f := fun j => ∑ k, |ip (wt T U j k) x|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  refine ⟨(2 * B)⁻¹ • x, T.smul_mem _ hx.1, ?_, fun j k h2 => ?_, fun j k => ?_⟩
  · rw [ip_smul_right, show ip a x = 0 from hx.2, mul_zero]
  · rw [ip_smul_right]
    exact mul_ne_zero (by positivity) (h1 ⟨(j, k), h2⟩)
  · rw [ip_smul_right, abs_mul, abs_of_pos (by positivity : 0 < (2 * B)⁻¹), inv_mul_le_iff₀ (by positivity)]
    linarith [hle j k]

/-- A functional that is constant on the second order terms off the walls kills the squares of roots. -/
theorem square_of_const {Z : Mat n} (φ : Op n →ₗ[ℝ] ℝ) (κ : ℝ)
    (h : ∀ x ∈ T, OffWalls T U x → φ (qOp T U Z x) = κ) {j₀ k₀ : Fin n} (hZ : ent U Z j₀ k₀ ≠ 0) :
    φ (rkOp (wt T U j₀ k₀) (wt T U j₀ k₀)) = 0 := by
  classical
  set a := wt T U j₀ k₀ with ha
  by_cases ha0 : a = 0
  · rw [ha0, rkOp_zero_zero, map_zero]
  have haT : a ∈ T := wt_mem _ _ _ _
  set N := ip a a with hN
  have hN0 : N ≠ 0 := fun h => ha0 (ip_self_eq_zero.mp h)
  obtain ⟨x₀, hx₀, h1, h2, h3⟩ := exists_wall_point (U := U) haT ha0
  have hval : ∀ j k (s : ℝ), ip (wt T U j k) (x₀ + s • a) = ip (wt T U j k) x₀ + s * ip (wt T U j k) a :=
    fun j k s => by rw [ip_add_right, ip_smul_right]
  have hprop : ∀ j k (c : ℝ), wt T U j k = c • a → ∀ s, ip (wt T U j k) (x₀ + s • a) = (c * N) * s := by
    intro j k c hc s
    rw [hval, hc, ip_smul_left, ip_smul_left, h1]
    ring
  -- close to the wall point, `x₀ + s a` is off the walls
  have hoff : ∀ᶠ s : ℝ in 𝓝[≠] 0, OffWalls T U (x₀ + s • a) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hw : wt T U j k = 0
    · exact Eventually.of_forall fun s h4 => absurd hw h4
    have h4 : ∀ᶠ s : ℝ in 𝓝[≠] 0, |ip (wt T U j k) (x₀ + s • a)| ≤ 1 := by
      have h5 : Tendsto (fun s : ℝ => |ip (wt T U j k) (x₀ + s • a)|) (𝓝[≠] 0) (𝓝 |ip (wt T U j k) x₀|) := by
        have h6 : Continuous fun s : ℝ => |ip (wt T U j k) (x₀ + s • a)| := by
          simp_rw [hval]; fun_prop
        have h7 := h6.tendsto 0
        rw [zero_smul, add_zero] at h7
        exact h7.mono_left nhdsWithin_le_nhds
      exact (h5.eventually_lt_const (lt_of_le_of_lt (h3 j k) (by norm_num))).mono fun s hs => hs.le
    have h5 : ∀ᶠ s : ℝ in 𝓝[≠] 0, ip (wt T U j k) (x₀ + s • a) ≠ 0 := by
      by_cases hc : ∃ c : ℝ, wt T U j k = c • a
      · obtain ⟨c, hc⟩ := hc
        have hc0 : c ≠ 0 := by rintro rfl; exact hw (by rw [hc, zero_smul])
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [hprop j k c hc]
        exact mul_ne_zero (mul_ne_zero hc0 hN0) hs
      · have h6 : Continuous fun s : ℝ => ip (wt T U j k) (x₀ + s • a) := by
          simp_rw [hval]; fun_prop
        have h7 := h6.tendsto 0
        rw [zero_smul, add_zero] at h7
        exact (h7.mono_left nhdsWithin_le_nhds).eventually_ne (h2 j k hc)
    filter_upwards [h4, h5] with s hs1 hs2 _
    exact exp_ne_one hs2 hs1
  set b : Fin n → Fin n → ℝ := fun j k =>
    if ∃ c : ℝ, c ≠ 0 ∧ wt T U j k = c • a then ‖ent U Z j k‖ ^ 2 else 0 with hb
  have hterm : ∀ j k, Tendsto (fun s : ℝ => s ^ 2 * (‖ent U Z j k‖ ^ 2 /
      ‖1 - Complex.exp (Complex.I * (ip (wt T U j k) (x₀ + s • a) : ℝ))‖ ^ 2 *
        φ (rkOp (wt T U j k) (wt T U j k)))) (𝓝[≠] 0) (𝓝 (b j k * (φ (rkOp a a) / N ^ 2))) := by
    intro j k
    by_cases hc : ∃ c : ℝ, wt T U j k = c • a
    · obtain ⟨c, hc⟩ := hc
      by_cases hc0 : c = 0
      · have h4 : wt T U j k = 0 := by rw [hc, hc0, zero_smul]
        have h5 : b j k = 0 := by
          simp only [hb]
          rw [ite_eq_right_iff]
          rintro ⟨d, hd, h6⟩
          rw [h4] at h6
          exact absurd h6.symm (smul_ne_zero hd ha0)
        rw [h5, zero_mul]
        refine tendsto_const_nhds.congr fun s => ?_
        rw [h4, rkOp_zero_zero, map_zero, mul_zero, mul_zero]
      · have h5 : b j k = ‖ent U Z j k‖ ^ 2 := by
          simp only [hb]
          exact ite_eq_left_iff.mpr fun h => absurd ⟨c, hc0, hc⟩ h
        have h6 := (tendsto_quotient (mul_ne_zero hc0 hN0)).const_mul
          (‖ent U Z j k‖ ^ 2 * (c ^ 2 * φ (rkOp a a)))
        have h7 : ‖ent U Z j k‖ ^ 2 * (c ^ 2 * φ (rkOp a a)) * (1 / (c * N) ^ 2) =
            b j k * (φ (rkOp a a) / N ^ 2) := by
          rw [h5]; field_simp
        rw [h7] at h6
        refine h6.congr fun s => ?_
        rw [hprop j k c hc s, hc, rkOp_smul_smul, map_smul, smul_eq_mul]
        ring
    · have h5 : b j k = 0 := by
        simp only [hb]
        rw [ite_eq_right_iff]
        rintro ⟨d, -, h6⟩
        exact absurd ⟨d, h6⟩ hc
      rw [h5, zero_mul]
      have h6 : Continuous fun s : ℝ => ‖1 - Complex.exp (Complex.I * (ip (wt T U j k) (x₀ + s • a) : ℝ))‖ ^ 2 := by
        simp_rw [hval]; fun_prop
      have h7 : ‖1 - Complex.exp (Complex.I * (ip (wt T U j k) (x₀ + (0 : ℝ) • a) : ℝ))‖ ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm ?_)))
        rw [zero_smul, add_zero]
        exact exp_ne_one (h2 j k hc) (le_trans (h3 j k) (by norm_num))
      have h8 := ((tendsto_const_nhds (x := ‖ent U Z j k‖ ^ 2)).div (h6.tendsto 0) h7).mul_const
        (φ (rkOp (wt T U j k) (wt T U j k)))
      have h9 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
        have h10 := (continuous_pow (M := ℝ) 2).tendsto 0
        simpa using h10
      have h10 := h9.mul h8
      rw [zero_mul] at h10
      exact h10.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun s : ℝ => s ^ 2 * φ (qOp T U Z (x₀ + s • a))) (𝓝[≠] 0)
      (𝓝 (∑ j, ∑ k, b j k * (φ (rkOp a a) / N ^ 2))) := by
    refine (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => hterm j k).congr fun s => ?_
    simp only [qOp, map_sum, map_smul, Finset.mul_sum, smul_eq_mul]
  have hzero : Tendsto (fun s : ℝ => s ^ 2 * φ (qOp T U Z (x₀ + s • a))) (𝓝[≠] 0) (𝓝 0) := by
    have h9 : Tendsto (fun s : ℝ => s ^ 2 * κ) (𝓝[≠] 0) (𝓝 0) := by
      have h10 : Continuous fun s : ℝ => s ^ 2 * κ := by fun_prop
      have h11 := h10.tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h11
      exact h11.mono_left nhdsWithin_le_nhds
    refine h9.congr' ?_
    filter_upwards [hoff] with s hs
    rw [h _ (T.add_mem hx₀ (T.smul_mem _ haT)) hs]
  have h4 := tendsto_nhds_unique hsum hzero
  simp_rw [← Finset.sum_mul] at h4
  have h5 : 0 < ∑ j, ∑ k, b j k := by
    have hb0 : ∀ j k, 0 ≤ b j k := fun j k => by simp only [hb]; split_ifs <;> positivity
    have h6 : b j₀ k₀ = ‖ent U Z j₀ k₀‖ ^ 2 := by
      simp only [hb]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨1, one_ne_zero, (one_smul ℝ a).symm⟩ h
    have h7 : 0 < b j₀ k₀ := by rw [h6]; positivity
    calc 0 < b j₀ k₀ := h7
      _ ≤ ∑ k, b j₀ k := Finset.single_le_sum (f := fun k => b j₀ k) (fun k _ => hb0 _ k) (Finset.mem_univ k₀)
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ k, b j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hb0 j k) (Finset.mem_univ j₀)
  have h6 := (mul_eq_zero.mp h4).resolve_left h5.ne'
  exact (div_eq_zero_iff.mp h6).resolve_right (pow_ne_zero 2 hN0)

end GoldmanDenseOrbits.PairPos
