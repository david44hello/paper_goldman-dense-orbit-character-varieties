-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Necessity.Regular
public import GoldmanDenseOrbits.Necessity.Lie
public import GoldmanDenseOrbits.Necessity.Roots
public import GoldmanDenseOrbits.Necessity.Cesaro

/-!
# The motion test

* `exists_uniform_power`: for one representation there is one `M ≥ 1` such that the `M`-th power of a
  nonseparating twist fixes the projected character whenever some positive power does (Lemma 7.1).
* `motionTest_of_dense`: the motion test passes from one point of a component to every point whose orbit is
  real Zariski dense.
-/

@[expose] public noncomputable section

open scoped Topology
open Set

namespace GoldmanDenseOrbits.Necessity

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Projected characters -/

section SameChar

variable {W : Submodule ℝ (Mat n)}

theorem Rep.ev_smul (φ : mcg g) (ρ : Rep g G) (w : FreeGroup (Gen g)) :
    (φ • ρ).ev (PresentedGroup.mk _ w) =
      ρ.ev (PresentedGroup.mk _ (((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) w)) := by
  rw [Rep.ev_mk, Rep.ev_mk, Rep.hom_mcg]

/-- Equality of projected characters can be checked on the generators. -/
theorem sameCharOn_of_gen (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {ρ σ : Rep g G} (h : G)
    (hs : ∀ s, ∀ X ∈ W, Ad (h * ρ.val s * h⁻¹) X = Ad (σ.val s) X) : SameCharOn W ρ σ := by
  refine ⟨h, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  rw [Rep.ev_mk, Rep.ev_mk]
  induction w using FreeGroup.induction_on with
  | one => intro X _; simp
  | of s => simpa using hs s
  | inv_of s ih =>
    intro X hX
    have h1 := ih (Ad (σ.hom (FreeGroup.of s))⁻¹ X) (hW _ X hX)
    rw [Ad_Ad_inv] at h1
    rw [map_inv, map_inv]
    have h2 := congrArg (Ad (h * ρ.hom (FreeGroup.of s) * h⁻¹)⁻¹) h1
    rw [Ad_inv_Ad] at h2
    rw [h2]
    congr 2; group
  | mul x y hx hy =>
    intro X hX
    have h1 : h * ρ.hom (x * y) * h⁻¹ = (h * ρ.hom x * h⁻¹) * (h * ρ.hom y * h⁻¹) := by
      rw [map_mul]; group
    rw [h1, Ad_mul, hy X hX, hx _ (hW _ X hX), map_mul, Ad_mul]

theorem sameChar_refl (ρ : Rep g G) : SameCharOn W ρ ρ := ⟨1, fun x X _ => by simp⟩

theorem sameChar_symm (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {ρ σ : Rep g G} (h : SameCharOn W ρ σ) :
    SameCharOn W σ ρ := by
  obtain ⟨h, hh⟩ := h
  refine ⟨h⁻¹, fun x X hX => ?_⟩
  have h1 := hh x (Ad h X) (hW h X hX)
  rw [inv_inv, Ad_mul, Ad_mul, ← h1, ← Ad_mul, ← Ad_mul]
  congr 2; group

theorem sameChar_trans (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) {ρ σ τ : Rep g G} (h : SameCharOn W ρ σ)
    (h' : SameCharOn W σ τ) : SameCharOn W ρ τ := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨k * h, fun x X hX => ?_⟩
  rw [← hk x X hX, Ad_mul (k * σ.ev x), Ad_mul k, ← hh x _ (hW _ X hX), ← Ad_mul, ← Ad_mul]
  congr 2; group

theorem sameChar_smul {ρ σ : Rep g G} (h : SameCharOn W ρ σ) (φ : mcg g) :
    SameCharOn W (φ • ρ) (φ • σ) := by
  obtain ⟨h, hh⟩ := h
  refine ⟨h, fun x X hX => ?_⟩
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  rw [Rep.ev_smul, Rep.ev_smul]
  exact hh _ X hX

theorem sameCharOn_conj (h : G) (ρ : Rep g G) : SameCharOn W (h • ρ) ρ := by
  refine ⟨h⁻¹, fun x X _ => ?_⟩
  obtain ⟨w, rfl⟩ := Rep.exists_word x
  rw [Rep.ev_mk, Rep.ev_mk, Rep.hom_conj]
  congr 2; group

end SameChar

/-! ### Powers of a twist -/

section Powers

variable [NeZero g]

theorem twistA_smul_val (τ : Rep g G) : (twistA (0 : Fin g) • τ).val =
    Function.update τ.val (0, true) (τ.val (0, true) * (τ.val (0, false))⁻¹) := by
  ext1 s
  rw [← Rep.hom_of, Rep.hom_mcg]
  change τ.hom (FreeGroup.lift (Function.update FreeGroup.of (0, true) (genB 0 * (genA 0)⁻¹))
    (FreeGroup.of s)) = _
  rcases eq_or_ne s (0, true) with rfl | hs
  · simp [genA, genB]
  · simp [hs]

theorem twistA_inv_smul_val (τ : Rep g G) : ((twistA (0 : Fin g))⁻¹ • τ).val =
    Function.update τ.val (0, true) (τ.val (0, true) * τ.val (0, false)) := by
  ext1 s
  rw [← Rep.hom_of, Rep.hom_mcg, inv_inv]
  change τ.hom (FreeGroup.lift (Function.update FreeGroup.of (0, true) (genB 0 * genA 0))
    (FreeGroup.of s)) = _
  rcases eq_or_ne s (0, true) with rfl | hs
  · simp [genA, genB]
  · simp [hs]

/-- Powers of the twist about `a_1`. -/
theorem twistA_zpow_smul_val (τ : Rep g G) (l : ℤ) : (twistA (0 : Fin g) ^ l • τ).val =
    Function.update τ.val (0, true) (τ.val (0, true) * (τ.val (0, false) ^ l)⁻¹) := by
  have hne : ((0, false) : Gen g) ≠ (0, true) := by simp
  induction l using Int.induction_on with
  | zero => simp
  | succ l ih =>
    rw [add_comm, zpow_one_add, mul_smul, twistA_smul_val, ih, Function.update_idem, Function.update_self,
      Function.update_of_ne hne, mul_assoc, ← mul_inv_rev, zpow_one_add]
  | pred l ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_smul, twistA_inv_smul_val, ih,
      Function.update_idem, Function.update_self, Function.update_of_ne hne, mul_assoc, zpow_add,
      mul_inv_rev, zpow_neg_one, inv_inv]

theorem twist_zpow (ψ : mcg g) (l : ℤ) : twist ψ ^ l = ψ * twistA (0 : Fin g) ^ l * ψ⁻¹ := by
  rw [twist, conj_zpow]

theorem twist_conj (φ ψ : mcg g) (k : ℕ) : twist ψ ^ k * φ = φ * twist (φ⁻¹ * ψ) ^ k := by
  have h1 : twist ψ = φ * twist (φ⁻¹ * ψ) * φ⁻¹ := by simp only [twist]; group
  rw [h1, conj_pow]; group

variable {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W)

/-- The powers of a twist that fix the projected character. -/
def fixPowers (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (ψ : mcg g) (ρ : Rep g G) : AddSubgroup ℤ where
  carrier := {l | SameCharOn W (twist ψ ^ l • ρ) ρ}
  zero_mem' := by
    change SameCharOn W (twist ψ ^ (0 : ℤ) • ρ) ρ
    rw [zpow_zero, one_smul]; exact sameChar_refl ρ
  add_mem' := by
    intro a b ha hb
    change SameCharOn W (twist ψ ^ (a + b) • ρ) ρ
    rw [zpow_add, mul_smul]
    exact sameChar_trans hW (sameChar_smul hb _) ha
  neg_mem' := by
    intro a ha
    change SameCharOn W (twist ψ ^ (-a) • ρ) ρ
    have h1 := sameChar_symm hW (sameChar_smul ha (twist ψ ^ (-a)))
    rwa [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h1

theorem mem_fixPowers {ψ : mcg g} {ρ : Rep g G} {l : ℤ} :
    l ∈ fixPowers hW ψ ρ ↔ SameCharOn W (twist ψ ^ l • ρ) ρ := Iff.rfl

/-- The tuple with `b_1` replaced by `b_1 z⁻¹`. -/
def tupleBy (τ : Rep g G) (z : G) : Gen g → G :=
  Function.update τ.val (0, true) (τ.val (0, true) * z⁻¹)

/-- The parameters `z` for which the modified tuple has a given projected character form a closed set. -/
theorem isClosed_sameChar [CompactSpace G] (τ σ : Rep g G) :
    IsClosed {z : G | ∃ h : G, ∀ s, ∀ X ∈ W, Ad (h * tupleBy τ z s * h⁻¹) X = Ad (σ.val s) X} := by
  let C : Set (G × G) := {q | ∀ s, ∀ X ∈ W, Ad (q.2 * tupleBy τ q.1 s * q.2⁻¹) X = Ad (σ.val s) X}
  have hC : IsClosed C := by
    have h1 : C = ⋂ s, ⋂ X ∈ W, {q : G × G | Ad (q.2 * tupleBy τ q.1 s * q.2⁻¹) X = Ad (σ.val s) X} := by
      ext q; simp [C]
    rw [h1]
    refine isClosed_iInter fun s => isClosed_biInter fun X _ => isClosed_eq ?_ continuous_const
    have h2 : Continuous fun q : G × G => q.2 * tupleBy τ q.1 s * q.2⁻¹ := by
      rcases eq_or_ne s (0, true) with rfl | hs
      · simp only [tupleBy, Function.update_self]; fun_prop
      · simp only [tupleBy, Function.update_of_ne hs]; fun_prop
    have h3 : Continuous fun h : G => Ad h X := by
      simp only [Ad_apply]
      exact (continuous_toMat.mul continuous_const).mul (continuous_star.comp continuous_toMat)
    exact h3.comp h2
  have h2 : {z : G | ∃ h : G, ∀ s, ∀ X ∈ W, Ad (h * tupleBy τ z s * h⁻¹) X = Ad (σ.val s) X} =
      Prod.fst '' C := by
    ext z
    constructor
    · rintro ⟨h, hh⟩; exact ⟨(z, h), hh, rfl⟩
    · rintro ⟨⟨z, h⟩, hh, rfl⟩; exact ⟨h, hh⟩
  rw [h2]
  exact isClosedMap_fst_of_compactSpace _ hC

/-- If the fixing powers are the multiples of `k`, then the identity is not a limit of the other powers of
the holonomy. -/
theorem one_notMem_closure [CompactSpace G] (ψ : mcg g) (ρ : Rep g G) {k : ℕ} (hk : 0 < k)
    (h : ∀ l : ℤ, l ∈ fixPowers hW ψ ρ ↔ (k : ℤ) ∣ l) :
    (1 : G) ∉ closure {z : G | ∃ l : ℤ, ¬ (k : ℤ) ∣ l ∧ z = ρ.ev (curve ψ) ^ l} := by
  set τ : Rep g G := ψ⁻¹ • ρ with hτ
  have hA : τ.val (0, false) = ρ.ev (curve ψ) := ofHom_ev ψ ρ
  -- powers of the twist in terms of `τ`
  have hpow : ∀ l m : ℤ, SameCharOn W (twist ψ ^ l • ρ) (twist ψ ^ m • ρ) →
      SameCharOn W (twistA (0 : Fin g) ^ l • τ) (twistA (0 : Fin g) ^ m • τ) := by
    intro l m h1
    have h2 := sameChar_smul h1 ψ⁻¹
    rw [twist_zpow, twist_zpow, ← mul_smul, ← mul_smul] at h2
    simpa only [hτ, ← mul_smul, mul_assoc, inv_mul_cancel_left] using h2
  have hpow' : ∀ m : ℤ, SameCharOn W τ (twistA (0 : Fin g) ^ m • τ) → SameCharOn W ρ (twist ψ ^ m • ρ) := by
    intro m h1
    have h2 := sameChar_smul h1 ψ
    rw [twist_zpow]
    simpa only [hτ, ← mul_smul, mul_assoc, mul_inv_cancel, one_smul] using h2
  have htuple : ∀ l : ℤ, (twistA (0 : Fin g) ^ l • τ).val = tupleBy τ (ρ.ev (curve ψ) ^ l) := fun l => by
    rw [twistA_zpow_smul_val, hA]; rfl
  let D : ℕ → Set G := fun i =>
    {z : G | ∃ h : G, ∀ s, ∀ X ∈ W, Ad (h * tupleBy τ z s * h⁻¹) X = Ad ((twistA (0 : Fin g) ^ (i : ℤ) • τ).val s) X}
  have hD : IsClosed (⋃ i ∈ (Finset.Ioo 0 k : Finset ℕ), D i) :=
    (Finset.finite_toSet _).isClosed_biUnion fun i _ => isClosed_sameChar τ _
  have hsub : {z : G | ∃ l : ℤ, ¬ (k : ℤ) ∣ l ∧ z = ρ.ev (curve ψ) ^ l} ⊆
      ⋃ i ∈ (Finset.Ioo 0 k : Finset ℕ), D i := by
    rintro _ ⟨l, hl, rfl⟩
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have h1 : 0 ≤ l % k := Int.emod_nonneg l hk0
    have h2 : l % k < k := Int.emod_lt_of_pos l (by exact_mod_cast hk)
    have h3 : l % k ≠ 0 := fun h3 => hl (Int.dvd_of_emod_eq_zero h3)
    refine mem_biUnion (x := (l % k).toNat) (by simp; omega) ?_
    have h4 : ((l % k).toNat : ℤ) = l % k := Int.toNat_of_nonneg h1
    have h5 : SameCharOn W (twist ψ ^ l • ρ) (twist ψ ^ (l % k) • ρ) := by
      have h6 : l - l % k ∈ fixPowers hW ψ ρ := (h _).mpr (Int.dvd_self_sub_emod)
      have h7 := sameChar_smul ((mem_fixPowers hW).mp h6) (twist ψ ^ (l % k))
      rw [← mul_smul, ← zpow_add] at h7
      simpa using h7
    obtain ⟨a, ha⟩ := hpow _ _ h5
    refine ⟨a, fun s X hX => ?_⟩
    have h8 := ha (PresentedGroup.mk _ (FreeGroup.of s)) X hX
    rw [Rep.ev_mk, Rep.ev_mk, Rep.hom_of, Rep.hom_of, htuple] at h8
    rw [h4]; exact h8
  intro h1
  have h2 := closure_minimal hsub hD h1
  simp only [mem_iUnion, Finset.mem_Ioo] at h2
  obtain ⟨i, ⟨hi0, hik⟩, a, ha⟩ := h2
  have h3 : SameCharOn W τ (twistA (0 : Fin g) ^ (i : ℤ) • τ) := by
    refine sameCharOn_of_gen hW a fun s X hX => ?_
    have h4 := ha s X hX
    simpa [tupleBy] using h4
  have h4 : (i : ℤ) ∈ fixPowers hW ψ ρ := sameChar_symm hW (hpow' _ h3)
  have h5 := Int.natCast_dvd_natCast.mp ((h _).mp h4)
  exact absurd (Nat.le_of_dvd hi0 h5) (not_le.mpr hik)

end Powers

/-! ### A uniform exponent -/

/-- The entries of the generators and their conjugates. -/
def entrySet (ρ : Rep g G) : Set ℂ :=
  (range fun q : Gen g × Fin n × Fin n => toMat (ρ.val q.1) q.2.1 q.2.2) ∪
    range fun q : Gen g × Fin n × Fin n => star (toMat (ρ.val q.1) q.2.1 q.2.2)

theorem entrySet_finite (ρ : Rep g G) : (entrySet ρ).Finite := (finite_range _).union (finite_range _)

theorem entry_mem (ρ : Rep g G) (w : FreeGroup (Gen g)) (i j : Fin n) :
    toMat (ρ.hom w) i j ∈ Subfield.closure (entrySet ρ) ∧
      star (toMat (ρ.hom w) i j) ∈ Subfield.closure (entrySet ρ) := by
  induction w using FreeGroup.induction_on generalizing i j with
  | one =>
    rcases eq_or_ne i j with rfl | hij
    · simp [one_mem]
    · simp [hij, zero_mem]
  | of s =>
    rw [Rep.hom_of]
    exact ⟨Subfield.subset_closure (Or.inl ⟨(s, i, j), rfl⟩),
      Subfield.subset_closure (Or.inr ⟨(s, i, j), rfl⟩)⟩
  | inv_of s ih =>
    rw [map_inv, toMat_inv, Matrix.star_apply, star_star]
    exact (ih j i).symm
  | mul x y hx hy =>
    rw [map_mul, toMat_mul, Matrix.mul_apply, star_sum]
    refine ⟨sum_mem fun k _ => mul_mem (hx i k).1 (hy k j).1, sum_mem fun k _ => ?_⟩
    rw [star_mul']
    exact mul_mem (hx i k).2 (hy k j).2

/-- The characteristic polynomial of the value on a word. -/
theorem charpoly_word (ρ : Rep g G) (w : FreeGroup (Gen g)) (k : ℕ) :
    (toMat (ρ.hom w)).charpoly.coeff k ∈ Subfield.closure (entrySet ρ) := by
  let A' : Matrix (Fin n) (Fin n) (Subfield.closure (entrySet ρ)) := fun i j => ⟨_, (entry_mem ρ w i j).1⟩
  have h1 : toMat (ρ.hom w) = A'.map (Subfield.closure (entrySet ρ)).subtype := rfl
  rw [h1, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (A'.charpoly.coeff k).2

theorem eval_charpoly_eigenvalue {A U : Mat n} {d : Fin n → ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hd : star U * A * U = Matrix.diagonal d) (i : Fin n) : A.charpoly.eval (d i) = 0 := by
  have h1 : A.charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hd, Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, one_mul]
  rw [h1, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **Lemma 7.1.** One exponent serves all nonseparating curves. -/
theorem exists_uniform_power [NeZero g] [CompactSpace G] {W : Submodule ℝ (Mat n)}
    (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (ρ : Rep g G) :
    ∃ M : ℕ, 0 < M ∧ ∀ ψ : mcg g, (∃ k : ℕ, 0 < k ∧ SameCharOn W (twist ψ ^ k • ρ) ρ) →
      SameCharOn W (twist ψ ^ M • ρ) ρ := by
  obtain ⟨M, hM0, hM⟩ := uniform_exponent (entrySet_finite ρ) n
  refine ⟨M, hM0, fun ψ ⟨k₀, hk₀, hk₀'⟩ => ?_⟩
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top (fixPowers hW ψ ρ)).mp inferInstance
  have hdvd : ∀ l : ℤ, l ∈ fixPowers hW ψ ρ ↔ ((a.natAbs : ℕ) : ℤ) ∣ l := fun l => by
    rw [← ha, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  have hmem₀ : (k₀ : ℤ) ∈ fixPowers hW ψ ρ := by rw [mem_fixPowers, zpow_natCast]; exact hk₀'
  have hapos : 0 < a.natAbs := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 := (hdvd _).mp hmem₀
    rw [h0, Nat.cast_zero, zero_dvd_iff] at h1
    exact hk₀.ne' (by exact_mod_cast h1)
  obtain ⟨U, hU, d, hd⟩ := diagonalize_unitary (ρ.ev (curve ψ) : Matrix.unitaryGroup (Fin n) ℂ).2
  have hF : ∀ i, d i ∈ Subfield.closure (entrySet ρ ∪ range d) := fun i =>
    Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  have h1 := rootOfUnity_mem hapos (one_notMem_closure hW ψ ρ hapos hdvd) hU hd hF
  have hprim := Complex.isPrimitiveRoot_exp a.natAbs hapos.ne'
  have h2 := hM d (fun i => ⟨(toMat (ρ.ev (curve ψ))).charpoly, Matrix.charpoly_monic _, by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin], fun k => by
        rw [curve, Rep.ev_mk]; exact charpoly_word ρ _ k, eval_charpoly_eigenvalue hU hd i⟩) _ h1
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hapos, hprim.pow_eq_one⟩)
  have h3 := (hdvd M).mpr (Int.natCast_dvd_natCast.mpr (hprim.dvd_of_pow_eq_one _ h2))
  rwa [mem_fixPowers, zpow_natCast] at h3

/-! ### The motion test -/

/-- Conjugation of tuples of operators, bilinear in the two factors. -/
def conjPi (ι : Type*) (R : Type*) [Ring R] [Algebra ℝ R] :
    R →ₗ[ℝ] R →ₗ[ℝ] Module.End ℝ (ι → R) :=
  LinearMap.mk₂ ℝ
    (fun a b => LinearMap.pi fun s => LinearMap.mulLeft ℝ a ∘ₗ LinearMap.mulRight ℝ b ∘ₗ LinearMap.proj s)
    (fun a a' b => by ext; simp [add_mul]) (fun r a b => by ext; simp)
    (fun a b b' => by ext; simp [mul_add]) (fun r a b => by ext; simp)

theorem conjPi_apply {ι R : Type*} [Ring R] [Algebra ℝ R] (a b : R) (y : ι → R) (s : ι) :
    conjPi ι R a b y s = a * (y s * b) := rfl

/-- The tuple of operators of a representation on `W`. -/
def opTuple (W : Submodule ℝ (Mat n)) (τ : Rep g G) : Gen g → Module.End ℝ (Mat n) :=
  fun s => Ad (τ.val s) * orthProj W

theorem vf_opTuple (W : Submodule ℝ (Mat n)) :
    (opTuple W : Rep g G → _) ∈ vf (reg g G) (Gen g → Module.End ℝ (Mat n)) :=
  vf_pi fun s => vf_mul (vf_Ad_of (vf_val s)) (vf_const _)

theorem opTuple_eq_iff {W : Submodule ℝ (Mat n)} (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (τ σ : Rep g G)
    (h : G) : conjPi (Gen g) _ (Ad h) (Ad h⁻¹) (opTuple W τ) = opTuple W σ ↔
      ∀ s, ∀ X ∈ W, Ad (h * τ.val s * h⁻¹) X = Ad (σ.val s) X := by
  constructor
  · intro h1 s X hX
    have h2 := LinearMap.congr_fun (congrFun h1 s) X
    rw [conjPi_apply] at h2
    simp only [opTuple, Module.End.mul_apply, orthProj_of_mem hX, orthProj_of_mem (hW h⁻¹ X hX)] at h2
    rw [Ad_mul, Ad_mul, h2]
  · intro h1
    ext1 s
    refine LinearMap.ext fun X => ?_
    rw [conjPi_apply]
    simp only [opTuple, Module.End.mul_apply]
    rw [orthProj_Ad hW, ← h1 s _ (orthProj_mem W X), Ad_mul, Ad_mul]

/-- **The motion test.** -/
theorem motionTest_of_dense [NeZero g] [CompactSpace G] {Λ : Subgroup (mcg g)} {ρ σ : Rep g G}
    (hmot : MotionTest σ) (hσ : CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ))
    (hZ : ZariskiDenseIn (MulAction.orbit Λ (CharSpace.mk ρ)) (connectedComponent (CharSpace.mk ρ))) :
    MotionTest ρ := by
  intro W hWs
  by_contra hcon
  push Not at hcon
  have hW := hWs.1.2
  obtain ⟨M, hM0, hM⟩ := exists_uniform_power hW ρ
  have hall : ∀ ψ : mcg g, SameCharOn W (twist ψ ^ M • ρ) ρ := fun ψ => hM ψ (hcon ψ)
  obtain ⟨ψ, hψ⟩ := hmot W hWs
  have : FiniteDimensional ℝ (Module.End ℝ (Mat n)) :=
    inferInstanceAs (FiniteDimensional ℝ (Mat n →ₗ[ℝ] Mat n))
  obtain ⟨q, hq, hinv, hne⟩ := exists_invariant_separating (G := G)
    (fun h => conjPi (Gen g) (Module.End ℝ (Mat n)) (Ad h) (Ad h⁻¹)) (vf_bilin _ vf_Ad vf_Ad_inv)
    (fun h k y => by
      ext1 s
      refine LinearMap.ext fun X => ?_
      simp only [conjPi_apply, Module.End.mul_apply, mul_inv_rev, Ad_mul])
    (fun y => by
      ext1 s
      refine LinearMap.ext fun X => ?_
      simp only [conjPi_apply, Module.End.mul_apply, inv_one, Ad_one])
    (y₀ := opTuple W (twist ψ ^ M • σ)) (y₁ := opTuple W σ)
    (fun h h1 => hψ M hM0 (sameCharOn_of_gen hW h ((opTuple_eq_iff hW _ _ h).mp h1)))
  have hreg : (fun τ : Rep g G => q (opTuple W τ)) ∈ reg g G := polyFun_subst (vf_opTuple W) hq
  obtain ⟨h, φ, -, h1⟩ := transfer hσ hZ (sub_mem (reg_mcg (twist ψ ^ M) hreg) hreg)
    (by simpa [sub_eq_zero] using hne)
  refine h1 ?_
  have h2 : SameCharOn W (twist ψ ^ M • h • φ • ρ) (h • φ • ρ) := by
    rw [smul_comm (twist ψ ^ M) h, ← mul_smul (twist ψ ^ M) φ, twist_conj, mul_smul]
    exact sameChar_trans hW (sameChar_trans hW (sameCharOn_conj h _) (sameChar_smul (hall _) φ))
      (sameChar_symm hW (sameCharOn_conj h _))
  obtain ⟨a, ha⟩ := h2
  have h3 := (opTuple_eq_iff hW (twist ψ ^ M • h • φ • ρ) (h • φ • ρ) a).mpr fun s X hX => by
    have h4 := ha (PresentedGroup.mk _ (FreeGroup.of s)) X hX
    rwa [Rep.ev_mk, Rep.ev_mk, Rep.hom_of, Rep.hom_of] at h4
  have h4 := hinv a (opTuple W (twist ψ ^ M • h • φ • ρ))
  rw [h3] at h4
  change q (opTuple W (twist ψ ^ M • h • φ • ρ)) - q (opTuple W (h • φ • ρ)) = 0
  rw [h4, sub_self]

end GoldmanDenseOrbits.Necessity
