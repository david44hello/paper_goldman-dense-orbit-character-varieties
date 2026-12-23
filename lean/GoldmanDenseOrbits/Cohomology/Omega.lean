-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Cohomology.Form
public import GoldmanDenseOrbits.Lie.Exponential

/-!
# The cocycle of a twist

Twisting by `exp (t X)` along the curve `a_1` has as derivative the cocycle with the value `Ad ρ(b_1) X`
on `b_1` and `0` on the other generators. Its product with a cocycle `v` is `-⟨X, v(a_1)⟩`, display (5).
Mapping classes carry this to all nonseparating curves.
-/

@[expose] public noncomputable section

open scoped commutatorElement
open Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

theorem Ad_star_Ad (a : G) (X : Mat n) : Ad a⁻¹ (Ad a X) = X := by
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

theorem Ad_inv_eq_of_fixed {a : G} {X : Mat n} (h : Ad a X = X) : Ad a⁻¹ X = X := by
  conv_lhs => rw [← h]
  exact Ad_star_Ad a X

theorem Ad_eq_of_mem_fixAlg {a : G} {X : Mat n} (hX : X ∈ fixAlg a) : Ad a X = X :=
  sub_eq_zero.mp (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hX).2)

/-! ### The cocycle -/

section Cocycle

variable [NeZero g] (σ : Rep g G)

/-- The cocycle on the free group with prescribed values on the generators. -/
theorem exists_free_cocycle (f : Gen g → Mat n) :
    ∃ b : FreeGroup (Gen g) → Mat n, (∀ s, b (.of s) = f s) ∧
      ∀ x y, b (x * y) = b x + Ad (σ.hom x) (b y) := by
  obtain ⟨b, h1, h2⟩ := exists_primitive (S := Gen g) (A := Mat n)
    (fun x => (Ad (σ.hom x)).toAddMonoidHom) (fun m => by simp)
    (fun x y m => by simp [Ad_mul]) (fun _ _ => 0) (fun _ => rfl) (fun _ _ _ => by simp) f
  exact ⟨b, h1, fun x y => by simpa using h2 x y⟩

variable {σ}

theorem free_cocycle_one {b : FreeGroup (Gen g) → Mat n}
    (hb : ∀ x y, b (x * y) = b x + Ad (σ.hom x) (b y)) : b 1 = 0 := by
  have h := hb 1 1
  rw [mul_one, map_one, Ad_one] at h
  simpa using h

theorem free_cocycle_inv {b : FreeGroup (Gen g) → Mat n}
    (hb : ∀ x y, b (x * y) = b x + Ad (σ.hom x) (b y)) (x : FreeGroup (Gen g)) :
    b x⁻¹ = - Ad (σ.hom x)⁻¹ (b x) := by
  have h := hb x⁻¹ x
  rw [inv_mul_cancel, free_cocycle_one hb, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The values of the twist cocycle on the generators. -/
def twistValue (σ : Rep g G) (X : Mat n) : Gen g → Mat n := fun s =>
  if s = (0, true) then Ad (σ.val (0, true)) X else 0

theorem free_cocycle_commutator {b : FreeGroup (Gen g) → Mat n}
    (hb : ∀ x y, b (x * y) = b x + Ad (σ.hom x) (b y)) {X : Mat n}
    (hX : Ad (σ.val (0, false)) X = X) (hs : ∀ s, b (.of s) = twistValue σ X s) (i : Fin g) :
    b ⁅genA i, genB i⁆ = 0 := by
  have hA : b (genA i) = 0 := by rw [genA, hs]; simp [twistValue]
  rw [commutatorElement_def, hb, hb, hb, free_cocycle_inv hb (genA i), free_cocycle_inv hb (genB i), hA]
  rcases eq_or_ne i 0 with rfl | hi
  · have hB : b (genB 0) = Ad (σ.val (0, true)) X := by rw [genB, hs]; simp [twistValue]
    have h1 : σ.hom (genA 0) = σ.val (0, false) := σ.hom_of _
    have h2 : σ.hom (genB 0) = σ.val (0, true) := σ.hom_of _
    simp only [hB, map_mul, map_inv, h1, h2, map_neg, Ad_mul, Ad_star_Ad, Ad_inv_eq_of_fixed hX,
      map_zero, neg_zero, add_zero, zero_add, add_neg_cancel]
  · have hB : b (genB i) = 0 := by rw [genB, hs]; simp [twistValue, hi]
    simp [hB]

/-- **The twist cocycle along `a_1`.** -/
theorem exists_twistCocycle (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {X : Mat n}
    (hX : X ∈ fixAlg (σ.val (0, false))) :
    ∃ u ∈ Z1 σ, ∀ s, u (PresentedGroup.of s) = twistValue σ X s := by
  have hXl : X ∈ lieAlg G := hX.1
  have hXf : Ad (σ.val (0, false)) X = X := Ad_eq_of_mem_fixAlg hX
  obtain ⟨b, hs, hb⟩ := exists_free_cocycle σ (twistValue σ X)
  -- the relator has value zero
  have hrel : b (relator g) = 0 := by
    have h : ∀ l : List (Fin g), b (l.map fun i => ⁅genA i, genB i⁆).prod = 0 := by
      intro l
      induction l with
      | nil => exact free_cocycle_one hb
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, hb, ih, free_cocycle_commutator hb hXf hs, map_zero, add_zero]
    exact h _
  -- so does its normal closure
  let K : Subgroup (FreeGroup (Gen g)) :=
    { carrier := {x | σ.hom x = 1 ∧ b x = 0}
      one_mem' := ⟨map_one _, free_cocycle_one hb⟩
      mul_mem' := by
        rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [map_mul, h1, h3, one_mul], by rw [hb, h2, h4, map_zero, add_zero]⟩
      inv_mem' := by
        rintro x ⟨h1, h2⟩
        exact ⟨by rw [map_inv, h1, inv_one], by rw [free_cocycle_inv hb, h2, map_zero, neg_zero]⟩ }
  have hK : K.Normal := ⟨by
    rintro x ⟨h1, h2⟩ w
    refine ⟨by rw [map_mul, map_mul, h1, mul_one, map_inv, mul_inv_cancel], ?_⟩
    have h3 := hb w w⁻¹
    rw [mul_inv_cancel, free_cocycle_one hb] at h3
    rw [hb, hb, h2, map_zero, add_zero, map_mul, h1, mul_one]
    exact h3.symm⟩
  have hle : Subgroup.normalClosure {relator g} ≤ K :=
    Subgroup.normalClosure_le_normal (singleton_subset_iff.mpr ⟨σ.hom_relator, hrel⟩)
  have hwell : ∀ x y : FreeGroup (Gen g), wordMk x = wordMk y → b x = b y := by
    intro x y hxy
    have h1 : wordMk (x⁻¹ * y) = 1 := by rw [wordMk_mul, wordMk_inv, hxy, inv_mul_cancel]
    have h2 : b (x⁻¹ * y) = 0 := (hle (PresentedGroup.mk_eq_one_iff.mp h1)).2
    have h3 := hb x (x⁻¹ * y)
    rw [mul_inv_cancel_left, h2, map_zero, add_zero] at h3
    exact h3.symm
  have hlie : ∀ x, b x ∈ lieAlg G := by
    intro x
    have hof : ∀ s, b (.of s) ∈ lieAlg G := fun s => by
      rw [hs, twistValue]
      split_ifs
      · exact Ad_mem_lieAlg hG _ _ hXl
      · exact Submodule.zero_mem _
    induction x using FreeGroup.induction_on with
    | one => rw [free_cocycle_one hb]; exact Submodule.zero_mem _
    | of s => exact hof s
    | inv_of s _ =>
      rw [free_cocycle_inv hb]
      exact Submodule.neg_mem _ (Ad_mem_lieAlg hG _ _ (hof s))
    | mul x y hx hy => rw [hb]; exact Submodule.add_mem _ hx (Ad_mem_lieAlg hG _ _ hy)
  choose r hr using wordMk_surjective (g := g)
  have hu : ∀ x, b (r (wordMk x)) = b x := fun x => hwell _ _ (hr _)
  refine ⟨fun q => b (r q), ⟨fun q => hlie _, fun p q => ?_⟩, fun s => (hu (.of s)).trans (hs s)⟩
  obtain ⟨x, rfl⟩ := wordMk_surjective p
  obtain ⟨y, rfl⟩ := wordMk_surjective q
  change b (r (wordMk x * wordMk y)) = b (r (wordMk x)) + Ad (σ.ev (wordMk x)) (b (r (wordMk y)))
  rw [← wordMk_mul, hu, hu, hu, hb, ev_mk]

theorem Z1_inv {ρ : Rep g G} {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (x : SurfaceGroup g) :
    u x⁻¹ = - Ad (ρ.ev x)⁻¹ (u x) := by
  have h := Z1_mul hu x⁻¹ x
  have h1 : ρ.ev x⁻¹ = (ρ.ev x)⁻¹ := map_inv ρ.toSurfaceGroupHom x
  rw [inv_mul_cancel, Z1_one hu, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **Display (5) along `a_1`.** -/
theorem omega_twist {X : Mat n} (hX : Ad (σ.val (0, false)) X = X)
    {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (hv : v ∈ Z1 σ)
    (hs : ∀ s, u (PresentedGroup.of s) = twistValue σ X s) :
    omega σ u v = - ip X (v (PresentedGroup.of (0, false))) := by
  obtain ⟨β, hβ⟩ := exists_prim hu hv
  have hfree : ∀ x y, u (wordMk (x * y)) = u (wordMk x) + Ad (σ.hom x) (u (wordMk y)) := fun x y => by
    rw [wordMk_mul, Z1_mul hu, ev_mk]
  have hcomm : ∀ i : Fin g, u (wordMk ⁅genA i, genB i⁆) = 0 :=
    free_cocycle_commutator (b := fun x => u (wordMk x)) hfree hX hs
  have hA : ∀ i : Fin g, u (wordMk (genA i)) = 0 := fun i => by
    refine (hs (i, false)).trans ?_
    simp [twistValue]
  have hAi : ∀ i : Fin g, u (wordMk (genA i)⁻¹) = 0 := fun i => by
    rw [wordMk_inv, Z1_inv hu, hA, map_zero, neg_zero]
  -- the primitive on one commutator
  have hβA : ∀ i, β (genA i)⁻¹ = - β (genA i) := fun i => by
    rw [hβ.inv hu, hA, ip_zero_left, sub_zero]
  have hval : ∀ i : Fin g, β ⁅genA i, genB i⁆ =
      if i = 0 then - ip X (v (PresentedGroup.of (0, false))) else 0 := by
    intro i
    rw [commutatorElement_def, hβ, hβ, hβ, hβ.inv hu (genB i), hβA]
    have hAB : u (wordMk (genA i * genB i)) = Ad (σ.hom (genA i)) (u (wordMk (genB i))) := by
      rw [hfree]; simp only [hA, zero_add]
    have hABA : u (wordMk (genA i * genB i * (genA i)⁻¹)) =
        Ad (σ.hom (genA i)) (u (wordMk (genB i))) := by
      rw [hfree]; simp only [hAi, map_zero, add_zero, hAB]
    rw [hAB, hABA, hA, ip_zero_left]
    split_ifs with hi
    · subst hi
      have hB : u (wordMk (genB 0)) = Ad (σ.val (0, true)) X := by
        refine (hs (0, true)).trans ?_
        simp [twistValue]
      have h1 : σ.hom (genA 0) = σ.val (0, false) := σ.hom_of _
      have h2 : σ.hom (genB 0) = σ.val (0, true) := σ.hom_of _
      have h3 : v (wordMk (genA 0)⁻¹) = - Ad (σ.val (0, false))⁻¹ (v (wordMk (genA 0))) := by
        rw [wordMk_inv, Z1_inv hv, ev_mk, h1]
      have h4 : ∀ Y, ip X (Ad (σ.val (0, false))⁻¹ Y) = ip X Y := fun Y => by
        conv_lhs => rw [← Ad_inv_eq_of_fixed hX, ip_Ad]
      simp only [ev_mk, map_mul σ.hom, map_inv σ.hom, h1, h2, hB, Ad_mul, ip_Ad, h3, ip_neg_right, h4]
      change _ = - ip X (v (wordMk (genA 0)))
      rw [← wordMk_inv]
      ring
    · have hB : u (wordMk (genB i)) = 0 := by
        refine (hs (i, true)).trans ?_
        simp [twistValue, hi]
      simp only [hB, map_zero, ip_zero_left]
      ring
  -- the sum over the handles
  have hsum : ∀ l : List (Fin g), β (l.map fun i => ⁅genA i, genB i⁆).prod =
      (l.map fun i => if i = 0 then - ip X (v (PresentedGroup.of (0, false))) else 0).sum := by
    intro l
    induction l with
    | nil => exact hβ.one hu
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, hβ, hcomm, ip_zero_left, ih, hval, List.map_cons,
        List.sum_cons, add_zero]
  have h := hsum (List.finRange g)
  change β (relator g) = _ at h
  rw [← hβ.value hu, h, ← Fin.sum_univ_def]
  simp

end Cocycle

/-! ### The derivative -/

/-- `f'` is the entrywise derivative of a family of matrices at `0`. -/
def HasMatDeriv (f : ℝ → Mat n) (f' : Mat n) : Prop :=
  ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0

theorem HasMatDeriv.mul {f k : ℝ → Mat n} {f' k' : Mat n} (hf : HasMatDeriv f f')
    (hk : HasMatDeriv k k') : HasMatDeriv (fun t => f t * k t) (f' * k 0 + f 0 * k') := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hf i l).fun_mul (hk l j)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

theorem HasMatDeriv.star {f : ℝ → Mat n} {f' : Mat n} (hf : HasMatDeriv f f') :
    HasMatDeriv (fun t => star (f t)) (star f') := by
  intro i j
  simp only [Matrix.star_apply]
  exact (hf j i).star

theorem hasMatDeriv_const (A : Mat n) : HasMatDeriv (fun _ => A) 0 := fun i j => by
  simpa using hasDerivAt_const (0 : ℝ) (A i j)

open scoped Matrix.Norms.Operator in
theorem hasMatDeriv_exp (X : Mat n) : HasMatDeriv (fun t => NormedSpace.exp (t • X)) X := by
  intro i j
  let L : Mat n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul X)

section Derivative

variable [NeZero g] {σ : Rep g G}

/-- The derivative of a family of representations with the twist values on the generators. -/
theorem hasMatDeriv_family (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) {X : Mat n}
    {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ)
    (hs : ∀ s, u (PresentedGroup.of s) = twistValue σ X s) (τ : ℝ → Rep g G)
    (hτ1 : ∀ t, ∃ e : G, toMat e = NormedSpace.exp (t • X) ∧
      (τ t).val = Function.update σ.val (0, true) (σ.val (0, true) * e)) (x : FreeGroup (Gen g)) :
    HasMatDeriv (fun t => toMat ((τ t).hom x)) (u (wordMk x) * toMat (σ.hom x)) := by
  have h0 : τ 0 = σ := by
    obtain ⟨e, he, hv⟩ := hτ1 0
    have h1 : e = 1 := by
      refine Subtype.ext (Subtype.ext ?_)
      refine he.trans ?_
      rw [zero_smul, NormedSpace.exp_zero]; rfl
    refine Rep.ext fun s => ?_
    rw [hv, h1, mul_one, Function.update_eq_self]
  have hof : ∀ s, HasMatDeriv (fun t => toMat ((τ t).hom (.of s)))
      (u (wordMk (.of s)) * toMat (σ.hom (.of s))) := by
    intro s
    have hus : u (wordMk (.of s)) = twistValue σ X s := hs s
    rw [hus]
    simp only [Rep.hom_of]
    rcases eq_or_ne s (0, true) with rfl | hne
    · have h1 : (fun t => toMat ((τ t).val (0, true))) =
          fun t => toMat (σ.val (0, true)) * NormedSpace.exp (t • X) := by
        funext t
        obtain ⟨e, he, hv⟩ := hτ1 t
        rw [hv, Function.update_self, toMat_mul, he]
      rw [h1]
      have h2 := (hasMatDeriv_const (toMat (σ.val (0, true)))).mul (hasMatDeriv_exp X)
      have h3 : twistValue σ X (0, true) * toMat (σ.val (0, true)) = toMat (σ.val (0, true)) * X := by
        rw [twistValue, if_pos rfl, Ad_apply, mul_assoc, star_mul_toMat, mul_one]
      rw [h3]
      simpa using h2
    · have h1 : (fun t => toMat ((τ t).val s)) = fun _ => toMat (σ.val s) := by
        funext t
        obtain ⟨e, he, hv⟩ := hτ1 t
        rw [hv, Function.update_of_ne hne]
      rw [h1, twistValue, if_neg hne, zero_mul]
      exact hasMatDeriv_const _
  induction x using FreeGroup.induction_on with
  | one =>
    simp only [map_one, wordMk_one, Z1_one hu, zero_mul]
    exact hasMatDeriv_const _
  | of s => exact hof s
  | inv_of s _ =>
    have h1 := (hof s).star
    have h3 : (fun t => toMat ((τ t).hom (.of s)⁻¹)) = fun t => star (toMat ((τ t).hom (.of s))) :=
      funext fun t => by rw [map_inv, toMat_inv]
    rw [h3, map_inv σ.hom, toMat_inv]
    have hskew : star (u (wordMk (.of s))) = - u (wordMk (.of s)) := star_eq_neg hG (hu.1 _)
    have h2 : u (wordMk (.of s)⁻¹) * star (toMat (σ.hom (.of s))) =
        star (u (wordMk (.of s)) * toMat (σ.hom (.of s))) := by
      rw [star_mul, hskew, wordMk_inv, Z1_inv hu, ev_mk, Ad_apply, toMat_inv, star_star, neg_mul,
        mul_assoc, toMat_mul_star, mul_one, mul_neg]
    rw [h2]
    exact h1
  | mul x y hx hy =>
    have h1 := hx.mul hy
    have h3 : (fun t => toMat ((τ t).hom (x * y))) =
        fun t => toMat ((τ t).hom x) * toMat ((τ t).hom y) :=
      funext fun t => by rw [map_mul, toMat_mul]
    rw [h3, map_mul σ.hom, toMat_mul]
    have h2 : u (wordMk (x * y)) * (toMat (σ.hom x) * toMat (σ.hom y)) =
        u (wordMk x) * toMat (σ.hom x) * toMat ((τ 0).hom y) +
          toMat ((τ 0).hom x) * (u (wordMk y) * toMat (σ.hom y)) := by
      rw [h0, wordMk_mul, Z1_mul hu, ev_mk, Ad_apply, add_mul]
      congr 1
      · rw [mul_assoc]
      · calc _ = toMat (σ.hom x) * u (wordMk y) * (star (toMat (σ.hom x)) * toMat (σ.hom x)) *
              toMat (σ.hom y) := by simp only [mul_assoc]
          _ = _ := by rw [star_mul_toMat, mul_one, mul_assoc]
    rw [h2]
    exact h1

end Derivative

/-- **Section 3 of the paper: the facts on cocycles and the form `ω`.** -/
theorem omegaStmt [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    OmegaStmt g G := by
  intro ρ
  refine ⟨finiteDimensional_Z1, ?_, fun u v => omega_antisymm u.2 v.2,
    fun φ u => pull_mem (ev_inv_smul φ ρ) u.2, fun φ u v => omega_pull (ev_inv_smul φ ρ) u.2 v.2, ?_⟩
  · rintro u ⟨X, -, hX⟩ v
    exact omega_left u.2 v.2 X hX
  · intro ψ X hX
    let σ : Rep g G := ψ⁻¹ • ρ
    have hσ : σ.val (0, false) = ρ.ev (curve ψ) := ofHom_ev ψ ρ
    rw [← hσ] at hX
    have hXf : Ad (σ.val (0, false)) X = X := Ad_eq_of_mem_fixAlg hX
    obtain ⟨u₀, hu₀, hs⟩ := exists_twistCocycle hG hX
    have hρσ : ∀ x, ρ.ev x = σ.ev (mcgAct ψ⁻¹ x) := fun x => by
      have h1 := ev_smul ψ σ x
      rwa [smul_inv_smul] at h1
    refine ⟨⟨_, pull_mem hρσ hu₀⟩, fun z hz x i j => ?_, fun v => ?_⟩
    · obtain ⟨w, hw⟩ := wordMk_surjective (mcgAct ψ⁻¹ x)
      let τ : ℝ → Rep g G := fun t => insertB σ (z t : G) (by
        rw [hσ]; exact (Subgroup.mem_centralizer_singleton_iff.mp (z t).2))
      have h1 := hasMatDeriv_family hG hu₀ hs τ (fun t => ⟨(z t : G), hz t, rfl⟩) w
      have h2 := h1.mul (hasMatDeriv_const (star (toMat (σ.hom w))))
      have h3 : u₀ (wordMk w) * toMat (σ.hom w) * star (toMat (σ.hom w)) + toMat ((τ 0).hom w) * 0 =
          u₀ (mcgAct ψ⁻¹ x) := by
        rw [mul_zero, add_zero, mul_assoc, toMat_mul_star, mul_one, hw]
      rw [h3] at h2
      have h4 : ∀ t, (twistBy ψ ρ (z t)).ev x = (τ t).hom w := fun t => by
        rw [← ev_mk, hw]
        exact ev_smul ψ (τ t) x
      have h5 : ρ.ev x = σ.hom w := by rw [hρσ, ← hw, ev_mk]
      simp only [h4, h5]
      exact h2 i j
    · have h1 := omega_pull (ev_inv_smul ψ ρ) (pull_mem hρσ hu₀) v.2
      rw [← h1]
      have h2 : (fun x => u₀ (mcgAct ψ⁻¹ (mcgAct ψ x))) = u₀ := by
        funext x
        have h3 := mcgAct_mcgAct_inv ψ⁻¹ x
        rw [inv_inv] at h3
        rw [h3]
      change omega σ (fun x => u₀ (mcgAct ψ⁻¹ (mcgAct ψ x))) (fun x => v.1 (mcgAct ψ x)) = _
      rw [h2, omega_twist hXf hu₀ (pull_mem (ev_inv_smul ψ ρ) v.2) hs]
      congr 2
      exact congrArg v.1 (mcgAct_mk ψ (genA 0))

end GoldmanDenseOrbits
