-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.CyclicLie
public import GoldmanDenseOrbits.Main.Plan

/-!
# Cocycles: generators, limits, and the cocycle of a twist

* A property of elements of the surface group that holds for the images under a mapping class of the
  standard generators, and is stable under products and inverses, holds for all elements.
* A family of cocycles for convergent representations converges as soon as it converges on generators.
* The values of a twisted representation and of the twist cocycle on the generators adapted to the curve.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- The images of the standard generators under a mapping class. -/
def gen (ψ : mcg g) (s : Gen g) : SurfaceGroup g :=
  PresentedGroup.mk {relator g} ((ψ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s))

theorem gen_one (s : Gen g) : gen (1 : mcg g) s = PresentedGroup.of s := rfl

/-- Induction over the generators `gen ψ s`. -/
theorem gen_induction (ψ : mcg g) {p : SurfaceGroup g → Prop} (h1 : p 1)
    (hmul : ∀ x y, p x → p y → p (x * y)) (hinv : ∀ x, p x → p x⁻¹) (hgen : ∀ s, p (gen ψ s))
    (x : SurfaceGroup g) : p x := by
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨z, rfl⟩ := (ψ : MulAut (FreeGroup (Gen g))).surjective y
  induction z using FreeGroup.induction_on with
  | one => simpa using h1
  | of s => exact hgen s
  | inv_of s h => simpa using hinv _ h
  | mul a b ha hb => simpa using hmul _ _ ha hb

theorem ev_mul (σ : Rep g G) (x y : SurfaceGroup g) : σ.ev (x * y) = σ.ev x * σ.ev y :=
  map_mul σ.toSurfaceGroupHom x y

theorem ev_one (σ : Rep g G) : σ.ev 1 = 1 := map_one σ.toSurfaceGroupHom

theorem ev_inv (σ : Rep g G) (x : SurfaceGroup g) : σ.ev x⁻¹ = (σ.ev x)⁻¹ :=
  map_inv σ.toSurfaceGroupHom x

theorem ev_mk (σ : Rep g G) (y : FreeGroup (Gen g)) :
    σ.ev (PresentedGroup.mk {relator g} y) = σ.hom y := σ.toSurfaceGroupHom_mk y

theorem ev_of (σ : Rep g G) (s : Gen g) : σ.ev (PresentedGroup.of s) = σ.val s := by
  rw [← σ.hom_of s]; exact ev_mk σ _

theorem continuous_ev (x : SurfaceGroup g) : Continuous fun σ : Rep g G => σ.ev x := by
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
  simp only [ev_mk]
  exact Rep.continuous_hom y

/-- Representations that agree on the generators `gen ψ s` are equal. -/
theorem rep_ext_gen (ψ : mcg g) {σ τ : Rep g G} (h : ∀ s, σ.ev (gen ψ s) = τ.ev (gen ψ s)) : σ = τ := by
  have h1 : ∀ x, σ.ev x = τ.ev x := gen_induction ψ (by rw [ev_one, ev_one])
    (fun x y hx hy => by rw [ev_mul, ev_mul, hx, hy]) (fun x hx => by rw [ev_inv, ev_inv, hx]) h
  exact Rep.ext fun s => by rw [← ev_of, ← ev_of, h1]

theorem ev_smul (h : G) (σ : Rep g G) (x : SurfaceGroup g) : (h • σ).ev x = h * σ.ev x * h⁻¹ := by
  obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [ev_mk, ev_mk, Rep.hom_conj]

/-! ### Cocycles -/

section Cocycles

variable {σ : Rep g G}

theorem z1_mem {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (x) : u x ∈ lieAlg G := hu.1 x

theorem z1_mul {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (x y) :
    u (x * y) = u x + Ad (σ.ev x) (u y) := hu.2 x y

theorem z1_one {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) : u 1 = 0 := by
  have h := z1_mul hu 1 1
  rw [mul_one, ev_one, Ad_one] at h
  exact left_eq_add.mp h

theorem z1_inv {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (x) :
    u x⁻¹ = -Ad (σ.ev x)⁻¹ (u x) := by
  have h := z1_mul hu x⁻¹ x
  rw [inv_mul_cancel, z1_one hu, ev_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Cocycles that agree on the generators `gen ψ s` are equal. -/
theorem z1_ext (ψ : mcg g) {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (hv : v ∈ Z1 σ)
    (h : ∀ s, u (gen ψ s) = v (gen ψ s)) : u = v :=
  funext <| gen_induction ψ (by rw [z1_one hu, z1_one hv])
    (fun x y hx hy => by rw [z1_mul hu, z1_mul hv, hx, hy])
    (fun x hx => by rw [z1_inv hu, z1_inv hv, hx]) h

theorem continuous_Ad : Continuous fun p : G × Mat n => Ad p.1 p.2 := by
  simp only [Ad_apply]
  have h : Continuous fun p : G × Mat n => toMat p.1 := continuous_toMat.comp continuous_fst
  exact (h.matrix_mul continuous_snd).matrix_mul h.star

theorem tendsto_Ad {T : Type*} {l : Filter T} {h : T → G} {h₀ : G} {X : T → Mat n} {X₀ : Mat n}
    (hh : Tendsto h l (𝓝 h₀)) (hX : Tendsto X l (𝓝 X₀)) :
    Tendsto (fun t => Ad (h t) (X t)) l (𝓝 (Ad h₀ X₀)) := by
  simp only [Ad_apply]
  have h1 : Tendsto (fun t => toMat (h t)) l (𝓝 (toMat h₀)) :=
    (continuous_toMat.tendsto h₀).comp hh
  exact (h1.mul hX).mul h1.star

/-- **Limits of cocycles.** -/
theorem exists_limit_cocycle {T : Type*} {l : Filter T} [l.NeBot] {σt : T → Rep g G}
    (hσ : Tendsto σt l (𝓝 σ)) {u : T → SurfaceGroup g → Mat n} (hu : ∀ᶠ t in l, u t ∈ Z1 (σt t))
    (ψ : mcg g) {v : Gen g → Mat n} (hv : ∀ s, Tendsto (fun t => u t (gen ψ s)) l (𝓝 (v s))) :
    ∃ u₀ ∈ Z1 σ, (∀ x, Tendsto (fun t => u t x) l (𝓝 (u₀ x))) ∧ ∀ s, u₀ (gen ψ s) = v s := by
  have hev : ∀ x, Tendsto (fun t => (σt t).ev x) l (𝓝 (σ.ev x)) := fun x =>
    ((continuous_ev x).tendsto σ).comp hσ
  have h1 : ∀ x, ∃ X, Tendsto (fun t => u t x) l (𝓝 X) := by
    refine gen_induction ψ ⟨0, ?_⟩ ?_ ?_ fun s => ⟨_, hv s⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu] with t ht using (z1_one ht).symm
    · rintro x y ⟨X, hX⟩ ⟨Y, hY⟩
      refine ⟨X + Ad (σ.ev x) Y, (hX.add (tendsto_Ad (hev x) hY)).congr' ?_⟩
      filter_upwards [hu] with t ht using (z1_mul ht x y).symm
    · rintro x ⟨X, hX⟩
      refine ⟨-Ad (σ.ev x)⁻¹ X, (tendsto_Ad (hev x).inv hX).neg.congr' ?_⟩
      filter_upwards [hu] with t ht using (z1_inv ht x).symm
  choose u₀ hu₀ using h1
  refine ⟨u₀, ⟨fun x => ?_, fun x y => ?_⟩, hu₀, fun s => tendsto_nhds_unique (hu₀ _) (hv s)⟩
  · refine (Submodule.closed_of_finiteDimensional (lieAlg G)).mem_of_tendsto (hu₀ x) ?_
    filter_upwards [hu] with t ht using z1_mem ht x
  · refine tendsto_nhds_unique (hu₀ (x * y)) ((hu₀ x).add (tendsto_Ad (hev x) (hu₀ y)) |>.congr' ?_)
    filter_upwards [hu] with t ht using (z1_mul ht x y).symm

end Cocycles

/-! ### Twisted representations -/

section Twist

variable [NeZero g]

omit [NeZero g] in
theorem smul_ev_gen (ψ : mcg g) (σ : Rep g G) (s : Gen g) : (ψ⁻¹ • σ).val s = σ.ev (gen ψ s) := by
  rw [← Rep.hom_of, Rep.hom_mcg, inv_inv]
  exact (ev_mk σ _).symm

theorem curve_eq_gen (ψ : mcg g) : curve ψ = gen ψ (0, false) := rfl

theorem curveB_eq_gen (ψ : mcg g) : curveB ψ = gen ψ (0, true) := rfl

/-- The values of a twisted representation on the generators adapted to the curve. -/
theorem twistBy_ev_gen (ψ : mcg g) (σ : Rep g G) (z : Subgroup.centralizer {σ.ev (curve ψ)})
    (s : Gen g) : (twistBy ψ σ z).ev (gen ψ s) =
      if s = (0, true) then σ.ev (curveB ψ) * z else σ.ev (gen ψ s) := by
  rw [← smul_ev_gen, twistBy, smul_smul, inv_mul_cancel, one_smul]
  simp only [insertB]
  split_ifs with h
  · rw [h, Function.update_self, smul_ev_gen]; rfl
  · rw [Function.update_of_ne h, smul_ev_gen]

/-- Twisting by the identity does nothing. -/
theorem twistBy_one (ψ : mcg g) (σ : Rep g G) : twistBy ψ σ 1 = σ := by
  refine rep_ext_gen ψ fun s => ?_
  rw [twistBy_ev_gen]
  split_ifs with h
  · rw [h, curveB_eq_gen]; simp
  · rfl

theorem zpow_mem_centralizer (h : G) (k : ℤ) : h ^ k ∈ Subgroup.centralizer ({h} : Set G) :=
  Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl h).zpow_left k)

/-- Powers of the Dehn twist are twists by powers of the holonomy. -/
theorem twist_pow_smul (ψ : mcg g) (σ : Rep g G) (k : ℕ) :
    twist ψ ^ k • σ = twistBy ψ σ ⟨σ.ev (curve ψ) ^ (-(k : ℤ)), zpow_mem_centralizer _ _⟩ := by
  have h1 : ∀ (a : Rep g G) (k : ℕ) (s : Gen g), ((twistA 0 : mcg g) ^ k • a).val s =
      if s = (0, true) then a.val (0, true) * a.val (0, false) ^ (-(k : ℤ)) else a.val s := by
    intro a k
    induction k with
    | zero => intro s; split_ifs with h <;> simp [h]
    | succ k ih =>
      intro s
      rw [pow_succ', mul_smul, ← Rep.hom_of, Rep.hom_mcg]
      have h2 : (((twistA 0 : mcg g)⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) (FreeGroup.of s) =
          Function.update FreeGroup.of (0, true) (genB 0 * (genA 0)⁻¹) s := by
        change FreeGroup.lift _ (FreeGroup.of s) = _
        rw [FreeGroup.lift_apply_of]
      rw [h2]
      split_ifs with h
      · rw [h, Function.update_self, map_mul, map_inv, genA, genB, Rep.hom_of, Rep.hom_of, ih, ih,
          ite_eq_left rfl, ite_eq_right (by simp), mul_assoc]
        congr 1
        rw [← _root_.zpow_neg_one, ← _root_.zpow_add]
        congr 1
        push_cast; ring
      · rw [Function.update_of_ne h, Rep.hom_of, ih, ite_eq_right h]
  refine rep_ext_gen ψ fun s => ?_
  rw [twistBy_ev_gen, ← smul_ev_gen, twist, conj_pow, mul_smul, mul_smul, smul_smul ψ⁻¹ ψ,
    inv_mul_cancel, one_smul, h1, smul_ev_gen, smul_ev_gen, smul_ev_gen]
  rfl

/-! ### The cocycle of a twist -/

section Commute

open scoped Matrix.Norms.Operator

theorem mul_exp_comm {A X : Mat n} (h : A * X = X * A) (s : ℝ) :
    A * NormedSpace.exp (s • X) = NormedSpace.exp (s • X) * A :=
  ((show Commute A X from h).smul_right s).exp_right

end Commute

omit [NeZero g] in
theorem Ad_eq_self_iff {h : G} {X : Mat n} : Ad h X = X ↔ toMat h * X = X * toMat h := by
  rw [Ad_apply]
  constructor
  · intro h1
    calc toMat h * X = toMat h * X * (star (toMat h) * toMat h) := by rw [star_mul_toMat, mul_one]
      _ = (toMat h * X * star (toMat h)) * toMat h := by simp only [mul_assoc]
      _ = _ := by rw [h1]
  · intro h1
    rw [h1, mul_assoc, toMat_mul_star, mul_one]

omit [NeZero g] in
theorem mem_fixAlg {h : G} {X : Mat n} : X ∈ fixAlg h ↔ X ∈ lieAlg G ∧ Ad h X = X := by
  simp [fixAlg, sub_eq_zero]

/-- The path of gluing parameters `exp (t X)`. -/
theorem exists_exp_centralizer (hL : LieFacts G) {h : G} {X : Mat n} (hX : X ∈ fixAlg h) :
    ∃ z : ℝ → Subgroup.centralizer ({h} : Set G),
      ∀ t, toMat (z t : G) = NormedSpace.exp (t • X) := by
  have h1 := mem_fixAlg.mp hX
  choose z hz using (hL.mem_iff X).mp h1.1
  refine ⟨fun t => ⟨z t, Subgroup.mem_centralizer_singleton_iff.mpr (toMat_injective ?_)⟩, hz⟩
  rw [toMat_mul, toMat_mul, hz]
  exact (mul_exp_comm (Ad_eq_self_iff.mp h1.2) t).symm

/-- **The twist cocycle**, with its values on the generators adapted to the curve. -/
theorem exists_twist_cocycle (hL : LieFacts G) {σ : Rep g G} (hO : OmegaFacts σ) (ψ : mcg g)
    {X : Mat n} (hX : X ∈ fixAlg (σ.ev (curve ψ))) :
    ∃ u ∈ Z1 σ, (∀ s, u (gen ψ s) = if s = (0, true) then Ad (σ.ev (curveB ψ)) X else 0) ∧
      (∀ v ∈ Z1 σ, omega σ u v = -ip X (v (curve ψ))) ∧
      ∀ z : ℝ → Subgroup.centralizer ({σ.ev (curve ψ)} : Set G),
        (∀ t, toMat (z t : G) = NormedSpace.exp (t • X)) → ∀ x,
          HD (fun t => toMat ((twistBy ψ σ (z t)).ev x) * star (toMat (σ.ev x))) (u x) 0 := by
  obtain ⟨u, hu1, hu2⟩ := hO.twist ψ X hX
  refine ⟨u.1, u.2, fun s => ?_, fun v hv => hu2 ⟨v, hv⟩, fun z hz x i j => hu1 z hz x i j⟩
  obtain ⟨z, hz⟩ := exists_exp_centralizer hL hX
  have h1 : HD (fun t => toMat ((twistBy ψ σ (z t)).ev (gen ψ s)) * star (toMat (σ.ev (gen ψ s))))
      (u.1 (gen ψ s)) 0 := fun i j => hu1 z hz _ i j
  refine h1.unique ?_
  split_ifs with h
  · subst h
    have h2 := ((HD.exp X).const_mul (toMat (σ.ev (curveB ψ)))).mul_const
      (star (toMat (σ.ev (curveB ψ))))
    refine h2.congr (Eventually.of_forall fun t => ?_)
    rw [twistBy_ev_gen, ite_eq_left rfl, toMat_mul, hz, curveB_eq_gen]
  · refine (HD.const 1).congr (Eventually.of_forall fun t => ?_)
    rw [twistBy_ev_gen, ite_eq_right h, toMat_mul_star]

end Twist

end GoldmanDenseOrbits.Positive
