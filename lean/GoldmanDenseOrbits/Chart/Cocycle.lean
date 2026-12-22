-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# The derivative of the relation

A vector `u` at every generator extends to a cocycle `fc b u` on the free group along a tuple `b` in `G`.
Its value at the relator is the derivative of the relation. The image of this map is the orthogonal
complement `ssAlg G` of the centre in `𝔤` as soon as only the centre of `𝔤` is fixed by all `Ad (b s)`.
So the dimensions of the cocycles and of the cohomology are constant on the top stratum.
-/

@[expose] public noncomputable section

open scoped commutatorElement
open Set

namespace GoldmanDenseOrbits.Chart

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Affine extension -/

/-- Pairs of a matrix and a group element, with the product of affine maps. -/
@[ext] structure Aff (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) where
  /-- The translation part. -/
  v : Mat n
  /-- The linear part. -/
  h : G

namespace Aff

instance : Mul (Aff G) := ⟨fun x y => ⟨x.v + Ad x.h y.v, x.h * y.h⟩⟩
instance : One (Aff G) := ⟨⟨0, 1⟩⟩
instance : Inv (Aff G) := ⟨fun x => ⟨-Ad x.h⁻¹ x.v, x.h⁻¹⟩⟩

@[simp] theorem mul_v (x y : Aff G) : (x * y).v = x.v + Ad x.h y.v := rfl
@[simp] theorem mul_h (x y : Aff G) : (x * y).h = x.h * y.h := rfl
@[simp] theorem one_v : (1 : Aff G).v = 0 := rfl
@[simp] theorem one_h : (1 : Aff G).h = 1 := rfl
@[simp] theorem inv_v (x : Aff G) : x⁻¹.v = -Ad x.h⁻¹ x.v := rfl
@[simp] theorem inv_h (x : Aff G) : x⁻¹.h = x.h⁻¹ := rfl

instance : Group (Aff G) := Group.ofLeftAxioms
  (fun x y z => by ext1 <;> simp [Ad_mul, add_assoc, mul_assoc])
  (fun x => by ext1 <;> simp)
  (fun x => by ext1 <;> simp)

/-- The linear part is a homomorphism. -/
def hHom : Aff G →* G where
  toFun := h
  map_one' := rfl
  map_mul' _ _ := rfl

end Aff

/-- The cocycle on the free group along the tuple `b` with the value `u s` at the generator `s`. -/
def fc {S : Type*} (b : S → G) (u : S → Mat n) (w : FreeGroup S) : Mat n :=
  (FreeGroup.lift (fun s => (⟨u s, b s⟩ : Aff G)) w).v

section FC

variable {S : Type*} (b : S → G) (u : S → Mat n)

theorem lift_aff_h (w : FreeGroup S) :
    (FreeGroup.lift (fun s => (⟨u s, b s⟩ : Aff G)) w).h = FreeGroup.lift b w := by
  have h : Aff.hHom.comp (FreeGroup.lift (fun s => (⟨u s, b s⟩ : Aff G))) = FreeGroup.lift b := by
    ext s; simp [Aff.hHom]
  exact DFunLike.congr_fun h w

@[simp] theorem fc_one : fc b u 1 = 0 := by simp [fc]

@[simp] theorem fc_of (s : S) : fc b u (FreeGroup.of s) = u s := by simp [fc]

theorem fc_mul (x y : FreeGroup S) :
    fc b u (x * y) = fc b u x + Ad (FreeGroup.lift b x) (fc b u y) := by
  simp only [fc, map_mul, Aff.mul_v, lift_aff_h]

theorem fc_inv (x : FreeGroup S) : fc b u x⁻¹ = -Ad (FreeGroup.lift b x)⁻¹ (fc b u x) := by
  simp only [fc, map_inv, Aff.inv_v, lift_aff_h]

/-- The extension of `u` to a cocycle is linear in `u`. -/
def fcL (w : FreeGroup S) : (S → Mat n) →ₗ[ℝ] Mat n where
  toFun u := fc b u w
  map_add' u u' := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of s => simp
    | inv_of s h => simp only [fc_inv, h, map_add]; abel
    | mul x y hx hy => simp only [fc_mul, hx, hy, map_add]; abel
  map_smul' r u := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of s => simp
    | inv_of s h => simp only [fc_inv, h, map_smul, smul_neg, RingHom.id_apply]
    | mul x y hx hy => simp only [fc_mul, hx, hy, map_smul, smul_add, RingHom.id_apply]

@[simp] theorem fcL_apply (w : FreeGroup S) : fcL b w u = fc b u w := rfl

variable {b u}

theorem fc_mem (hL : LieFacts G) (hu : ∀ s, u s ∈ lieAlg G) (w : FreeGroup S) :
    fc b u w ∈ lieAlg G := by
  induction w using FreeGroup.induction_on with
  | one => rw [fc_one]; exact Submodule.zero_mem _
  | of s => rw [fc_of]; exact hu s
  | inv_of s h => rw [fc_inv]; exact Submodule.neg_mem _ (hL.ad_mem _ _ h)
  | mul x y hx hy => rw [fc_mul]; exact Submodule.add_mem _ hx (hL.ad_mem _ _ hy)

/-- The cocycle of a vector: the derivative of conjugation. -/
theorem fc_coboundary (X : Mat n) (w : FreeGroup S) :
    fc b (fun s => Ad (b s) X - X) w = Ad (FreeGroup.lift b w) X - X := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of s => simp
  | inv_of s h =>
    rw [fc_inv, h, map_sub, ← Ad_mul, map_inv, inv_mul_cancel, Ad_one]; abel
  | mul x y hx hy =>
    rw [fc_mul, hx, hy, map_sub, map_mul, Ad_mul]; abel

end FC

/-! ### The complement of the centre -/

theorem ip_add_right (X Y Z : Mat n) : ip X (Y + Z) = ip X Y + ip X Z := by
  rw [ip_comm, ip_add_left, ip_comm Y, ip_comm Z]

theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y := by
  rw [ip_comm, ip_smul_left, ip_comm]

@[simp] theorem ip_zero_left (X : Mat n) : ip 0 X = 0 := by simp [ip]

theorem ip_neg_left (X Y : Mat n) : ip (-X) Y = -ip X Y := by simp [ip]

theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by
  rw [sub_eq_add_neg, ip_add_left, ip_neg_left]; ring

theorem ip_sub_right (X Y Z : Mat n) : ip X (Y - Z) = ip X Y - ip X Z := by
  rw [ip_comm, ip_sub_left, ip_comm Y, ip_comm Z]

/-- Moving the adjoint action to the other side. -/
theorem ip_Ad_left (h : G) (X Y : Mat n) : ip (Ad h X) Y = ip X (Ad h⁻¹ Y) := by
  rw [← ip_Ad h⁻¹, ← Ad_mul, inv_mul_cancel, Ad_one]

theorem Ad_inv_Ad (h : G) (X : Mat n) : Ad h⁻¹ (Ad h X) = X := by
  rw [← Ad_mul, inv_mul_cancel, Ad_one]

theorem Ad_Ad_inv (h : G) (X : Mat n) : Ad h (Ad h⁻¹ X) = X := by
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

variable (G) in
/-- The orthogonal complement of the centre in the Lie algebra. -/
def ssAlg : Submodule ℝ (Mat n) where
  carrier := {X | X ∈ lieAlg G ∧ ∀ Z ∈ centreAlg G, ip X Z = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun Z _ => ip_zero_left Z⟩
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨Submodule.add_mem _ h1 h3, fun Z hZ => by rw [ip_add_left, h2 Z hZ, h4 Z hZ, add_zero]⟩
  smul_mem' := by
    rintro r X ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ r h1, fun Z hZ => by rw [ip_smul_left, h2 Z hZ, mul_zero]⟩

theorem mem_ssAlg {X : Mat n} : X ∈ ssAlg G ↔ X ∈ lieAlg G ∧ ∀ Z ∈ centreAlg G, ip X Z = 0 := Iff.rfl

theorem ssAlg_le : ssAlg G ≤ lieAlg G := fun _ h => h.1

theorem centreAlg_le : centreAlg G ≤ lieAlg G := inf_le_left

theorem mem_centreAlg {X : Mat n} : X ∈ centreAlg G ↔ X ∈ lieAlg G ∧ ∀ h : G, Ad h X = X := by
  simp only [centreAlg, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]

/-- Only zero is both central and orthogonal to the centre. -/
theorem eq_zero_of_mem_ssAlg {X : Mat n} (h : X ∈ ssAlg G) (h' : X ∈ centreAlg G) : X = 0 :=
  ip_self_eq_zero.mp (h.2 X h')

/-- Every vector of the Lie algebra is the sum of a central one and one orthogonal to the centre. -/
theorem exists_decomp {X : Mat n} (hX : X ∈ lieAlg G) :
    ∃ Z ∈ centreAlg G, ∃ Y ∈ ssAlg G, X = Y + Z :=
  ⟨orthProj (centreAlg G) X, orthProj_mem _ X, X - orthProj (centreAlg G) X,
    ⟨Submodule.sub_mem _ hX (centreAlg_le (orthProj_mem _ X)), fun _ hZ => ip_sub_orthProj _ X hZ⟩,
    by abel⟩

/-- The value of a cocycle at the relator is orthogonal to the centre. -/
theorem fc_relator_mem (hL : LieFacts G) (b : Gen g → G) {u : Gen g → Mat n}
    (hu : ∀ s, u s ∈ lieAlg G) : fc b u (relator g) ∈ ssAlg G := by
  refine ⟨fc_mem hL hu _, fun Z hZ => ?_⟩
  have hZ' := (mem_centreAlg.mp hZ).2
  let f : FreeGroup (Gen g) →* Multiplicative ℝ :=
    { toFun := fun w => Multiplicative.ofAdd (ip (fc b u w) Z)
      map_one' := by simp
      map_mul' := fun x y => by
        rw [fc_mul, ip_add_left, ip_Ad_left, hZ', ofAdd_add] }
  have h1 : f (relator g) = 1 := by
    rw [relator, map_list_prod, List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    change f ⁅genA i, genB i⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact h1

/-! ### Tuples with small centralizer -/

/-- Only central elements commute with the tuple. -/
def IsTop {S : Type*} (b : S → G) : Prop := ∀ h : G, (∀ s, h * b s = b s * h) → h ∈ Subgroup.center G

/-- Only the centre of the Lie algebra is fixed by the tuple. -/
def IsInfTop {S : Type*} (b : S → G) : Prop :=
  ∀ X ∈ lieAlg G, (∀ s, Ad (b s) X = X) → X ∈ centreAlg G

/-- The commutator of one handle. -/
theorem fc_commutator (b : Gen g → G) (u : Gen g → Mat n) (i : Fin g) :
    fc b u ⁅genA i, genB i⁆ = u (i, false) + Ad (b (i, false)) (u (i, true)) -
      Ad (b (i, false) * b (i, true) * (b (i, false))⁻¹) (u (i, false)) -
      Ad ⁅b (i, false), b (i, true)⁆ (u (i, true)) := by
  simp only [commutatorElement_def, fc_mul, fc_inv, genA, genB, fc_of, map_mul, map_inv,
    FreeGroup.lift_apply_of, map_neg, Ad_mul]
  abel

/-- A vector orthogonal to the derivative of one commutator is fixed by both elements. -/
theorem fixed_of_commutator (hL : LieFacts G) (p q : G) {X : Mat n} (hX : X ∈ lieAlg G)
    (h : ∀ α ∈ lieAlg G, ∀ β ∈ lieAlg G,
      ip (α + Ad p β - Ad (p * q * p⁻¹) α - Ad ⁅p, q⁆ β) X = 0) : Ad p X = X ∧ Ad q X = X := by
  -- vectors of the Lie algebra are separated by the inner product
  have hsep : ∀ Y ∈ lieAlg G, ∀ Z ∈ lieAlg G, (∀ α ∈ lieAlg G, ip α Y = ip α Z) → Y = Z := by
    intro Y hY Z hZ h1
    have h2 := h1 (Y - Z) (Submodule.sub_mem _ hY hZ)
    rw [← sub_eq_zero, ← ip_self_eq_zero, ip_sub_right, h2, sub_self]
  have h1 : Ad (p * q * p⁻¹)⁻¹ X = X := by
    refine (hsep _ hX _ (hL.ad_mem _ _ hX) fun α hα => ?_).symm
    have h2 := h α hα 0 (Submodule.zero_mem _)
    simp only [map_zero, add_zero, sub_zero, ip_sub_left, ip_Ad_left] at h2
    linarith
  have h3 : Ad p⁻¹ X = Ad ⁅p, q⁆⁻¹ X := by
    refine hsep _ (hL.ad_mem _ _ hX) _ (hL.ad_mem _ _ hX) fun β hβ => ?_
    have h2 := h 0 (Submodule.zero_mem _) β hβ
    simp only [map_zero, zero_add, sub_zero, ip_sub_left, ip_Ad_left] at h2
    linarith
  have h4 : Ad p⁻¹ X = Ad q X := by
    rw [h3, show ⁅p, q⁆⁻¹ = q * (p * q * p⁻¹)⁻¹ by rw [commutatorElement_def]; group, Ad_mul, h1]
  have h5 : Ad q (Ad p⁻¹ X) = Ad p⁻¹ X := by
    have h6 : Ad (p * q * p⁻¹) X = X := by
      conv_lhs => rw [← h1]
      exact Ad_Ad_inv _ _
    calc Ad q (Ad p⁻¹ X) = Ad p⁻¹ (Ad (p * q * p⁻¹) X) := by
          rw [← Ad_mul, ← Ad_mul]; congr 2; group
      _ = _ := by rw [h6]
  have h7 : Ad p⁻¹ X = X := by
    rw [← Ad_inv_Ad q (Ad p⁻¹ X), h5, h4, Ad_inv_Ad]
  exact ⟨by conv_lhs => rw [← h7]
            exact Ad_Ad_inv _ _, by rw [← h4, h7]⟩

/-- A cocycle that vanishes at the generators of the handles in `l` vanishes on their commutators. -/
theorem fc_prod_eq_zero (b : Gen g → G) (u : Gen g → Mat n) (l : List (Fin g))
    (h : ∀ i ∈ l, u (i, false) = 0 ∧ u (i, true) = 0) :
    fc b u (l.map fun i => ⁅genA i, genB i⁆).prod = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h1 := h i List.mem_cons_self
    rw [List.map_cons, List.prod_cons, fc_mul, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      fc_commutator, h1.1, h1.2]
    simp

/-- A vector orthogonal to the derivative of a product of handles is fixed by the handles. -/
theorem fixed_of_orthogonal (hL : LieFacts G) (b : Gen g → G) {X : Mat n} (hX : X ∈ lieAlg G)
    (l : List (Fin g)) (hl : l.Nodup)
    (h : ∀ u : Gen g → Mat n, (∀ s, u s ∈ lieAlg G) →
      ip (fc b u (l.map fun i => ⁅genA i, genB i⁆).prod) X = 0) :
    ∀ i ∈ l, Ad (b (i, false)) X = X ∧ Ad (b (i, true)) X = X := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    -- the first handle
    have h1 : ∀ u : Gen g → Mat n, (∀ s, u s ∈ lieAlg G) → ip (fc b u ⁅genA i, genB i⁆) X = 0 := by
      intro u hu
      let u' : Gen g → Mat n := fun s => if s.1 = i then u s else 0
      have hu' : ∀ s, u' s ∈ lieAlg G := fun s => by
        simp only [u']; split_ifs
        · exact hu s
        · exact Submodule.zero_mem _
      have h2 := h u' hu'
      rw [List.map_cons, List.prod_cons, fc_mul, fc_prod_eq_zero b u' l fun j hj => by
        have hji : j ≠ i := fun e => hl.1 (e ▸ hj)
        simp [u', hji], map_zero, add_zero] at h2
      have h3 : fc b u' ⁅genA i, genB i⁆ = fc b u ⁅genA i, genB i⁆ := by
        rw [fc_commutator, fc_commutator]; simp [u']
      rwa [h3] at h2
    have hfix := fixed_of_commutator hL (b (i, false)) (b (i, true)) hX fun α hα β hβ => by
      have h2 := h1 (fun s => if s.2 then β else α) fun s => by
        split_ifs
        · exact hβ
        · exact hα
      rw [fc_commutator] at h2
      simpa using h2
    -- the other handles
    have hrest : ∀ j ∈ l, Ad (b (j, false)) X = X ∧ Ad (b (j, true)) X = X := by
      refine ih hl.2 fun u hu => ?_
      have h2 := h u hu
      rw [List.map_cons, List.prod_cons, fc_mul, ip_add_left, h1 u hu, zero_add, ip_Ad_left] at h2
      have h3 : Ad (FreeGroup.lift b ⁅genA i, genB i⁆) X = X := by
        have hA : Ad (b (i, false))⁻¹ X = X := by
          conv_lhs => rw [← hfix.1]
          exact Ad_inv_Ad _ _
        have hB : Ad (b (i, true))⁻¹ X = X := by
          conv_lhs => rw [← hfix.2]
          exact Ad_inv_Ad _ _
        rw [map_commutatorElement, commutatorElement_def]
        simp only [genA, genB, FreeGroup.lift_apply_of, Ad_mul, hA, hB, hfix.1, hfix.2]
      have h4 : Ad (FreeGroup.lift b ⁅genA i, genB i⁆)⁻¹ X = X := by
        conv_lhs => rw [← h3]
        exact Ad_inv_Ad _ _
      rwa [h4] at h2
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hfix
    · exact hrest j hj

/-! ### The derivative of the relation -/

/-- The derivative of the relation at the tuple `b`. -/
def relD (hL : LieFacts G) (b : Gen g → G) : (Gen g → lieAlg G) →ₗ[ℝ] ssAlg G where
  toFun u := ⟨fc b (fun s => (u s : Mat n)) (relator g), fc_relator_mem hL b fun s => (u s).2⟩
  map_add' _ _ := Subtype.ext ((fcL b (relator g)).map_add _ _)
  map_smul' r _ := Subtype.ext ((fcL b (relator g)).map_smul r _)

theorem relD_apply (hL : LieFacts G) (b : Gen g → G) (u : Gen g → lieAlg G) :
    (relD hL b u : Mat n) = fc b (fun s => (u s : Mat n)) (relator g) := rfl

/-- The derivative of the relation maps onto the complement of the centre. -/
theorem relD_surjective (hL : LieFacts G) {b : Gen g → G} (hb : IsInfTop b) :
    Function.Surjective (relD hL b) := by
  intro Y
  let I : Submodule ℝ (Mat n) := (LinearMap.range (relD hL b)).map (ssAlg G).subtype
  have hI : I ≤ ssAlg G := by
    rintro _ ⟨X, -, rfl⟩; exact X.2
  let X : Mat n := Y - orthProj I Y
  have hX : X ∈ ssAlg G := Submodule.sub_mem _ Y.2 (hI (orthProj_mem I _))
  have h1 : ∀ u : Gen g → Mat n, (∀ s, u s ∈ lieAlg G) → ip (fc b u (relator g)) X = 0 := by
    intro u hu
    rw [ip_comm]
    refine ip_sub_orthProj I Y ?_
    exact ⟨relD hL b fun s => ⟨u s, hu s⟩, ⟨_, rfl⟩, rfl⟩
  have h2 := fixed_of_orthogonal hL b hX.1 (List.finRange g) (List.nodup_finRange g) h1
  have h3 : X = 0 := by
    refine eq_zero_of_mem_ssAlg hX (hb X hX.1 ?_)
    rintro ⟨i, _ | _⟩
    · exact (h2 i (List.mem_finRange i)).1
    · exact (h2 i (List.mem_finRange i)).2
  have h4 : (Y : Mat n) ∈ I := by
    rw [sub_eq_zero.mp h3]; exact orthProj_mem I _
  obtain ⟨Z, ⟨u, rfl⟩, h5⟩ := h4
  exact ⟨u, Subtype.ext h5⟩

/-- The coboundary of a vector orthogonal to the centre. -/
def cobD (hL : LieFacts G) {S : Type*} (b : S → G) : ssAlg G →ₗ[ℝ] (S → lieAlg G) where
  toFun Y s := ⟨Ad (b s) Y - Y, Submodule.sub_mem _ (hL.ad_mem _ _ (ssAlg_le Y.2)) (ssAlg_le Y.2)⟩
  map_add' Y Z := by
    ext1 s; apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Pi.add_apply]; abel
  map_smul' r Y := by
    ext1 s; apply Subtype.ext
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem cobD_apply (hL : LieFacts G) {S : Type*} (b : S → G) (Y : ssAlg G) (s : S) :
    (cobD hL b Y s : Mat n) = Ad (b s) Y - Y := rfl

theorem cobD_injective (hL : LieFacts G) {S : Type*} {b : S → G} (hb : IsInfTop b) :
    Function.Injective (cobD hL b) := by
  rw [injective_iff_map_eq_zero]
  intro Y hY
  refine Subtype.ext (eq_zero_of_mem_ssAlg Y.2 (hb Y (ssAlg_le Y.2) fun s => ?_))
  have h1 := congrArg Subtype.val (congrFun hY s)
  rw [cobD_apply] at h1
  exact sub_eq_zero.mp h1

/-- Coboundaries are cocycles when the tuple satisfies the relation. -/
theorem relD_cobD (hL : LieFacts G) {b : Gen g → G} (hb : FreeGroup.lift b (relator g) = 1)
    (Y : ssAlg G) : relD hL b (cobD hL b Y) = 0 := by
  apply Subtype.ext
  rw [relD_apply]
  simp only [cobD_apply]
  rw [fc_coboundary, hb, Ad_one, sub_self]
  rfl

/-! ### Dimensions -/

/-- A cocycle on the surface group is determined by its values at the generators. -/
theorem Z1_apply_mk {ρ : Rep g G} (u : Z1 ρ) (w : FreeGroup (Gen g)) :
    u.1 (PresentedGroup.mk {relator g} w) = fc ρ.val (fun s => u.1 (PresentedGroup.of s)) w := by
  have hev : ∀ z, ρ.ev (PresentedGroup.mk {relator g} z) = FreeGroup.lift ρ.val z :=
    ρ.toSurfaceGroupHom_mk
  have h1 : u.1 1 = 0 := by
    have h := u.2.2 1 1
    rw [mul_one, show ρ.ev 1 = 1 from map_one _, Ad_one] at h
    simpa using h
  have hinv : ∀ x, u.1 x⁻¹ = -Ad (ρ.ev x)⁻¹ (u.1 x) := by
    intro x
    have h := u.2.2 x⁻¹ x
    rw [inv_mul_cancel, h1, show ρ.ev x⁻¹ = (ρ.ev x)⁻¹ from map_inv _ _] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  induction w using FreeGroup.induction_on with
  | one => rw [map_one, h1, fc_one]
  | of s => rw [fc_of]; rfl
  | inv_of s h => rw [map_inv, hinv, h, hev, fc_inv]
  | mul x y hx hy => rw [map_mul, u.2.2, hx, hy, hev, fc_mul]

/-- The cocycle on the surface group with given values at the generators. -/
def cocycleOf (hL : LieFacts G) (ρ : Rep g G) (u : LinearMap.ker (relD hL ρ.val)) :
    SurfaceGroup g → Mat n := fun x =>
  (PresentedGroup.toGroup (rels := {relator g})
    (f := fun s => (⟨(u.1 s : Mat n), ρ.val s⟩ : Aff G)) (by
      rintro r rfl
      ext1
      · exact congrArg Subtype.val u.2
      · rw [lift_aff_h]; exact ρ.rel) x).v

theorem cocycleOf_mk (hL : LieFacts G) (ρ : Rep g G) (u : LinearMap.ker (relD hL ρ.val))
    (w : FreeGroup (Gen g)) :
    cocycleOf hL ρ u (PresentedGroup.mk {relator g} w) = fc ρ.val (fun s => (u.1 s : Mat n)) w := rfl

theorem cocycleOf_mem (hL : LieFacts G) (ρ : Rep g G) (u : LinearMap.ker (relD hL ρ.val)) :
    cocycleOf hL ρ u ∈ Z1 ρ := by
  constructor
  · intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    rw [cocycleOf_mk]
    exact fc_mem hL (fun s => (u.1 s).2) w
  · intro x y
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ y
    rw [← map_mul, cocycleOf_mk, cocycleOf_mk, cocycleOf_mk, fc_mul]
    rw [show ρ.ev (PresentedGroup.mk {relator g} w) = FreeGroup.lift ρ.val w from
      ρ.toSurfaceGroupHom_mk w]

/-- Cocycles are the kernel of the derivative of the relation. -/
def Z1Equiv (hL : LieFacts G) (ρ : Rep g G) : Z1 ρ ≃ₗ[ℝ] LinearMap.ker (relD hL ρ.val) where
  toFun u := ⟨fun s => ⟨u.1 (PresentedGroup.of s), u.2.1 _⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [relD_apply]
    change fc ρ.val (fun s => u.1 (PresentedGroup.of s)) (relator g) = 0
    rw [← Z1_apply_mk, show PresentedGroup.mk {relator g} (relator g) = 1 from
      PresentedGroup.one_of_mem (mem_singleton _)]
    have h := u.2.2 1 1
    rw [mul_one, show ρ.ev 1 = 1 from map_one _, Ad_one] at h
    simpa using h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨cocycleOf hL ρ u, cocycleOf_mem hL ρ u⟩
  left_inv u := by
    apply Subtype.ext
    funext x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact (cocycleOf_mk hL ρ _ w).trans (Z1_apply_mk u w).symm
  right_inv u := by
    apply Subtype.ext
    funext s
    apply Subtype.ext
    exact (cocycleOf_mk hL ρ u (FreeGroup.of s)).trans (fc_of _ _ s)

theorem finiteDimensional_Z1 (hL : LieFacts G) (ρ : Rep g G) : FiniteDimensional ℝ (Z1 ρ) :=
  Module.Finite.equiv (Z1Equiv hL ρ).symm

theorem coboundary_mem (hL : LieFacts G) (ρ : Rep g G) {X : Mat n} (hX : X ∈ lieAlg G) :
    (fun x => Ad (ρ.ev x) X - X) ∈ Z1 ρ := by
  refine ⟨fun x => Submodule.sub_mem _ (hL.ad_mem _ _ hX) hX, fun x y => ?_⟩
  beta_reduce
  rw [show ρ.ev (x * y) = ρ.ev x * ρ.ev y from map_mul _ _ _, Ad_mul, map_sub]
  abel

/-- The coboundary of a vector orthogonal to the centre, as an element of `B1`. -/
def B1Map (hL : LieFacts G) (ρ : Rep g G) : ssAlg G →ₗ[ℝ] Z1 ρ where
  toFun Y := ⟨fun x => Ad (ρ.ev x) Y - Y, coboundary_mem hL ρ (ssAlg_le Y.2)⟩
  map_add' Y Z := by
    apply Subtype.ext; funext x
    simp only [Submodule.coe_add, map_add, Pi.add_apply]; abel
  map_smul' r Y := by
    apply Subtype.ext; funext x
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem range_B1Map (hL : LieFacts G) (ρ : Rep g G) : LinearMap.range (B1Map hL ρ) = B1 ρ := by
  apply le_antisymm
  · rintro _ ⟨Y, rfl⟩
    exact ⟨Y, ssAlg_le Y.2, fun x => rfl⟩
  · rintro u ⟨X, hX, hu⟩
    obtain ⟨Z, hZ, Y, hY, rfl⟩ := exists_decomp hX
    refine ⟨⟨Y, hY⟩, Subtype.ext (funext fun x => ?_)⟩
    rw [hu, map_add, (mem_centreAlg.mp hZ).2]
    change Ad (ρ.ev x) Y - Y = _
    abel

theorem B1Map_injective (hL : LieFacts G) {ρ : Rep g G} (hρ : IsInfTop ρ.val) :
    Function.Injective (B1Map hL ρ) := by
  intro Y Z h
  refine cobD_injective hL hρ (funext fun s => Subtype.ext ?_)
  have h1 := congrFun (congrArg Subtype.val h) (PresentedGroup.of s)
  have h2 : ρ.ev (PresentedGroup.of s) = ρ.val s := by
    have h := ρ.toSurfaceGroupHom_mk (FreeGroup.of s)
    rw [Rep.hom_of] at h
    exact h
  change Ad (ρ.ev _) (Y : Mat n) - Y = Ad (ρ.ev _) (Z : Mat n) - Z at h1
  rw [h2] at h1
  exact h1

/-- The dimension of the cohomology on the top stratum. -/
theorem finrank_H1 (hL : LieFacts G) {ρ : Rep g G} (hρ : IsInfTop ρ.val) :
    Module.finrank ℝ (Gen g → lieAlg G) =
      2 * Module.finrank ℝ (ssAlg G) + Module.finrank ℝ (H1 ρ) := by
  have : FiniteDimensional ℝ (Z1 ρ) := finiteDimensional_Z1 hL ρ
  have h1 := LinearMap.finrank_range_add_finrank_ker (relD hL ρ.val)
  rw [LinearMap.range_eq_top.mpr (relD_surjective hL hρ), finrank_top,
    ← (Z1Equiv hL ρ).finrank_eq] at h1
  have h2 := LinearMap.finrank_range_of_inj (B1Map_injective hL hρ)
  rw [range_B1Map] at h2
  have h3 := Submodule.finrank_quotient_add_finrank (B1 ρ)
  change Module.finrank ℝ (H1 ρ) + _ = _ at h3
  omega

end GoldmanDenseOrbits.Chart
