-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The objects of the main theorems

All definitions behind Theorems 1.1 and 1.2 and the example of Section 10, and the cited results, each
stated as a proposition of its own.

## The surface

The closed oriented surface of genus `g` enters through its fundamental group with standard
generators `a_i, b_i` and the single relator `R = [a_1, b_1] ⋯ [a_g, b_g]`.

* `Gen g`, `relator g`, `SurfaceGroup g`: the presentation.
* `mcg g`: the automorphisms of the free group on the `a_i, b_i` that send `R` to a conjugate of `R`.
  By the theorem of Dehn, Nielsen and Baer the outer action on the surface group identifies its image
  with the orientation-preserving mapping class group.
* `Rep g G`: the representations of the surface group in `G`, as tuples in `G` satisfying the relation.
* `CharSpace g G`: the quotient of `Rep g G` by conjugation, with the quotient topology.
* `twistA`, `twistB`, `twistC`: the Dehn twists about `a_i`, `b_i` and about the curve
  `b_i a_i⁻¹ b_i⁻¹ a_{i+1}`, which meets `b_i` and `b_{i+1}` once each. These are the `3g - 1` curves of
  Lickorish. Every nonseparating simple closed curve is the image of `a_1` under a mapping class, so the
  twists about nonseparating curves are the conjugates of the twist about `a_1`.

## The group and the tests

In the theorems `G` is a closed connected subgroup of the unitary group `U(n)`; every compact connected
Lie group is isomorphic to one of these. The names below are meant for this case.

* `lieAlg G`, `Ad`, `centreAlg G`, `IsSimpleIdeal G W`: the Lie algebra, the adjoint action, the centre
  and the simple ideals `𝔤_i`. The adjoint simple factor `J_i` is the image of `G` acting on `𝔤_i`.
* `Z1 ρ`, `B1 ρ`, `H1 ρ`: cocycles, coboundaries and the first cohomology of the surface group with
  coefficients in `𝔤` through `Ad ∘ ρ`, for right logarithmic derivatives.
* `omega ρ`: the cup product paired with the inner product and evaluated on the fundamental class.
* `IsInfTwist ρ c N`, `twistAlg ρ`, `IsBlockOperator ρ T`: the operators `N_c`, the algebra they generate
  for regular `ρ(c)`, and the elements of the maximal algebra (4).
* `CentralizerTest`, `AbelianTest`, `AlgebraTest`, `MotionTest`: the tests of condition 3.
* `ZariskiDenseIn S X`: real Zariski density in `X`.
* `topStratum`, `IsChart`, `IsSymplecticVolume ν`: the symplectic volume.
-/

@[expose] public noncomputable section

open scoped commutatorElement

namespace GoldmanDenseOrbits

/-! ### The surface group and its representations -/

/-- The standard generators: `(i, false)` is `a_i` and `(i, true)` is `b_i`. -/
abbrev Gen (g : ℕ) := Fin g × Bool

/-- The generator `a_i` of the free group. -/
def genA {g : ℕ} (i : Fin g) : FreeGroup (Gen g) := FreeGroup.of (i, false)

/-- The generator `b_i` of the free group. -/
def genB {g : ℕ} (i : Fin g) : FreeGroup (Gen g) := FreeGroup.of (i, true)

/-- The relator `R = [a_1, b_1] ⋯ [a_g, b_g]` with `[a, b] = a b a⁻¹ b⁻¹`. -/
def relator (g : ℕ) : FreeGroup (Gen g) :=
  ((List.finRange g).map fun i => ⁅genA i, genB i⁆).prod

/-- The fundamental group of the closed oriented surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({relator g} : Set (FreeGroup (Gen g)))

/-- The automorphisms of the free group that send the relator to a conjugate of itself. -/
def mcg (g : ℕ) : Subgroup (MulAut (FreeGroup (Gen g))) where
  carrier := {φ | IsConj (relator g) (φ (relator g))}
  one_mem' := IsConj.refl _
  mul_mem' := by
    intro φ ψ hφ hψ
    have h := (φ : FreeGroup (Gen g) →* FreeGroup (Gen g)).map_isConj hψ
    exact IsConj.trans hφ h
  inv_mem' := by
    intro φ hφ
    have h := ((φ⁻¹ : MulAut (FreeGroup (Gen g))) : FreeGroup (Gen g) →* FreeGroup (Gen g)).map_isConj hφ
    have h2 : (φ⁻¹ : MulAut (FreeGroup (Gen g))) (φ (relator g)) = relator g :=
      φ.symm_apply_apply (relator g)
    change IsConj ((φ⁻¹ : MulAut (FreeGroup (Gen g))) (relator g))
      ((φ⁻¹ : MulAut (FreeGroup (Gen g))) (φ (relator g))) at h
    rw [h2] at h
    exact h.symm

/-! ### Representations -/

section Rep

variable (g : ℕ) (G : Type*) [Group G]

/-- The representations of the surface group in `G`: tuples in `G` satisfying the relation. -/
structure Rep where
  /-- The images of the generators. -/
  val : Gen g → G
  /-- The relation. -/
  rel : FreeGroup.lift val (relator g) = 1

variable {g G}

namespace Rep

/-- The homomorphism from the free group given by a representation. -/
def hom (a : Rep g G) : FreeGroup (Gen g) →* G := FreeGroup.lift a.val

@[simp] theorem hom_of (a : Rep g G) (s : Gen g) : a.hom (FreeGroup.of s) = a.val s :=
  FreeGroup.lift_apply_of

@[simp] theorem hom_relator (a : Rep g G) : a.hom (relator g) = 1 := a.rel

theorem val_injective : Function.Injective (val : Rep g G → Gen g → G) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ h
  cases h
  rfl

@[ext] theorem ext {a b : Rep g G} (h : ∀ s, a.val s = b.val s) : a = b := val_injective (funext h)

/-- The homomorphism from the surface group given by a representation. -/
def toSurfaceGroupHom (a : Rep g G) : SurfaceGroup g →* G :=
  PresentedGroup.toGroup (f := a.val) (by rintro r rfl; exact a.rel)

/-- A homomorphism from the free group that kills the relator is a representation. -/
def ofHom (f : FreeGroup (Gen g) →* G) (hf : f (relator g) = 1) : Rep g G :=
  ⟨fun s => f (FreeGroup.of s), by
    have h : FreeGroup.lift (fun s => f (FreeGroup.of s)) = f := by ext s; simp
    rw [h, hf]⟩

@[simp] theorem hom_ofHom (f : FreeGroup (Gen g) →* G) (hf : f (relator g) = 1) :
    (ofHom f hf).hom = f := by
  ext s; simp [ofHom, hom]

theorem hom_injective : Function.Injective (hom : Rep g G → FreeGroup (Gen g) →* G) := by
  intro a b h
  ext s
  rw [← hom_of, ← hom_of, h]

/-- Conjugation of representations. -/
instance : MulAction G (Rep g G) where
  smul h a := ofHom ((MulAut.conj h).toMonoidHom.comp a.hom) (by simp)
  one_smul a := by
    apply hom_injective; ext s
    change (ofHom _ _).hom _ = _
    simp
  mul_smul h k a := by
    apply hom_injective; ext s
    change (ofHom _ _).hom _ = (ofHom ((MulAut.conj h).toMonoidHom.comp (ofHom _ _).hom) _).hom _
    simp [mul_assoc]

theorem hom_conj (h : G) (a : Rep g G) (x : FreeGroup (Gen g)) :
    (h • a).hom x = h * a.hom x * h⁻¹ := by
  change (ofHom _ _).hom x = _
  simp

/-- The action of mapping classes: `φ • ρ = ρ ∘ φ⁻¹`. -/
instance : MulAction (mcg g) (Rep g G) where
  smul φ a := ofHom (a.hom.comp ((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))).toMonoidHom) (by
    have h := a.hom.map_isConj (φ⁻¹ : mcg g).2
    rw [hom_relator] at h
    exact isConj_one_right.mp h)
  one_smul a := by
    apply hom_injective; ext s
    change (ofHom _ _).hom _ = _
    simp
  mul_smul φ ψ a := by
    apply hom_injective; ext s
    change (ofHom _ _).hom _ = (ofHom ((ofHom _ _).hom.comp _) _).hom _
    simp

theorem hom_mcg (φ : mcg g) (a : Rep g G) (x : FreeGroup (Gen g)) :
    (φ • a).hom x = a.hom (((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g))) x) := by
  change (ofHom _ _).hom x = _
  simp

instance : SMulCommClass (mcg g) G (Rep g G) where
  smul_comm φ h a := by
    apply hom_injective; ext s
    rw [hom_mcg, hom_conj, hom_conj, hom_mcg]

section Topology

variable [TopologicalSpace G]

/-- The topology of pointwise convergence on the generators. -/
instance : TopologicalSpace (Rep g G) := TopologicalSpace.induced val inferInstance

end Topology

end Rep

/-- The character space: representations up to conjugation. -/
def CharSpace (g : ℕ) (G : Type*) [Group G] : Type _ := MulAction.orbitRel.Quotient G (Rep g G)

namespace CharSpace

/-- The character of a representation. -/
def mk (a : Rep g G) : CharSpace g G := Quotient.mk _ a

theorem mk_surjective : Function.Surjective (mk : Rep g G → CharSpace g G) := Quotient.mk_surjective

/-- The action of mapping classes on characters. -/
instance : MulAction (mcg g) (CharSpace g G) where
  smul φ := Quotient.map' (s₁ := MulAction.orbitRel G _) (s₂ := MulAction.orbitRel G _) (φ • ·) (by
    rintro _ b ⟨h, rfl⟩
    exact ⟨h, (smul_comm φ h b).symm⟩)
  one_smul x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    exact congrArg mk (one_smul _ a)
  mul_smul φ ψ x := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    exact congrArg mk (mul_smul φ ψ a)

section Topology

variable [TopologicalSpace G]

/-- The quotient topology. -/
instance : TopologicalSpace (CharSpace g G) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient G (Rep g G)))

end Topology

end CharSpace

end Rep

/-! ### Dehn twists -/

section Twists

/-- An automorphism of a free group given on generators, with its inverse. -/
def autOf {S : Type*} (f f' : S → FreeGroup S)
    (h : ∀ s, FreeGroup.lift f (f' s) = FreeGroup.of s)
    (h' : ∀ s, FreeGroup.lift f' (f s) = FreeGroup.of s) : MulAut (FreeGroup S) :=
  MonoidHom.toMulEquiv (FreeGroup.lift f) (FreeGroup.lift f')
    (by ext s; simp [h']) (by ext s; simp [h])

@[simp] theorem autOf_apply {S : Type*} (f f' : S → FreeGroup S) (h h') (x : FreeGroup S) :
    autOf f f' h h' x = FreeGroup.lift f x := rfl

@[simp] theorem autOf_inv_apply {S : Type*} (f f' : S → FreeGroup S) (h h') (x : FreeGroup S) :
    (autOf f f' h h')⁻¹ x = FreeGroup.lift f' x := rfl

variable {g : ℕ}

/-- The value of a substitution on a commutator of generators. -/
theorem lift_commutator (f : Gen g → FreeGroup (Gen g)) (k : Fin g) :
    FreeGroup.lift f ⁅genA k, genB k⁆ = ⁅f (k, false), f (k, true)⁆ := by
  rw [map_commutatorElement, genA, genB, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]

theorem lift_commutators (f : Gen g → FreeGroup (Gen g)) (l : List (Fin g))
    (h : ∀ k ∈ l, ⁅f (k, false), f (k, true)⁆ = ⁅genA k, genB k⁆) :
    FreeGroup.lift f (l.map fun k => ⁅genA k, genB k⁆).prod =
      (l.map fun k => ⁅genA k, genB k⁆).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun k hk => (lift_commutator f k).trans (h k hk))

/-- A substitution fixing every commutator `[a_i, b_i]` fixes the relator. -/
theorem lift_relator_of_forall (f : Gen g → FreeGroup (Gen g))
    (h : ∀ i, ⁅f (i, false), f (i, true)⁆ = ⁅genA i, genB i⁆) :
    FreeGroup.lift f (relator g) = relator g :=
  lift_commutators f _ fun k _ => h k

/-- The list of the handles around two neighbouring ones. -/
theorem finRange_split (i j : Fin g) (hij : (i : ℕ) + 1 = j) :
    ∃ l₁ l₂ : List (Fin g), List.finRange g = l₁ ++ i :: j :: l₂ ∧ (∀ k ∈ l₁, k ≠ i ∧ k ≠ j) ∧
      ∀ k ∈ l₂, k ≠ i ∧ k ≠ j := by
  have hi : (i : ℕ) < (List.finRange g).length := by rw [List.length_finRange]; exact i.2
  have hj : (i : ℕ) + 1 < (List.finRange g).length := by rw [List.length_finRange, hij]; exact j.2
  have e1 : (List.finRange g)[(i : ℕ)] = i := by rw [List.getElem_finRange]; exact Fin.ext rfl
  have e2 : (List.finRange g)[(i : ℕ) + 1] = j := by rw [List.getElem_finRange]; exact Fin.ext hij
  have hs : List.finRange g = (List.finRange g).take i ++
      i :: j :: (List.finRange g).drop ((i : ℕ) + 1 + 1) := by
    conv_lhs => rw [← List.take_append_drop i (List.finRange g), List.drop_eq_getElem_cons hi,
      List.drop_eq_getElem_cons hj, e1, e2]
  have hn := List.nodup_finRange g
  rw [hs] at hn
  obtain ⟨n1, n2⟩ := List.nodup_cons.mp (List.nodup_middle.mp hn)
  obtain ⟨n3, -⟩ := List.nodup_cons.mp (List.nodup_middle.mp n2)
  refine ⟨_, _, hs, fun k hk => ⟨?_, ?_⟩, fun k hk => ⟨?_, ?_⟩⟩
  · rintro rfl; exact n1 (List.mem_append_left _ hk)
  · rintro rfl; exact n3 (List.mem_append_left _ hk)
  · rintro rfl; exact n1 (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  · rintro rfl; exact n3 (List.mem_append_right _ hk)

/-- A substitution fixing the product of two neighbouring commutators and all others fixes the
relator. -/
theorem lift_relator_of_pair (f : Gen g → FreeGroup (Gen g)) (i j : Fin g) (hij : (i : ℕ) + 1 = j)
    (h : ∀ k : Fin g, k ≠ i → k ≠ j → ⁅f (k, false), f (k, true)⁆ = ⁅genA k, genB k⁆)
    (hpair : ⁅f (i, false), f (i, true)⁆ * ⁅f (j, false), f (j, true)⁆ =
      ⁅genA i, genB i⁆ * ⁅genA j, genB j⁆) :
    FreeGroup.lift f (relator g) = relator g := by
  obtain ⟨l₁, l₂, hl, h1, h2⟩ := finRange_split i j hij
  rw [relator, hl, List.map_append, List.map_cons, List.map_cons, List.prod_append,
    List.prod_cons, List.prod_cons, map_mul, map_mul, map_mul,
    lift_commutators f l₁ fun k hk => h k (h1 k hk).1 (h1 k hk).2,
    lift_commutators f l₂ fun k hk => h k (h2 k hk).1 (h2 k hk).2, lift_commutator, lift_commutator,
    ← mul_assoc ⁅f (i, false), f (i, true)⁆, hpair, mul_assoc ⁅genA i, genB i⁆]

/-- An automorphism fixing the relator is in the mapping class group. -/
theorem mem_mcg_of_fix {φ : MulAut (FreeGroup (Gen g))} (h : φ (relator g) = relator g) :
    φ ∈ mcg g := by
  change IsConj _ _
  rw [h]

/-- Replacing `s` by `s x` and by `s y` are inverse to each other if `x y = 1` and `s` does not occur in
`y`. -/
theorem lift_update_cancel (s : Gen g) (x y : FreeGroup (Gen g)) (hxy : x * y = 1)
    (hy : FreeGroup.lift (Function.update FreeGroup.of s (FreeGroup.of s * x)) y = y) (r : Gen g) :
    FreeGroup.lift (Function.update FreeGroup.of s (FreeGroup.of s * x))
      (Function.update FreeGroup.of s (FreeGroup.of s * y) r) = FreeGroup.of r := by
  by_cases h : r = s
  · rw [h, Function.update_self, map_mul, FreeGroup.lift_apply_of, Function.update_self, hy, mul_assoc,
      hxy, mul_one]
  · rw [Function.update_of_ne h, FreeGroup.lift_apply_of, Function.update_of_ne h]

theorem lift_update_of_ne {s t : Gen g} (h : t ≠ s) (z : FreeGroup (Gen g)) :
    FreeGroup.lift (Function.update FreeGroup.of s z) (FreeGroup.of t) = FreeGroup.of t := by
  rw [FreeGroup.lift_apply_of, Function.update_of_ne h]

theorem genA_ne_genB (i j : Fin g) : ((i, false) : Gen g) ≠ (j, true) :=
  fun h => Bool.false_ne_true (congrArg Prod.snd h)

theorem commutator_mul_right {H : Type*} [Group H] (x y : H) : ⁅x, y * x⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, ← mul_assoc x y x,
    mul_inv_cancel_right, ← mul_assoc]

theorem commutator_mul_left {H : Type*} [Group H] (x y : H) : ⁅x * y, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, ← mul_assoc (x * y * y),
    mul_inv_cancel_right]

/-- The twist about `a_i`: `b_i ↦ b_i a_i`. -/
def twistA (i : Fin g) : mcg g :=
  ⟨autOf (Function.update FreeGroup.of (i, true) (genB i * genA i))
      (Function.update FreeGroup.of (i, true) (genB i * (genA i)⁻¹))
      (lift_update_cancel (i, true) (genA i) (genA i)⁻¹ (mul_inv_cancel _)
        (by rw [map_inv, genA, lift_update_of_ne (genA_ne_genB i i)]))
      (lift_update_cancel (i, true) (genA i)⁻¹ (genA i) (inv_mul_cancel _)
        (lift_update_of_ne (genA_ne_genB i i) _)),
    mem_mcg_of_fix (lift_relator_of_forall _ fun j => by
      rw [Function.update_of_ne (genA_ne_genB j i)]
      by_cases h : j = i
      · rw [h, Function.update_self]
        exact commutator_mul_right _ _
      · rw [Function.update_of_ne fun h' => h (congrArg Prod.fst h')]
        rfl)⟩

/-- The twist about `b_i`, in the direction opposite to `twistA`: `a_i ↦ a_i b_i`. -/
def twistB (i : Fin g) : mcg g :=
  ⟨autOf (Function.update FreeGroup.of (i, false) (genA i * genB i))
      (Function.update FreeGroup.of (i, false) (genA i * (genB i)⁻¹))
      (lift_update_cancel (i, false) (genB i) (genB i)⁻¹ (mul_inv_cancel _)
        (by rw [map_inv, genB, lift_update_of_ne (genA_ne_genB i i).symm]))
      (lift_update_cancel (i, false) (genB i)⁻¹ (genB i) (inv_mul_cancel _)
        (lift_update_of_ne (genA_ne_genB i i).symm _)),
    mem_mcg_of_fix (lift_relator_of_forall _ fun j => by
      rw [Function.update_of_ne (genA_ne_genB i j).symm]
      by_cases h : j = i
      · rw [h, Function.update_self]
        exact commutator_mul_left _ _
      · rw [Function.update_of_ne fun h' => h (congrArg Prod.fst h')]
        rfl)⟩

/-- The curve `b_i a_i⁻¹ b_i⁻¹ a_j` joining two neighbouring handles, `j = i + 1`. -/
def curveC (i j : Fin g) : FreeGroup (Gen g) := genB i * (genA i)⁻¹ * (genB i)⁻¹ * genA j

/-- The substitution `b_i ↦ c⁻¹ b_i`, `a_j ↦ c⁻¹ a_j c`, `b_j ↦ b_j c`, all other generators fixed. -/
def twistCFun (i j : Fin g) (c : FreeGroup (Gen g)) : Gen g → FreeGroup (Gen g)
  | (k, true) => if k = i then c⁻¹ * genB k else if k = j then genB k * c else genB k
  | (k, false) => if k = j then c⁻¹ * genA k * c else genA k

theorem lift_twistCFun_curveC (i j : Fin g) (hne : j ≠ i) (d : FreeGroup (Gen g)) :
    FreeGroup.lift (twistCFun i j d) (curveC i j) = d⁻¹ * curveC i j * d := by
  have h1 : twistCFun i j d (i, true) = d⁻¹ * genB i := if_pos rfl
  have h2 : twistCFun i j d (i, false) = genA i := if_neg hne.symm
  have h3 : twistCFun i j d (j, false) = d⁻¹ * genA j * d := if_pos rfl
  rw [curveC, map_mul, map_mul, map_mul, map_inv, map_inv, genA, genB, genA, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, h1, h2, h3]
  simp only [genA, genB, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- The substitutions for `d` and for `d⁻¹` are inverse to each other if both fix `d`. -/
theorem lift_twistCFun_cancel (i j : Fin g) (hne : j ≠ i) (d e : FreeGroup (Gen g)) (hde : d * e = 1)
    (hd : FreeGroup.lift (twistCFun i j d) e = e) (s : Gen g) :
    FreeGroup.lift (twistCFun i j d) (twistCFun i j e s) = FreeGroup.of s := by
  have he : e = d⁻¹ := eq_inv_of_mul_eq_one_right hde
  have hd' : FreeGroup.lift (twistCFun i j d) e⁻¹ = e⁻¹ := by rw [map_inv, hd]
  obtain ⟨k, _ | _⟩ := s
  · by_cases hk : k = j
    · have h1 : ∀ c, twistCFun i j c (k, false) = c⁻¹ * genA k * c := fun c => if_pos hk
      rw [h1, map_mul, map_mul, hd, hd', genA, FreeGroup.lift_apply_of, h1, he]
      simp only [genA, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    · have h1 : ∀ c, twistCFun i j c (k, false) = genA k := fun c => if_neg hk
      rw [h1, genA, FreeGroup.lift_apply_of, h1, genA]
  · by_cases hk : k = i
    · have h1 : ∀ c, twistCFun i j c (k, true) = c⁻¹ * genB k := fun c => if_pos hk
      rw [h1, map_mul, hd', genB, FreeGroup.lift_apply_of, h1, he, inv_inv, mul_inv_cancel_left, genB]
    · by_cases hk' : k = j
      · have h1 : ∀ c, twistCFun i j c (k, true) = genB k * c :=
          fun c => (if_neg hk).trans (if_pos hk')
        rw [h1, map_mul, hd, genB, FreeGroup.lift_apply_of, h1, he, mul_inv_cancel_right, genB]
      · have h1 : ∀ c, twistCFun i j c (k, true) = genB k := fun c => (if_neg hk).trans (if_neg hk')
        rw [h1, genB, FreeGroup.lift_apply_of, h1, genB]

/-- The product of two neighbouring commutators is fixed by the twist about the connecting curve. -/
theorem commutator_pair {H : Type*} [Group H] (a b x y c : H) (hc : c = b * a⁻¹ * b⁻¹ * x) :
    ⁅a, c⁻¹ * b⁆ * ⁅c⁻¹ * x * c, y * c⁆ = ⁅a, b⁆ * ⁅x, y⁆ := by
  have h1 : ⁅a, c⁻¹ * b⁆ * ⁅c⁻¹ * x * c, y * c⁆ = a * c⁻¹ * (b * a⁻¹ * b⁻¹ * x) * c * y * x⁻¹ * y⁻¹ := by
    simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
      inv_mul_cancel_left]
  rw [h1, ← hc, inv_mul_cancel_right, hc]
  simp only [commutatorElement_def, mul_assoc]

/-- The twist about the curve `c = b_i a_i⁻¹ b_i⁻¹ a_j` for neighbouring handles `i` and `j = i + 1`. -/
def twistC (i j : Fin g) (hij : (i : ℕ) + 1 = j) : mcg g :=
  have hne : j ≠ i := fun h => Nat.succ_ne_self i (hij.trans (congrArg Fin.val h))
  ⟨autOf (twistCFun i j (curveC i j)) (twistCFun i j (curveC i j)⁻¹)
      (lift_twistCFun_cancel i j hne _ _ (mul_inv_cancel _) (by
        rw [map_inv, lift_twistCFun_curveC i j hne, inv_mul_cancel, one_mul]))
      (lift_twistCFun_cancel i j hne _ _ (inv_mul_cancel _) (by
        rw [lift_twistCFun_curveC i j hne, inv_inv, mul_inv_cancel_right])),
    mem_mcg_of_fix (lift_relator_of_pair _ i j hij
      (fun k hk hk' => by
        have h1 : twistCFun i j (curveC i j) (k, false) = genA k := if_neg hk'
        have h2 : twistCFun i j (curveC i j) (k, true) = genB k := (if_neg hk).trans (if_neg hk')
        rw [h1, h2])
      (by
        have h1 : twistCFun i j (curveC i j) (i, false) = genA i := if_neg hne.symm
        have h2 : twistCFun i j (curveC i j) (i, true) = (curveC i j)⁻¹ * genB i := if_pos rfl
        have h3 : twistCFun i j (curveC i j) (j, false) = (curveC i j)⁻¹ * genA j * curveC i j :=
          if_pos rfl
        have h4 : twistCFun i j (curveC i j) (j, true) = genB j * curveC i j :=
          (if_neg hne).trans (if_pos rfl)
        rw [h1, h2, h3, h4]
        exact commutator_pair _ _ _ _ _ rfl))⟩

/-- The `3g - 1` twists of Lickorish. -/
def lickorishTwists (g : ℕ) : Set (mcg g) :=
  Set.range twistA ∪ Set.range twistB ∪ {φ | ∃ i j, ∃ hij, φ = twistC i j hij}

/-- The statement of Lickorish's theorem [FM, Theorem 4.13] in this model, with the identification of the
mapping class group by [FM, Theorem 8.1]: up to inner automorphisms of the surface group,
every mapping class is a product of the `3g - 1` twists and their inverses. -/
def LickorishGenerate (g : ℕ) : Prop :=
  ∀ φ : mcg g, ∃ ψ ∈ Subgroup.closure (lickorishTwists g), ∃ w : FreeGroup (Gen g), ∀ x,
    PresentedGroup.mk {relator g} ((φ : MulAut (FreeGroup (Gen g))) x) =
      PresentedGroup.mk {relator g} (w * (ψ : MulAut (FreeGroup (Gen g))) x * w⁻¹)

end Twists

section Objects

open MeasureTheory Set

variable {n g : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))

/-- The complex `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {G} in
/-- An element of `G` as a matrix. -/
def toMat (h : G) : Mat n := ((h : Matrix.unitaryGroup (Fin n) ℂ) : Mat n)

/-! ### The Lie algebra -/

/-- The Lie algebra of `G`: the matrices `X` with `exp (t X) ∈ G` for all real `t`. These already form a
real subspace, so taking the span adds nothing. -/
def lieAlg : Submodule ℝ (Mat n) :=
  Submodule.span ℝ {X | ∀ t : ℝ, ∃ h : G, toMat h = NormedSpace.exp (t • X)}

variable {G} in
/-- The adjoint action `X ↦ h X h⁻¹`, on all matrices. -/
def Ad (h : G) : Module.End ℝ (Mat n) where
  toFun X := toMat h * X * star (toMat h)
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' r X := by simp

/-- The centre of the Lie algebra: the vectors fixed by the adjoint action. -/
def centreAlg : Submodule ℝ (Mat n) :=
  lieAlg G ⊓ ⨅ h : G, LinearMap.ker (Ad h - 1)

/-- A subspace of `𝔤` stable under the adjoint action. -/
def IsAdStable (W : Submodule ℝ (Mat n)) : Prop :=
  W ≤ lieAlg G ∧ ∀ h : G, ∀ X ∈ W, Ad h X ∈ W

/-- The simple ideals `𝔤_i`: the irreducible stable subspaces not contained in the centre. -/
def IsSimpleIdeal (W : Submodule ℝ (Mat n)) : Prop :=
  IsAdStable G W ∧ ¬ W ≤ centreAlg G ∧ ∀ U ≤ W, IsAdStable G U → U = ⊥ ∨ U = W

/-- The invariant inner product `⟨X, Y⟩ = Re tr (X Y*)`. -/
def ip (X Y : Mat n) : ℝ := (Matrix.trace (X * star Y)).re

variable {G} in
/-- The fixed Lie space of `Ad h`. -/
def fixAlg (h : G) : Submodule ℝ (Mat n) := lieAlg G ⊓ LinearMap.ker (Ad h - 1)

variable {G} in
/-- `h` is regular: its fixed Lie space has the smallest possible dimension, the rank of `G`. -/
def IsRegularElt (h : G) : Prop :=
  ∀ k : G, Module.finrank ℝ (fixAlg h) ≤ Module.finrank ℝ (fixAlg k)

/-! ### Cohomology -/

section Cohomology

variable {G} (ρ : Rep g G)

/-- The value of a representation on the surface group. -/
def Rep.ev (ρ : Rep g G) (x : SurfaceGroup g) : G := ρ.toSurfaceGroupHom x

/-- Cocycles: `u (x y) = u x + Ad (ρ x) (u y)`, with values in the Lie algebra. -/
def Z1 : Submodule ℝ (SurfaceGroup g → Mat n) where
  carrier := {u | (∀ x, u x ∈ lieAlg G) ∧ ∀ x y, u (x * y) = u x + Ad (ρ.ev x) (u y)}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ _ => by simp⟩
  add_mem' := by
    rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x => Submodule.add_mem _ (h1 x) (h3 x), fun x y => ?_⟩
    simp only [Pi.add_apply, h2, h4, map_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    rintro r u ⟨h1, h2⟩
    refine ⟨fun x => Submodule.smul_mem _ r (h1 x), fun x y => ?_⟩
    simp only [Pi.smul_apply, h2, smul_add, map_smul]

/-- Coboundaries: `u x = Ad (ρ x) X - X`. -/
def B1 : Submodule ℝ (Z1 ρ) where
  carrier := {u | ∃ X ∈ lieAlg G, ∀ x, u.1 x = Ad (ρ.ev x) X - X}
  zero_mem' := ⟨0, Submodule.zero_mem _, fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨X, hX, h1⟩ ⟨Y, hY, h2⟩
    refine ⟨X + Y, Submodule.add_mem _ hX hY, fun x => ?_⟩
    simp only [Submodule.coe_add, Pi.add_apply, h1, h2, map_add]
    exact (add_sub_add_comm _ _ _ _).symm
  smul_mem' := by
    rintro r u ⟨X, hX, h1⟩
    exact ⟨r • X, Submodule.smul_mem _ r hX, fun x => by simp [h1, smul_sub]⟩

/-- The first cohomology `V = H¹(S, 𝔤_{Ad ρ})`. -/
abbrev H1 := Z1 ρ ⧸ B1 ρ

/-- The images in the surface group of the letters of the relator `[a_1, b_1] ⋯ [a_g, b_g]`. -/
def relatorLetters (g : ℕ) : List (SurfaceGroup g) :=
  (List.finRange g).flatMap fun i =>
    [PresentedGroup.of (i, false), PresentedGroup.of (i, true),
      (PresentedGroup.of (i, false))⁻¹, (PresentedGroup.of (i, true))⁻¹]

/-- The cup product of two cocycles, paired with the inner product and evaluated on the fundamental
class. With the letters `x_1, …, x_m` of the relator and `w_k = x_1 ⋯ x_{k-1}`, the fundamental class is
`∑_k [w_k | x_k] - ∑_s [s | s⁻¹]`, where `s` runs over the generators, and the cup product takes
`[x | y]` to `⟨u x, Ad (ρ x) (v y)⟩`. -/
def omega (u v : SurfaceGroup g → Mat n) : ℝ :=
  (∑ k : Fin (relatorLetters g).length,
      ip (u ((relatorLetters g).take k).prod)
        (Ad (ρ.ev ((relatorLetters g).take k).prod) (v ((relatorLetters g).get k)))) -
    ∑ s : Gen g, ip (u (PresentedGroup.of s))
      (Ad (ρ.ev (PresentedGroup.of s)) (v (PresentedGroup.of s)⁻¹))

/-! ### Infinitesimal twists -/

/-- `N` is the operator `N_c = B_c E_c` of (3): `ω (N u, v) = ⟨E_c u, E_c v⟩`, where `E_c u = P_c u(c)` is
the orthogonal projection of `u(c)` to the fixed Lie space of `Ad ρ(c)`. As `E_c u` is itself fixed, the
right side is `⟨E_c u, v(c)⟩`. The projection `P` of `u(c)` is described by its defining property. -/
def IsInfTwist (c : SurfaceGroup g) (N : Module.End ℝ (H1 ρ)) : Prop :=
  ∀ u u' v : Z1 ρ, (B1 ρ).mkQ u' = N ((B1 ρ).mkQ u) →
    ∀ P ∈ fixAlg (ρ.ev c), (∀ Y ∈ fixAlg (ρ.ev c), ip (u.1 c - P) Y = 0) →
      omega ρ u'.1 v.1 = ip P (v.1 c)

/-- The nonseparating simple closed curves: the images of `a_1` under mapping classes. -/
def curve [NeZero g] (ψ : mcg g) : SurfaceGroup g :=
  PresentedGroup.mk {relator g} ((ψ : MulAut (FreeGroup (Gen g))) (genA 0))

/-- The algebra generated by the infinitesimal twists at regular holonomies. -/
def twistAlg [NeZero g] : Subalgebra ℝ (Module.End ℝ (H1 ρ)) :=
  Algebra.adjoin ℝ {N | ∃ ψ : mcg g, IsRegularElt (ρ.ev (curve ψ)) ∧ IsInfTwist ρ (curve ψ) N}

/-- The elements of the maximal algebra (4): `T` maps every block `V_i`, the classes of cocycles with
values in the simple ideal `𝔤_i`, to itself, and acts on the central block `H ⊗ 𝔷` as `S ⊗ 1` for an
endomorphism `S` of `H = H¹(S, ℝ)`. -/
def IsBlockOperator (T : Module.End ℝ (H1 ρ)) : Prop :=
  (∀ W, IsSimpleIdeal G W → ∀ u : Z1 ρ, (∀ x, u.1 x ∈ W) →
      ∃ v : Z1 ρ, (∀ x, v.1 x ∈ W) ∧ T ((B1 ρ).mkQ u) = (B1 ρ).mkQ v) ∧
    ∃ S : Module.End ℝ (Additive (SurfaceGroup g) →+ ℝ), ∀ θ, ∀ X ∈ centreAlg G, ∀ u v : Z1 ρ,
      (∀ x, u.1 x = θ (Additive.ofMul x) • X) → (∀ x, v.1 x = S θ (Additive.ofMul x) • X) →
        T ((B1 ρ).mkQ u) = (B1 ρ).mkQ v

end Cohomology

/-! ### The tests of condition 3 -/

section Tests

variable {G} (ρ : Rep g G)

/-- Each projection to an adjoint simple factor `J_i` has trivial centralizer in `J_i`. -/
def CentralizerTest : Prop :=
  ∀ W, IsSimpleIdeal G W → ∀ h : G,
    (∀ x, ∀ X ∈ W, Ad h (Ad (ρ.ev x) X) = Ad (ρ.ev x) (Ad h X)) → ∀ X ∈ W, Ad h X = X

/-- The image in the abelian quotient `A = G/[G, G]` is dense. -/
def AbelianTest : Prop :=
  DenseRange fun x => (QuotientGroup.mk (ρ.ev x) : TopologicalAbelianization G)

/-- The algebra of infinitesimal twists is maximal. -/
def AlgebraTest [NeZero g] : Prop :=
  ∀ T, T ∈ twistAlg ρ ↔ IsBlockOperator ρ T

/-- Two representations have the same projected character in the simple factor acting on `W`. -/
def SameCharOn (W : Submodule ℝ (Mat n)) (ρ σ : Rep g G) : Prop :=
  ∃ h : G, ∀ x, ∀ X ∈ W, Ad (h * ρ.ev x * h⁻¹) X = Ad (σ.ev x) X

/-- The Dehn twist about the curve `ψ(a_1)`. -/
def twist [NeZero g] (ψ : mcg g) : mcg g := ψ * twistA 0 * ψ⁻¹

/-- For each simple factor some nonseparating twist has an infinite cyclic orbit on the projected
character: no positive power of the twist fixes it. -/
def MotionTest [NeZero g] : Prop :=
  ∀ W, IsSimpleIdeal G W → ∃ ψ : mcg g, ∀ k : ℕ, 0 < k → ¬ SameCharOn W (twist ψ ^ k • ρ) ρ

end Tests

/-! ### Real Zariski density -/

/-- The real matrix coordinates of a representation: real and imaginary parts of all entries. -/
def coords {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} (ρ : Rep g G) :
    Gen g × Fin n × Fin n × Bool → ℝ
  | (s, i, j, false) => (toMat (ρ.val s) i j).re
  | (s, i, j, true) => (toMat (ρ.val s) i j).im

/-- A real polynomial in the matrix coordinates that is constant on conjugacy classes. -/
def IsInvariantPoly (p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) : Prop :=
  ∀ (h : G) (ρ : Rep g G), MvPolynomial.eval (coords (h • ρ)) p = MvPolynomial.eval (coords ρ) p

variable {G} in
/-- The zero set of a polynomial in the character space. -/
def zeroSet (p : MvPolynomial (Gen g × Fin n × Fin n × Bool) ℝ) : Set (CharSpace g G) :=
  {x | ∀ ρ : Rep g G, CharSpace.mk ρ = x → MvPolynomial.eval (coords ρ) p = 0}

variable {G} in
/-- Real Zariski density of `S` in `X`: an invariant polynomial vanishing on `S` vanishes on `X`. -/
def ZariskiDenseIn (S X : Set (CharSpace g G)) : Prop :=
  ∀ p, IsInvariantPoly (g := g) G p → S ⊆ zeroSet p → X ⊆ zeroSet p

/-! ### The symplectic volume -/

section Volume

/-- The Borel sets of the character space. -/
instance : MeasurableSpace (CharSpace g G) := borel _

instance : BorelSpace (CharSpace g G) := ⟨rfl⟩

/-- The characters of representations whose centralizer is the centre of `G`. -/
def topStratum : Set (CharSpace g G) :=
  {x | ∃ ρ : Rep g G, CharSpace.mk ρ = x ∧
    ∀ h : G, (∀ s, h * ρ.val s = ρ.val s * h) → h ∈ Subgroup.center G}

variable {G} {d : ℕ}

/-- The right logarithmic derivative of a family of representations in the coordinate direction `i`. -/
def tangentCocycle (φ : (Fin d → ℝ) → Rep g G) (t : Fin d → ℝ) (i : Fin d) :
    SurfaceGroup g → Mat n := fun x =>
  (Matrix.of fun j k => fderiv ℝ (fun s => toMat ((φ s).ev x) j k) t (Pi.single i 1)) *
    star (toMat ((φ t).ev x))

/-- An analytic family of representations over an open set `U`, which is injective on characters, lies
in the top stratum, and whose tangent cocycles form a basis of the cohomology at every point. -/
structure IsChart (φ : (Fin d → ℝ) → Rep g G) (U : Set (Fin d → ℝ)) : Prop where
  isOpen : IsOpen U
  analytic : ∀ s j k, AnalyticOnNhd ℝ (fun t => toMat ((φ t).val s) j k) U
  injOn : InjOn (fun t => CharSpace.mk (φ t)) U
  mem_top : ∀ t ∈ U, CharSpace.mk (φ t) ∈ topStratum (g := g) G
  basis : ∀ t ∈ U, ∃ z : Fin d → Z1 (φ t), (∀ i, (z i).1 = tangentCocycle φ t i) ∧
    LinearIndependent ℝ (fun i => (B1 (φ t)).mkQ (z i)) ∧
    ⊤ ≤ Submodule.span ℝ (range fun i => (B1 (φ t)).mkQ (z i))

/-- The symplectic density `√|det ω(∂_i, ∂_j)|` of a chart. -/
def symplecticDensity (φ : (Fin d → ℝ) → Rep g G) (t : Fin d → ℝ) : ENNReal :=
  ENNReal.ofReal (Real.sqrt |(Matrix.of fun i j =>
    omega (φ t) (tangentCocycle φ t i) (tangentCocycle φ t j)).det|)

/-- `ν` is the symplectic volume: it gives no mass to the complement of the top stratum, and in every
chart it is Lebesgue measure with the symplectic density. -/
def IsSymplecticVolume (ν : Measure (CharSpace g G)) : Prop :=
  ν (topStratum G)ᶜ = 0 ∧
    ∀ (d : ℕ) (φ : (Fin d → ℝ) → Rep g G) (U : Set (Fin d → ℝ)), IsChart φ U →
      ν.restrict ((fun t => CharSpace.mk (φ t)) '' U) =
        ((volume.restrict U).withDensity (symplecticDensity φ)).map fun t => CharSpace.mk (φ t)

end Volume

end Objects

section Facts

open MeasureTheory Set

variable {n : ℕ} (g : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))

/-! ### Cited results -/

/-- [PX, Proposition (A.3)] with [Go, Theorem]: there is a group `K` with a surjective homomorphism
`pr : K → G` such that the kernel of `pr` is central and meets the commutator subgroup of `K` in a finite
group, every element of this commutator subgroup is a commutator, and two representations lie in one
component of the space of representations exactly when some lifts of their generators to `K` have the same
product of commutators. In the sources `K` is the universal covering group of `G`. -/
def ComponentsFact : Prop :=
  ∃ (K : Type) (_ : Group K) (pr : K →* G), Function.Surjective pr ∧ pr.ker ≤ Subgroup.center K ∧
    ((pr.ker ⊓ commutator K : Subgroup K) : Set K).Finite ∧
    (∀ x ∈ commutator K, ∃ a b : K, x = ⁅a, b⁆) ∧
    ∀ ρ σ : Rep g G, σ ∈ connectedComponent ρ ↔
      ∃ a b : Gen g → K, (∀ s, pr (a s) = ρ.val s) ∧ (∀ s, pr (b s) = σ.val s) ∧
        FreeGroup.lift a (relator g) = FreeGroup.lift b (relator g)

/-- [H, Theorem 1.4(2)] with [H, Theorem 2.3 and Lemma 2.4]: the character of `ρ₀` lies in an open and
closed set `M` that contains a connected, open and dense subset on which all centralizers are conjugate.
In the source `M` consists of the characters of the flat connections on one principal bundle. Bundles are
not modeled here. -/
def TopStratumFact : Prop :=
  ∀ ρ₀ : Rep g G, ∃ M : Set (CharSpace g G), IsClopen M ∧ CharSpace.mk ρ₀ ∈ M ∧
    ∃ N ⊆ M, IsOpen N ∧ IsConnected N ∧ M ⊆ closure N ∧
      ∃ H : Subgroup G, ∀ ρ : Rep g G, CharSpace.mk ρ ∈ N →
        ∃ k : G, ∀ h : G, (∀ s, h * ρ.val s = ρ.val s * h) ↔ k⁻¹ * h * k ∈ H

/-- [G, Theorem 1.7], with the word formula of [G, 3.8 to 3.10]: on the top stratum the form `ω` is nondegenerate on cohomology. -/
def NondegenerateFact : Prop :=
  ∀ ρ : Rep g G, CharSpace.mk ρ ∈ topStratum G → ∀ u : Z1 ρ, (∀ v : Z1 ρ, omega ρ u.1 v.1 = 0) →
    u ∈ B1 ρ

/-- [H, Theorem 1.7], with [HP, Theorem 4.1] for the symplectic form: the connected pieces of the top
stratum have finite symplectic volume. -/
def FiniteVolumeFact (ν : Measure (CharSpace g G)) : Prop :=
  ∀ x ∈ topStratum (g := g) G, ν (connectedComponentIn (topStratum G) x) < ⊤

/-- [PX, Corollary (0.2)]: the symplectic volume is invariant under the mapping class group, which acts
ergodically on every component. -/
def ErgodicFact (ν : Measure (CharSpace g G)) : Prop :=
  SMulInvariantMeasure (mcg g) (CharSpace g G) ν ∧
    ∀ (x : CharSpace g G) (E : Set (CharSpace g G)), MeasurableSet E →
      (∀ φ : mcg g, (φ • ·) ⁻¹' E = E) →
        ν (connectedComponent x ∩ E) = 0 ∨ ν (connectedComponent x \ E) = 0

variable {g G}

/-- Condition (1): up to inner automorphisms of the surface group, `Λ` contains a positive power of
every twist about a nonseparating simple closed curve. -/
def ContainsTwistPowers [NeZero g] (Λ : Subgroup (mcg g)) : Prop :=
  ∀ ψ : mcg g, ∃ m : ℕ, 0 < m ∧ ∃ φ ∈ Λ, ∃ w : FreeGroup (Gen g), ∀ x,
    PresentedGroup.mk {relator g} (((twist ψ ^ m : mcg g) : MulAut (FreeGroup (Gen g))) x) =
      PresentedGroup.mk {relator g} (w * (φ : MulAut (FreeGroup (Gen g))) x * w⁻¹)

end Facts

/-! ### The example of Section 10 -/

/-- The substitution `a₁ ↦ a₁⁻¹`, `b₁ ↦ a₁ b₁⁻¹ a₁⁻¹`, `a₂ ↦ w a₂⁻¹ w⁻¹`, `b₂ ↦ w a₂ b₂⁻¹ a₂⁻¹ w⁻¹` with
`w = a₁ b₁⁻¹ a₁⁻¹ b₂`. -/
def hypFun : Gen 2 → FreeGroup (Gen 2)
  | (0, false) => (genA 0)⁻¹
  | (0, true) => genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹
  | (1, false) => genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * genA 0 *
      genB 0 * (genA 0)⁻¹
  | (1, true) => genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ *
      (genB 1)⁻¹ * genA 0 * genB 0 * (genA 0)⁻¹

/-- The inverse substitution. -/
def hypInvFun : Gen 2 → FreeGroup (Gen 2)
  | (0, false) => (genA 0)⁻¹
  | (0, true) => genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹
  | (1, false) => (genB 0)⁻¹ * genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0
  | (1, true) => (genB 0)⁻¹ * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0

theorem relator_two :
    relator 2 = ⁅(genA 0 : FreeGroup (Gen 2)), genB 0⁆ * ⁅(genA 1 : FreeGroup (Gen 2)), genB 1⁆ := by
  simp [relator, List.finRange_succ]

theorem lift_hypFun (s : Gen 2) : FreeGroup.lift hypFun (hypInvFun s) = FreeGroup.of s := by
  have h1 : FreeGroup.lift hypFun (genA 0) =
      (genA 0)⁻¹ := FreeGroup.lift_apply_of
  have h2 : FreeGroup.lift hypFun (genB 0) =
      genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ := FreeGroup.lift_apply_of
  have h3 : FreeGroup.lift hypFun (genA 1) =
      genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * genA 0 *
        genB 0 * (genA 0)⁻¹ := FreeGroup.lift_apply_of
  have h4 : FreeGroup.lift hypFun (genB 1) =
      genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ *
        (genB 1)⁻¹ * genA 0 * genB 0 * (genA 0)⁻¹ := FreeGroup.lift_apply_of
  obtain ⟨k, _ | _⟩ := s
  · revert k
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change FreeGroup.lift hypFun ((genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
    · change FreeGroup.lift hypFun ((genB 0)⁻¹ * genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
  · revert k
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change FreeGroup.lift hypFun (genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
    · change FreeGroup.lift hypFun ((genB 0)⁻¹ * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl

theorem lift_hypInvFun (s : Gen 2) : FreeGroup.lift hypInvFun (hypFun s) = FreeGroup.of s := by
  have h1 : FreeGroup.lift hypInvFun (genA 0) =
      (genA 0)⁻¹ := FreeGroup.lift_apply_of
  have h2 : FreeGroup.lift hypInvFun (genB 0) =
      genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ := FreeGroup.lift_apply_of
  have h3 : FreeGroup.lift hypInvFun (genA 1) =
      (genB 0)⁻¹ * genA 1 * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0 := FreeGroup.lift_apply_of
  have h4 : FreeGroup.lift hypInvFun (genB 1) =
      (genB 0)⁻¹ * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ * genB 0 := FreeGroup.lift_apply_of
  obtain ⟨k, _ | _⟩ := s
  · revert k
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change FreeGroup.lift hypInvFun ((genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
    · change FreeGroup.lift hypInvFun (genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * genA 0 *
          genB 0 * (genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
  · revert k
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change FreeGroup.lift hypInvFun (genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl
    · change FreeGroup.lift hypInvFun (genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹ * genB 1 * genA 1 * (genB 1)⁻¹ * (genA 1)⁻¹ *
          (genB 1)⁻¹ * genA 0 * genB 0 * (genA 0)⁻¹) = _
      simp only [map_mul, map_inv, h1, h2, h3, h4, mul_inv_rev, inv_inv,
        mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
      rfl

theorem isConj_lift_hypFun : IsConj (relator 2) (FreeGroup.lift hypFun (relator 2)) := by
  refine isConj_iff.mpr ⟨genA 0 * (genB 0)⁻¹ * (genA 0)⁻¹, ?_⟩
  rw [relator_two, map_mul, lift_commutator, lift_commutator]
  simp only [hypFun, commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]

/-- A lift to the free group of the hyperelliptic involution of the surface of genus two. -/
def hyp : mcg 2 :=
  ⟨autOf hypFun hypInvFun lift_hypFun lift_hypInvFun, isConj_lift_hypFun⟩

/-- The fixed set of the hyperelliptic involution. -/
def hypFixed (G : Type*) [Group G] : Set (CharSpace 2 G) := {x | hyp • x = x}

/-- The special unitary group in dimension three. -/
abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-! ### The main theorems -/

section Theorems

open MeasureTheory Set

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [NeZero g]

/-- **Theorem 1.1.** Let `g ≥ 2`, let `G` be closed and connected, and assume the cited results.
Let `Λ` contain, up to inner automorphisms, a positive power of every twist about a
nonseparating simple closed curve. For every representation `ρ`, with `X` the component of its character,
the following are equivalent: the orbit of the character under `Λ` is dense in `X`; it is real Zariski
dense in `X`; the four tests hold at `ρ`. -/
theorem thm_1_1 (hg : 2 ≤ g) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G)
    -- cited results
    (hgen : LickorishGenerate g) (hcomp : ComponentsFact g G) (htop : TopStratumFact g G)
    (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G)) (hν : IsSymplecticVolume ν)
    (hfin : FiniteVolumeFact g G ν) (herg : ErgodicFact g G ν)
    -- the data of the theorem
    (Λ : Subgroup (mcg g)) (hΛ : ContainsTwistPowers Λ) (ρ : Rep g G) :
    let X := connectedComponent (CharSpace.mk ρ)
    let orbit := MulAction.orbit Λ (CharSpace.mk ρ)
    List.TFAE [X ⊆ closure orbit, ZariskiDenseIn orbit X,
      CentralizerTest ρ ∧ AbelianTest ρ ∧ AlgebraTest ρ ∧ MotionTest ρ] := by
  sorry

/-- **Theorem 1.2.** Let `g ≥ 2`, let `G` be closed and connected, and assume the cited results.
Let `Λ` contain, up to inner automorphisms, a positive power of every twist about a
nonseparating simple closed curve. Let `X` be a component and `μ` the symplectic volume on `X`, normalized
to mass one. Then `μ` is a `Λ`-invariant probability giving full mass to the characters whose orbit is dense in `X`,
and it is the only one. Every ergodic `Λ`-invariant probability on `X` different from `μ` is supported in
the zero set of an invariant polynomial that does not vanish on all of `X`. -/
theorem thm_1_2 (hg : 2 ≤ g) (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G)
    -- cited results
    (hgen : LickorishGenerate g) (hcomp : ComponentsFact g G) (htop : TopStratumFact g G)
    (hnd : NondegenerateFact g G) (ν : Measure (CharSpace g G)) (hν : IsSymplecticVolume ν)
    (hfin : FiniteVolumeFact g G ν) (herg : ErgodicFact g G ν)
    -- the data of the theorem
    (Λ : Subgroup (mcg g)) (hΛ : ContainsTwistPowers Λ) (ρ₀ : Rep g G) :
    let X := connectedComponent (CharSpace.mk ρ₀)
    let μ := (ν X)⁻¹ • ν.restrict X
    let good : Set (CharSpace g G) := {x | X ⊆ closure (MulAction.orbit Λ x)}
    (IsProbabilityMeasure μ ∧ SMulInvariantMeasure Λ (CharSpace g G) μ ∧ ∀ᵐ x ∂μ, x ∈ good) ∧
    (∀ μ' : Measure (CharSpace g G), IsProbabilityMeasure μ' → μ' Xᶜ = 0 →
      SMulInvariantMeasure Λ (CharSpace g G) μ' → (∀ᵐ x ∂μ', x ∈ good) → μ' = μ) ∧
    (∀ μ' : Measure (CharSpace g G), IsProbabilityMeasure μ' → μ' Xᶜ = 0 →
      ErgodicSMul Λ (CharSpace g G) μ' → μ' ≠ μ →
        ∃ p, IsInvariantPoly (g := g) G p ∧ μ' (zeroSet p)ᶜ = 0 ∧ ¬ X ⊆ zeroSet p) := by
  sorry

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
  sorry

end Theorems

end GoldmanDenseOrbits
