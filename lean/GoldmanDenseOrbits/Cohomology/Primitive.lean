-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Volume

/-!
# Primitives of the cup product on the free group

On the free group the cup product of two cocycles has a primitive `b`, that is
`b (x y) = b x + b y + ⟨u x, Ad ρ(x) (v y)⟩`. For every primitive the value on the relator is `ω (u, v)`.
-/

@[expose] public noncomputable section

open scoped commutatorElement
open Set

namespace GoldmanDenseOrbits

/-- On a free group every 2-cocycle has a primitive with prescribed values on the generators. -/
theorem exists_primitive {S A : Type*} [AddCommGroup A] (a : FreeGroup S → A →+ A)
    (ha1 : ∀ m, a 1 m = m) (ha : ∀ x y m, a (x * y) m = a x (a y m))
    (c : FreeGroup S → FreeGroup S → A) (hc1 : ∀ x, c 1 x = 0)
    (hc : ∀ x y z, c x y + c (x * y) z = a x (c y z) + c x (y * z)) (f : S → A) :
    ∃ b : FreeGroup S → A, (∀ s, b (.of s) = f s) ∧
      ∀ x y, b (x * y) = b x + a x (b y) + c x y := by
  -- the extension of the free group given by the cocycle
  letI : Mul (FreeGroup S × A) := ⟨fun p q => (p.1 * q.1, p.2 + a p.1 q.2 + c p.1 q.1)⟩
  letI : One (FreeGroup S × A) := ⟨(1, 0)⟩
  letI : Inv (FreeGroup S × A) := ⟨fun p => (p.1⁻¹, -(a p.1⁻¹ p.2) - c p.1⁻¹ p.1)⟩
  have hmul : ∀ p q : FreeGroup S × A, p * q = (p.1 * q.1, p.2 + a p.1 q.2 + c p.1 q.1) :=
    fun _ _ => rfl
  have hone : (1 : FreeGroup S × A) = (1, 0) := rfl
  have hinv : ∀ p : FreeGroup S × A, p⁻¹ = (p.1⁻¹, -(a p.1⁻¹ p.2) - c p.1⁻¹ p.1) := fun _ => rfl
  letI : Group (FreeGroup S × A) := Group.ofLeftAxioms
    (fun p q r => by
      have h := hc p.1 q.1 r.1
      simp only [hmul, map_add, ha, Prod.mk.injEq, mul_assoc, true_and]
      have h' : c (p.1 * q.1) r.1 = a p.1 (c q.1 r.1) + c p.1 (q.1 * r.1) - c p.1 q.1 := by
        rw [← h]; abel
      rw [h']; abel)
    (fun p => by simp [hmul, hone, ha1, hc1])
    (fun p => by simp only [hmul, hinv, hone, inv_mul_cancel, Prod.mk.injEq, true_and]; abel)
  let φ : FreeGroup S →* FreeGroup S × A := FreeGroup.lift fun s => (.of s, f s)
  let π : FreeGroup S × A →* FreeGroup S := ⟨⟨Prod.fst, rfl⟩, fun _ _ => rfl⟩
  have h1 : π.comp φ = MonoidHom.id _ := by
    ext s; simp [φ, π]
  have h2 : ∀ x, (φ x).1 = x := fun x => DFunLike.congr_fun h1 x
  refine ⟨fun x => (φ x).2, fun s => by simp [φ], fun x y => ?_⟩
  change (φ (x * y)).2 = _
  rw [map_mul, hmul, h2, h2]

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- The image of a word in the surface group. -/
abbrev wordMk (x : FreeGroup (Gen g)) : SurfaceGroup g := PresentedGroup.mk {relator g} x

theorem wordMk_one : wordMk (1 : FreeGroup (Gen g)) = 1 := rfl

theorem wordMk_mul (x y : FreeGroup (Gen g)) : wordMk (x * y) = wordMk x * wordMk y := map_mul _ x y

theorem wordMk_inv (x : FreeGroup (Gen g)) : wordMk x⁻¹ = (wordMk x)⁻¹ := map_inv _ x

theorem wordMk_relator : wordMk (relator g) = 1 := PresentedGroup.one_of_mem (mem_singleton _)

theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z := by
  simp [ip, sub_mul]

theorem ip_neg_left (X Y : Mat n) : ip (-X) Y = - ip X Y := by simp [ip]

theorem ip_neg_right (X Y : Mat n) : ip X (-Y) = - ip X Y := by simp [ip]

variable {ρ : Rep g G}

theorem ev_one : ρ.ev 1 = 1 := map_one ρ.toSurfaceGroupHom

theorem ev_mul (x y : SurfaceGroup g) : ρ.ev (x * y) = ρ.ev x * ρ.ev y :=
  map_mul ρ.toSurfaceGroupHom x y

theorem ev_mk (x : FreeGroup (Gen g)) : ρ.ev (wordMk x) = ρ.hom x := ρ.toSurfaceGroupHom_mk x

theorem Z1_mul {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (x y : SurfaceGroup g) :
    u (x * y) = u x + Ad (ρ.ev x) (u y) := hu.2 x y

theorem Z1_one {u : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) : u 1 = 0 := by
  have h := Z1_mul hu 1 1
  rw [mul_one, ev_one, Ad_one] at h
  simpa using h

/-- A primitive of the cup product of `u` and `v`. -/
def IsPrim (ρ : Rep g G) (u v : SurfaceGroup g → Mat n) (b : FreeGroup (Gen g) → ℝ) : Prop :=
  ∀ x y, b (x * y) = b x + b y + ip (u (wordMk x)) (Ad (ρ.ev (wordMk x)) (v (wordMk y)))

theorem exists_prim {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 ρ) (hv : v ∈ Z1 ρ) :
    ∃ b, IsPrim ρ u v b := by
  obtain ⟨b, -, hb⟩ := exists_primitive (S := Gen g) (A := ℝ) (fun _ => AddMonoidHom.id ℝ)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun x y => ip (u (wordMk x)) (Ad (ρ.ev (wordMk x)) (v (wordMk y))))
    (fun x => by simp only [map_one, Z1_one hu]; simp [ip])
    (fun x y z => by
      simp only [map_mul, Z1_mul hu, Z1_mul hv, ev_mul, Ad_mul, map_add, ip_add_left, ip_add_right,
        ip_Ad, AddMonoidHom.id_apply]
      ring) (fun _ => 0)
  exact ⟨b, fun x y => by simpa using hb x y⟩

theorem IsPrim.one {u v : SurfaceGroup g → Mat n} {b : FreeGroup (Gen g) → ℝ} (hb : IsPrim ρ u v b)
    (hu : u ∈ Z1 ρ) : b 1 = 0 := by
  have h := hb 1 1
  simp only [map_one, Z1_one hu, mul_one] at h
  simp [ip] at h
  linarith

theorem IsPrim.inv {u v : SurfaceGroup g → Mat n} {b : FreeGroup (Gen g) → ℝ} (hb : IsPrim ρ u v b)
    (hu : u ∈ Z1 ρ) (x : FreeGroup (Gen g)) :
    b x⁻¹ = - b x - ip (u (wordMk x)) (Ad (ρ.ev (wordMk x)) (v (wordMk x)⁻¹)) := by
  have h := hb x x⁻¹
  rw [mul_inv_cancel, hb.one hu, wordMk_inv] at h
  linarith

/-! ### The value on the relator -/

/-- The letters of the relator in the free group. -/
def letters (g : ℕ) : List (FreeGroup (Gen g)) :=
  (List.finRange g).flatMap fun i => [genA i, genB i, (genA i)⁻¹, (genB i)⁻¹]

theorem letters_prod : (letters g).prod = relator g := by
  have h : ∀ l : List (Fin g), (l.flatMap fun i => [genA i, genB i, (genA i)⁻¹, (genB i)⁻¹]).prod =
      (l.map fun i => ⁅genA i, genB i⁆).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih, commutatorElement_def, mul_assoc]
  exact h _

theorem letters_map : (letters g).map wordMk = relatorLetters g := by
  simp only [letters, relatorLetters, List.map_flatMap, List.map_cons, List.map_nil, map_inv]
  rfl

/-- One term of the cup product along a word, starting at `q`. -/
def cupTerm (ρ : Rep g G) (u v : SurfaceGroup g → Mat n) (q : SurfaceGroup g)
    (M : List (SurfaceGroup g)) (k : Fin M.length) : ℝ :=
  ip (u (q * (M.take k).prod)) (Ad (ρ.ev (q * (M.take k).prod)) (v (M.get k)))

theorem sum_cupTerm_cons (u v : SurfaceGroup g → Mat n) (q m : SurfaceGroup g)
    (M : List (SurfaceGroup g)) : ∑ k, cupTerm ρ u v q (m :: M) k =
      ip (u q) (Ad (ρ.ev q) (v m)) + ∑ k, cupTerm ρ u v (q * m) M k := by
  refine (Fin.sum_univ_succ (n := M.length) (cupTerm ρ u v q (m :: M))).trans ?_
  congr 1
  · simp [cupTerm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp [cupTerm, mul_assoc]

theorem IsPrim.prod {u v : SurfaceGroup g → Mat n} {b : FreeGroup (Gen g) → ℝ}
    (hb : IsPrim ρ u v b) (L : List (FreeGroup (Gen g))) : ∀ p : FreeGroup (Gen g),
      b (p * L.prod) = b p + (L.map b).sum + ∑ k, cupTerm ρ u v (wordMk p) (L.map wordMk) k := by
  induction L with
  | nil => intro p; simp
  | cons l L ih =>
    intro p
    have h1 := ih (p * l)
    rw [mul_assoc, hb p l, wordMk_mul] at h1
    rw [List.prod_cons, h1, List.map_cons, List.map_cons, sum_cupTerm_cons, List.sum_cons]
    ring

/-- **Every primitive takes the value `ω (u, v)` on the relator.** -/
theorem IsPrim.value {u v : SurfaceGroup g → Mat n} {b : FreeGroup (Gen g) → ℝ}
    (hb : IsPrim ρ u v b) (hu : u ∈ Z1 ρ) : b (relator g) = omega ρ u v := by
  have h1 := hb.prod (letters g) 1
  rw [one_mul, letters_prod, hb.one hu, letters_map, wordMk_one] at h1
  simp only [cupTerm, one_mul, zero_add] at h1
  have h2 : ((letters g).map b).sum =
      - ∑ s : Gen g, ip (u (PresentedGroup.of s))
        (Ad (ρ.ev (PresentedGroup.of s)) (v (PresentedGroup.of s)⁻¹)) := by
    have h3 : ∀ l : List (Fin g),
        ((l.flatMap fun i => [genA i, genB i, (genA i)⁻¹, (genB i)⁻¹]).map b).sum =
          (l.map fun i => b (genA i) + b (genB i) + b (genA i)⁻¹ + b (genB i)⁻¹).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
          List.sum_cons, List.map_nil, List.sum_nil]
        ring
    rw [letters, h3, ← Fin.sum_univ_def, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, hb.inv hu, hb.inv hu]
    change _ = -(ip (u (wordMk (genB i))) (Ad (ρ.ev (wordMk (genB i))) (v (wordMk (genB i))⁻¹)) +
      ip (u (wordMk (genA i))) (Ad (ρ.ev (wordMk (genA i))) (v (wordMk (genA i))⁻¹)))
    ring
  rw [h1, h2, omega]
  ring

end GoldmanDenseOrbits
