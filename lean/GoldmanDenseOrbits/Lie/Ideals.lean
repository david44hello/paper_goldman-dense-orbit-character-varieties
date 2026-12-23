-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Stable subspaces of the Lie algebra

The Lie algebra is the orthogonal sum of its centre and its finitely many simple ideals. Distinct simple
ideals commute, and a map of a simple ideal that commutes with the adjoint action is a real scalar.

`AdjointFacts G` collects what is used about the exponential map.
-/

@[expose] public noncomputable section

open Set

namespace GoldmanDenseOrbits

variable {n : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

variable (G) in
/-- The facts on the adjoint action that the structure of the Lie algebra rests on. -/
structure AdjointFacts : Prop where
  ad_mem : ∀ (h : G), ∀ X ∈ lieAlg G, Ad h X ∈ lieAlg G
  skew : ∀ X ∈ lieAlg G, star X = -X
  bracket_mem : ∀ W : Submodule ℝ (Mat n), (∀ h : G, ∀ Y ∈ W, Ad h Y ∈ W) →
    ∀ X ∈ lieAlg G, ∀ Y ∈ W, X * Y - Y * X ∈ W
  map_bracket : ∀ (T : Module.End ℝ (Mat n)) (Y : Mat n), (∀ h : G, T (Ad h Y) = Ad h (T Y)) →
    ∀ X ∈ lieAlg G, T (X * Y - Y * X) = X * T Y - T Y * X
  fixed : ∀ X, (∀ Y ∈ lieAlg G, Y * X = X * Y) → ∀ h : G, Ad h X = X

/-! ### The inner product -/

theorem ip_sub_left (X Y Z : Mat n) : ip (X - Y) Z = ip X Z - ip Y Z :=
  LinearMap.map_sub₂ (ipForm n) X Y Z

private theorem ip_smul_right (r : ℝ) (X Y : Mat n) : ip X (r • Y) = r * ip X Y :=
  map_smul (ipForm n X) r Y

@[simp] theorem ip_zero_left (Y : Mat n) : ip 0 Y = 0 := by simp [ip]

@[simp] theorem ip_zero_right (X : Mat n) : ip X 0 = 0 := by simp [ip]

theorem ip_Ad_left (h : G) (X Y : Mat n) : ip (Ad h X) Y = ip X (Ad h⁻¹ Y) := by
  rw [← ip_Ad h X, ← Ad_mul, mul_inv_cancel, Ad_one]

/-- The inner product is invariant under commutators with skew-Hermitian matrices. -/
theorem ip_bracket {Y : Mat n} (hY : star Y = -Y) (X Z : Mat n) :
    ip (X * Y - Y * X) Z = ip X (Y * Z - Z * Y) := by
  have h1 : Matrix.trace ((X * Y - Y * X) * star Z) = Matrix.trace (X * star (Y * Z - Z * Y)) := by
    have h2 : Matrix.trace (Y * X * star Z) = Matrix.trace (X * (star Z * Y)) := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, mul_assoc]
    have h3 : star (Y * Z - Z * Y) = Y * star Z - star Z * Y := by
      rw [star_sub, star_mul, star_mul, hY, mul_neg, neg_mul]
      abel
    rw [h3, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h2, mul_assoc]
  rw [ip, ip, h1]

/-! ### Stable subspaces -/

/-- The orthogonal complement of `W` inside `K`. -/
def orthIn (K W : Submodule ℝ (Mat n)) : Submodule ℝ (Mat n) where
  carrier := {X | X ∈ K ∧ ∀ Y ∈ W, ip X Y = 0}
  zero_mem' := ⟨K.zero_mem, fun _ _ => ip_zero_left _⟩
  add_mem' := fun {X Y} hX hY => ⟨K.add_mem hX.1 hY.1, fun Z hZ => by
    rw [ip_add_left, hX.2 Z hZ, hY.2 Z hZ, add_zero]⟩
  smul_mem' := fun r X hX => ⟨K.smul_mem r hX.1, fun Z hZ => by
    rw [ip_smul_left, hX.2 Z hZ, mul_zero]⟩

theorem mem_orthIn {K W : Submodule ℝ (Mat n)} {X : Mat n} :
    X ∈ orthIn K W ↔ X ∈ K ∧ ∀ Y ∈ W, ip X Y = 0 := Iff.rfl

/-- The complement of a stable subspace is stable. -/
theorem Ad_mem_orthIn {K W : Submodule ℝ (Mat n)} (hK : ∀ h : G, ∀ X ∈ K, Ad h X ∈ K)
    (hW : ∀ h : G, ∀ X ∈ W, Ad h X ∈ W) (h : G) (X : Mat n) (hX : X ∈ orthIn K W) :
    Ad h X ∈ orthIn K W :=
  ⟨hK h X hX.1, fun Y hY => by rw [ip_Ad_left]; exact hX.2 _ (hW _ _ hY)⟩

/-- `K` is the sum of a subspace and its complement. -/
theorem exists_add_orthIn {K W : Submodule ℝ (Mat n)} (hWK : W ≤ K) {X : Mat n} (hX : X ∈ K) :
    ∃ A ∈ W, ∃ B ∈ orthIn K W, X = A + B :=
  ⟨orthProj W X, orthProj_mem W X, X - orthProj W X,
    ⟨K.sub_mem hX (hWK (orthProj_mem W X)), fun _ hY => ip_sub_orthProj W X hY⟩, by abel⟩

theorem orthIn_inf {K W : Submodule ℝ (Mat n)} {X : Mat n} (hX : X ∈ orthIn K W) (hW : X ∈ W) :
    X = 0 :=
  ip_self_eq_zero.mp (hX.2 X hW)

theorem Ad_eq_of_mem_centre {X : Mat n} (hX : X ∈ centreAlg G) (h : G) : Ad h X = X := by
  have := (Submodule.mem_iInf _).mp hX.2 h
  simpa [sub_eq_zero] using this

theorem isAdStable_centre : IsAdStable G (centreAlg G) :=
  ⟨inf_le_left, fun h X hX => by rwa [Ad_eq_of_mem_centre hX h]⟩

theorem mem_centre {X : Mat n} (hX : X ∈ lieAlg G) (h : ∀ h : G, Ad h X = X) : X ∈ centreAlg G :=
  ⟨hX, (Submodule.mem_iInf _).mpr fun k => by simp [h k]⟩

/-- The centre commutes with the Lie algebra. -/
theorem centre_comm (F : AdjointFacts G) {X Y : Mat n} (hX : X ∈ lieAlg G) (hY : Y ∈ centreAlg G) :
    X * Y = Y * X := by
  have h1 := F.bracket_mem (Submodule.span ℝ {Y}) (fun h Z hZ => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hZ
    rw [map_smul, Ad_eq_of_mem_centre hY]
    exact hZ) X hX Y (Submodule.mem_span_singleton_self Y)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h1
  have h3 : ip (X * Y - Y * X) Y = 0 := by
    have h4 := ip_bracket (F.skew Y hY.1) X Y
    rwa [sub_self, ip_zero_right] at h4
  have h4 : X * Y - Y * X = 0 := by
    rw [← ip_self_eq_zero]
    conv_lhs => rw [← hr, ip_smul_right]
    rw [hr, h3, mul_zero]
  exact sub_eq_zero.mp h4

/-! ### Simple ideals -/

theorem IsSimpleIdeal.ne_bot {W : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W) : W ≠ ⊥ :=
  fun h => hW.2.1 (h ▸ bot_le)

/-- A stable subspace of a simple ideal that contains all commutators is everything: otherwise the ideal
is commutative, commutes with its complement as well, and lies in the centre. -/
theorem IsSimpleIdeal.eq_of_brackets (F : AdjointFacts G) {W U : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (hU : U ≤ W) (hUs : ∀ h : G, ∀ X ∈ U, Ad h X ∈ U)
    (hb : ∀ X ∈ W, ∀ Y ∈ W, X * Y - Y * X ∈ U) : U = W := by
  rcases hW.2.2 U hU ⟨hU.trans hW.1.1, hUs⟩ with h0 | h1
  · refine absurd (fun X hX => ?_) hW.2.1
    have hX𝔤 := hW.1.1 hX
    refine mem_centre hX𝔤 (F.fixed X fun Y hY => ?_)
    obtain ⟨A, hA, B, hB, rfl⟩ := exists_add_orthIn hW.1.1 hY
    have h2 : A * X - X * A = 0 := by simpa [h0] using hb A hA X hX
    have h3 : B * X - X * B ∈ W := F.bracket_mem W hW.1.2 B hB.1 X hX
    have h4 : X * B - B * X ∈ orthIn (lieAlg G) W :=
      F.bracket_mem _ (Ad_mem_orthIn F.ad_mem hW.1.2) X hX𝔤 B hB
    have h5 : B * X - X * B = 0 := by
      refine orthIn_inf (K := lieAlg G) ?_ h3
      rw [← neg_sub]
      exact Submodule.neg_mem _ h4
    rw [add_mul, mul_add, sub_eq_zero.mp h2, sub_eq_zero.mp h5]
  · exact h1

/-- A simple ideal is orthogonal to every stable subspace that commutes with it. -/
theorem IsSimpleIdeal.orth_of_commute (F : AdjointFacts G) {W K : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (hK : ∀ h : G, ∀ X ∈ K, Ad h X ∈ K)
    (hc : ∀ X ∈ W, ∀ Y ∈ K, X * Y = Y * X) : ∀ X ∈ W, ∀ Y ∈ K, ip X Y = 0 := by
  have h1 : orthIn W K = W := by
    refine hW.eq_of_brackets F (fun X hX => hX.1) (Ad_mem_orthIn hW.1.2 hK) fun X hX Y hY => ?_
    refine ⟨F.bracket_mem W hW.1.2 X (hW.1.1 hX) Y hY, fun Z hZ => ?_⟩
    rw [ip_bracket (F.skew Y (hW.1.1 hY)), hc Y hY Z hZ, sub_self, ip_zero_right]
  intro X hX
  rw [← h1] at hX
  exact hX.2

/-- Distinct simple ideals meet in zero. -/
theorem IsSimpleIdeal.inf_eq_bot {W W' : Submodule ℝ (Mat n)} (hW : IsSimpleIdeal G W)
    (hW' : IsSimpleIdeal G W') (hne : W ≠ W') : W ⊓ W' = ⊥ := by
  have hs : IsAdStable G (W ⊓ W') :=
    ⟨inf_le_left.trans hW.1.1, fun h X hX => ⟨hW.1.2 h X hX.1, hW'.1.2 h X hX.2⟩⟩
  rcases hW.2.2 _ inf_le_left hs with h | h
  · exact h
  · rcases hW'.2.2 W (inf_eq_left.mp h) hW.1 with h1 | h1
    · exact absurd h1 hW.ne_bot
    · exact absurd h1 hne

/-- Distinct simple ideals commute. -/
theorem IsSimpleIdeal.commute (F : AdjointFacts G) {W W' : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (hW' : IsSimpleIdeal G W') (hne : W ≠ W') :
    ∀ X ∈ W, ∀ Y ∈ W', X * Y = Y * X := by
  intro X hX Y hY
  have h1 : X * Y - Y * X ∈ W' := F.bracket_mem W' hW'.1.2 X (hW.1.1 hX) Y hY
  have h2 : X * Y - Y * X ∈ W := by
    rw [← neg_sub]
    exact W.neg_mem (F.bracket_mem W hW.1.2 Y (hW'.1.1 hY) X hX)
  have h3 : X * Y - Y * X ∈ W ⊓ W' := ⟨h2, h1⟩
  rw [hW.inf_eq_bot hW' hne] at h3
  exact sub_eq_zero.mp h3

theorem IsSimpleIdeal.orth (F : AdjointFacts G) {W W' : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (hW' : IsSimpleIdeal G W') (hne : W ≠ W') :
    ∀ X ∈ W, ∀ Y ∈ W', ip X Y = 0 :=
  hW.orth_of_commute F hW'.1.2 (hW.commute F hW' hne)

theorem IsSimpleIdeal.orth_centre (F : AdjointFacts G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) : ∀ X ∈ W, ∀ Y ∈ centreAlg G, ip X Y = 0 :=
  hW.orth_of_commute F isAdStable_centre.2 fun _ hX _ hY => centre_comm F (hW.1.1 hX) hY

/-- There are finitely many simple ideals: nonzero vectors in them are orthogonal, hence independent. -/
theorem finite_simpleIdeals (F : AdjointFacts G) : {W | IsSimpleIdeal G W}.Finite := by
  have h1 : ∀ W : {W | IsSimpleIdeal G W}, ∃ X ∈ W.1, X ≠ 0 := fun W =>
    Submodule.exists_mem_ne_zero_of_ne_bot (IsSimpleIdeal.ne_bot W.2)
  choose v hv hv0 using h1
  have h2 : LinearIndependent ℝ v := by
    refine LinearMap.linearIndependent_of_isOrthoᵢ (B := ipForm n) ?_ fun W h => ?_
    · rw [LinearMap.isOrthoᵢ_def]
      intro W W' hne
      exact IsSimpleIdeal.orth F W.2 W'.2 (fun h => hne (Subtype.ext h)) _ (hv W) _ (hv W')
    · exact hv0 W (ip_self_eq_zero.mp h)
  have := h2.finite_of_isNoetherian
  exact Set.toFinite _

/-- Every nonzero stable subspace contains an irreducible one. -/
theorem exists_irreducible {K : Submodule ℝ (Mat n)} (hK : IsAdStable G K) (h0 : K ≠ ⊥) :
    ∃ U ≤ K, U ≠ ⊥ ∧ IsAdStable G U ∧ ∀ U' ≤ U, IsAdStable G U' → U' = ⊥ ∨ U' = U := by
  obtain ⟨U, ⟨h1, h2, h3⟩, h4⟩ := (wellFounded_lt (α := Submodule ℝ (Mat n))).has_min
    {U | U ≤ K ∧ U ≠ ⊥ ∧ IsAdStable G U} ⟨K, le_rfl, h0, hK⟩
  refine ⟨U, h1, h2, h3, fun U' hU' hs => ?_⟩
  by_cases h5 : U' = ⊥
  · exact .inl h5
  · exact .inr (eq_of_le_of_not_lt hU' (h4 U' ⟨hU'.trans h1, h5, hs⟩))

/-- The Lie algebra is the sum of its centre and its simple ideals. -/
theorem centre_sup_simpleIdeals (F : AdjointFacts G) :
    centreAlg G ⊔ sSup {W | IsSimpleIdeal G W} = lieAlg G := by
  set S := centreAlg G ⊔ sSup {W | IsSimpleIdeal G W} with hS
  have hle : S ≤ lieAlg G := sup_le inf_le_left (sSup_le fun W hW => hW.1.1)
  have hmem : ∀ W, IsSimpleIdeal G W → W ≤ S := fun W hW =>
    (le_sSup (show W ∈ {W | IsSimpleIdeal G W} from hW)).trans le_sup_right
  have hSs : ∀ h : G, ∀ X ∈ S, Ad h X ∈ S := by
    intro h
    have h1 : S ≤ S.comap (Ad h) :=
      sup_le (fun X hX => le_sup_left (a := centreAlg G) (isAdStable_centre.2 h X hX))
        (sSup_le fun W hW X hX => hmem W hW (hW.1.2 h X hX))
    exact h1
  have hC : orthIn (lieAlg G) S = ⊥ := by
    by_contra h0
    obtain ⟨U, h1, h2, h3, h4⟩ := exists_irreducible
      (K := orthIn (lieAlg G) S) ⟨fun X hX => hX.1, Ad_mem_orthIn F.ad_mem hSs⟩ h0
    have h5 : U ≤ S := by
      by_cases h6 : U ≤ centreAlg G
      · exact h6.trans le_sup_left
      · exact hmem U ⟨h3, h6, h4⟩
    exact h2 ((Submodule.eq_bot_iff U).mpr fun X hX => orthIn_inf (h1 hX) (h5 hX))
  refine le_antisymm hle fun X hX => ?_
  obtain ⟨A, hA, B, hB, rfl⟩ := exists_add_orthIn hle hX
  rw [hC, Submodule.mem_bot] at hB
  rwa [hB, add_zero]

/-! ### Scalars -/

/-- A map symmetric for a positive definite form has a real eigenvector. -/
theorem exists_eigenvector {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ x y, B x y = B y x)
    (hnn : ∀ x, 0 ≤ B x x) (hdef : ∀ x, B x x = 0 → x = 0) (T : Module.End ℝ E)
    (hT : ∀ x y, B (T x) y = B x (T y)) : ∃ (c : ℝ) (x : E), x ≠ 0 ∧ T x = c • x := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hsymm y x
      re_inner_nonneg := hnn
      add_left := fun x y z => LinearMap.map_add₂ B x y z
      smul_left := fun x y r => LinearMap.map_smul₂ B r x y
      definite := hdef }
  let : NormedAddCommGroup E := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  have h1 : T.IsSymmetric := hT
  obtain ⟨x, hx⟩ := h1.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  exact ⟨_, x, hx.2, hx.apply_eq_smul⟩

/-- A map of a simple ideal that commutes with the adjoint action is symmetric: the antisymmetric part
of the form `⟨T X, Y⟩` vanishes on commutators. -/
theorem IsSimpleIdeal.symmetric (F : AdjointFacts G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (T : Module.End ℝ (Mat n)) (hTW : ∀ X ∈ W, T X ∈ W)
    (hT : ∀ h : G, ∀ X ∈ W, T (Ad h X) = Ad h (T X)) :
    ∀ X ∈ W, ∀ Z ∈ W, ip (T X) Z = ip X (T Z) := by
  let U : Submodule ℝ (Mat n) :=
    { carrier := {X | X ∈ W ∧ ∀ Z ∈ W, ip (T X) Z = ip X (T Z)}
      zero_mem' := ⟨W.zero_mem, fun Z _ => by rw [map_zero, ip_zero_left, ip_zero_left]⟩
      add_mem' := fun {X Y} hX hY => ⟨W.add_mem hX.1 hY.1, fun Z hZ => by
        rw [map_add, ip_add_left, ip_add_left, hX.2 Z hZ, hY.2 Z hZ]⟩
      smul_mem' := fun r X hX => ⟨W.smul_mem r hX.1, fun Z hZ => by
        rw [map_smul, ip_smul_left, ip_smul_left, hX.2 Z hZ]⟩ }
  have hbr : ∀ X ∈ W, ∀ Y ∈ W, T (X * Y - Y * X) = X * T Y - T Y * X := fun X hX Y hY =>
    F.map_bracket T Y (fun h => hT h Y hY) X (hW.1.1 hX)
  have hbr' : ∀ X ∈ W, ∀ Y ∈ W, T (X * Y - Y * X) = T X * Y - Y * T X := fun X hX Y hY => by
    rw [← neg_sub, map_neg, hbr Y hY X hX, neg_sub]
  have h1 : U = W := by
    refine hW.eq_of_brackets F (fun X hX => hX.1) (fun h X hX => ?_) fun X hX Y hY => ?_
    · refine ⟨hW.1.2 h X hX.1, fun Z hZ => ?_⟩
      rw [hT h X hX.1, ip_Ad_left, ip_Ad_left, hX.2 _ (hW.1.2 _ Z hZ), hT _ Z hZ]
    · refine ⟨F.bracket_mem W hW.1.2 X (hW.1.1 hX) Y hY, fun Z hZ => ?_⟩
      rw [hbr X hX Y hY, ip_bracket (F.skew _ (hW.1.1 (hTW Y hY))),
        ip_bracket (F.skew _ (hW.1.1 hY)), ← hbr' Y hY Z hZ, hbr Y hY Z hZ]
  intro X hX
  rw [← h1] at hX
  exact hX.2

/-- A map of a simple ideal that commutes with the adjoint action is a real scalar. -/
theorem IsSimpleIdeal.scalar (F : AdjointFacts G) {W : Submodule ℝ (Mat n)}
    (hW : IsSimpleIdeal G W) (T : Module.End ℝ (Mat n)) (hTW : ∀ X ∈ W, T X ∈ W)
    (hT : ∀ h : G, ∀ X ∈ W, T (Ad h X) = Ad h (T X)) : ∃ c : ℝ, ∀ X ∈ W, T X = c • X := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.ne_bot
  obtain ⟨c, x, hx0, hx⟩ := exists_eigenvector ((ipForm n).restrict W)
    (fun x y => ip_comm x.1 y.1) (fun x => ip_self_nonneg x.1)
    (fun x h => Subtype.ext (ip_self_eq_zero.mp h)) (T.restrict hTW)
    (fun x y => hW.symmetric F T hTW hT x.1 x.2 y.1 y.2)
  have hx' : T x.1 = c • x.1 := congrArg Subtype.val hx
  let U : Submodule ℝ (Mat n) := W ⊓ LinearMap.ker (T - c • LinearMap.id)
  have hmem : ∀ X, X ∈ U ↔ X ∈ W ∧ T X = c • X := fun X => by
    simp [U, sub_eq_zero]
  have hUs : IsAdStable G U := by
    refine ⟨inf_le_left.trans hW.1.1, fun h X hX => ?_⟩
    rw [hmem] at hX ⊢
    exact ⟨hW.1.2 h X hX.1, by rw [hT h X hX.1, hX.2, map_smul]⟩
  refine ⟨c, fun X hX => ?_⟩
  rcases hW.2.2 U inf_le_left hUs with h | h
  · have h1 : x.1 ∈ U := (hmem _).mpr ⟨x.2, hx'⟩
    rw [h, Submodule.mem_bot] at h1
    exact absurd (Subtype.ext h1) hx0
  · rw [← h] at hX
    exact ((hmem X).mp hX).2

end GoldmanDenseOrbits
