-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Main.Plan

/-!
# Components of the character space

The product of commutators of lifts to the covering group is the only invariant of a component. So the
components are open, mapping classes preserve them, and every handle can be prescribed inside a component.
-/

@[expose] public noncomputable section

open scoped commutatorElement Topology
open Set

namespace GoldmanDenseOrbits

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

section Lifts

variable {H K : Type*} [Group H] [Group K] (pr : K →* H)

/-- The value of a word on lifts is a lift of the value of the word. -/
theorem pr_lift {S : Type*} (a : S → K) (w : FreeGroup S) :
    pr (FreeGroup.lift a w) = FreeGroup.lift (fun s => pr (a s)) w := by
  have h : pr.comp (FreeGroup.lift a) = FreeGroup.lift (fun s => pr (a s)) := by ext s; simp
  exact DFunLike.congr_fun h w

/-- Commutators do not see central factors. -/
theorem commutator_central_mul {a b c d : K} (hc : c ∈ Subgroup.center K) (hd : d ∈ Subgroup.center K) :
    ⁅c * a, d * b⁆ = ⁅a, b⁆ := by
  have h1 := Subgroup.mem_center_iff.mp hc
  have h2 := Subgroup.mem_center_iff.mp hd
  have h3 : ∀ x, x * c⁻¹ = c⁻¹ * x := Subgroup.mem_center_iff.mp (inv_mem hc)
  have h4 : ∀ x, x * d⁻¹ = d⁻¹ * x := Subgroup.mem_center_iff.mp (inv_mem hd)
  simp only [commutatorElement_def, mul_inv_rev]
  calc c * a * (d * b) * (a⁻¹ * c⁻¹) * (b⁻¹ * d⁻¹)
      = c * (a * d) * b * (a⁻¹ * c⁻¹) * (b⁻¹ * d⁻¹) := by group
    _ = c * d * a * b * (a⁻¹ * c⁻¹) * (b⁻¹ * d⁻¹) := by rw [h2 a]; group
    _ = c * d * a * b * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [h3 a⁻¹, h4 b⁻¹]; group
    _ = c * d * ((a * b) * c⁻¹) * (a⁻¹ * d⁻¹) * b⁻¹ := by group
    _ = c * d * c⁻¹ * d⁻¹ * (a * b * a⁻¹ * b⁻¹) := by
        rw [h3 (a * b), h4 a⁻¹]
        calc _ = c * d * c⁻¹ * ((a * b) * d⁻¹) * a⁻¹ * b⁻¹ := by group
          _ = _ := by rw [h4 (a * b)]; group
    _ = a * b * a⁻¹ * b⁻¹ := by
        rw [show c * d * c⁻¹ * d⁻¹ = 1 by rw [← h1 d]; group, one_mul]

/-- The value of the relator does not depend on the choice of lifts. -/
theorem lift_relator_congr (hker : pr.ker ≤ Subgroup.center K) {a b : Gen g → K}
    (h : ∀ s, pr (a s) = pr (b s)) :
    FreeGroup.lift a (relator g) = FreeGroup.lift b (relator g) := by
  have h1 : ∀ s, ∃ c ∈ Subgroup.center K, a s = c * b s := fun s =>
    ⟨a s * (b s)⁻¹, hker (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]), by group⟩
  choose c hc hab using h1
  rw [lift_relator, lift_relator]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [hab, hab, commutator_central_mul (hc _) (hc _)]

theorem lift_relator_mem_commutator (a : Gen g → K) :
    FreeGroup.lift a (relator g) ∈ commutator K := by
  rw [lift_relator]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- An ordered product with at most two nontrivial factors, which commute. -/
theorem list_prod_two {ι : Type*} [DecidableEq ι] (f : ι → K) {i j : ι} (hij : j ≠ i)
    (hf : ∀ k, k ≠ i → k ≠ j → f k = 1) (hc : Commute (f i) (f j)) (l : List ι) (hl : l.Nodup) :
    (l.map f).prod = (if i ∈ l then f i else 1) * (if j ∈ l then f j else 1) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, ih hl.2]
    rcases eq_or_ne k i with rfl | hki
    · simp [hl.1, hij]
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [List.mem_cons, hki.symm, false_or, true_or, ite_true, hl.1, ite_false, mul_one]
        split_ifs
        · exact hc.eq.symm
        · simp
      · simp [hf k hki hkj, hki.symm, hkj.symm]

end Lifts

/-- The components of the character space. -/
theorem componentFacts (hg : 2 ≤ g) (hcomp : ComponentsFact g G) :
    ComponentFacts g G := by
  obtain ⟨K, _, pr, hsurj, hker, hfin, hcommu, hiff⟩ := hcomp
  -- a lift of every representation and its obstruction
  let lft : Rep g G → Gen g → K := fun ρ s => (hsurj (ρ.val s)).choose
  have hlft : ∀ ρ s, pr (lft ρ s) = ρ.val s := fun ρ s => (hsurj (ρ.val s)).choose_spec
  let ob : Rep g G → K := fun ρ => FreeGroup.lift (lft ρ) (relator g)
  have hob : ∀ (ρ : Rep g G) (a : Gen g → K), (∀ s, pr (a s) = ρ.val s) →
      FreeGroup.lift a (relator g) = ob ρ := fun ρ a ha =>
    lift_relator_congr pr hker fun s => by rw [ha, hlft]
  have hmem : ∀ ρ σ : Rep g G, σ ∈ connectedComponent ρ ↔ ob ρ = ob σ := fun ρ σ => by
    rw [hiff ρ σ]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      rw [← hob ρ a ha, hab, hob σ b hb]
    · exact fun h => ⟨lft ρ, lft σ, hlft ρ, hlft σ, h⟩
  have hobfin : (range ob).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨ρ, rfl⟩
    refine ⟨?_, lift_relator_mem_commutator _⟩
    change pr _ = 1
    rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ρ.rel]
  -- components upstairs are open
  have hopen : ∀ ρ : Rep g G, IsOpen (connectedComponent ρ) := by
    intro ρ
    have h1 : (connectedComponent ρ)ᶜ = ⋃ c ∈ range ob \ {ob ρ}, ob ⁻¹' {c} := by
      ext σ
      simp only [mem_compl_iff, hmem, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop,
        mem_sdiff, mem_range]
      constructor
      · intro h; exact ⟨ob σ, ⟨⟨σ, rfl⟩, fun h' => h h'.symm⟩, rfl⟩
      · rintro ⟨c, ⟨_, h2⟩, h3⟩ h4; exact h2 (by rw [← h3, h4])
    rw [← isClosed_compl_iff, h1]
    refine (hobfin.subset sdiff_subset).isClosed_biUnion ?_
    rintro c ⟨⟨τ, rfl⟩, _⟩
    have h2 : ob ⁻¹' {ob τ} = connectedComponent τ := by
      ext σ; rw [hmem, mem_preimage, mem_singleton_iff, eq_comm]
    rw [h2]
    exact isClosed_connectedComponent
  -- conjugation and mapping classes keep the obstruction
  have hconj : ∀ (h : G) (ρ : Rep g G), ob (h • ρ) = ob ρ := by
    intro h ρ
    obtain ⟨k, rfl⟩ := hsurj h
    rw [← hob (pr k • ρ) (fun s => k * lft ρ s * k⁻¹) fun s => by
      rw [map_mul, map_mul, map_inv, hlft, Rep.conj_apply]]
    have h1 : FreeGroup.lift (fun s => k * lft ρ s * k⁻¹) =
        (MulAut.conj k).toMonoidHom.comp (FreeGroup.lift (lft ρ)) := by ext s; simp
    have h2 : ob ρ ∈ Subgroup.center K := by
      refine hker ?_
      change pr _ = 1
      rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ρ.rel]
    rw [h1]
    change k * ob ρ * k⁻¹ = ob ρ
    rw [Subgroup.mem_center_iff.mp h2 k, mul_inv_cancel_right]
  have hmcg : ∀ (φ : mcg g) (ρ : Rep g G), ob (φ • ρ) = ob ρ := by
    intro φ ρ
    let φ' : MulAut (FreeGroup (Gen g)) := ((φ⁻¹ : mcg g) : MulAut (FreeGroup (Gen g)))
    rw [← hob (φ • ρ) (fun s => FreeGroup.lift (lft ρ) (φ' (.of s))) fun s => by
      rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ← Rep.hom_of,
        Rep.hom_mcg]; rfl]
    have h1 : FreeGroup.lift (fun s => FreeGroup.lift (lft ρ) (φ' (.of s))) =
        (FreeGroup.lift (lft ρ)).comp φ'.toMonoidHom := by ext s; simp
    have h2 : ob ρ ∈ Subgroup.center K := by
      refine hker ?_
      change pr _ = 1
      rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ρ.rel]
    obtain ⟨w, hw⟩ := isConj_iff.mp (φ⁻¹ : mcg g).2
    rw [h1]
    change FreeGroup.lift (lft ρ) (φ' (relator g)) = _
    rw [← hw, map_mul, map_mul, map_inv]
    change _ * ob ρ * _ = ob ρ
    rw [Subgroup.mem_center_iff.mp h2, mul_inv_cancel_right]
  -- components downstairs are the images
  have himage : ∀ ρ : Rep g G, connectedComponent (CharSpace.mk ρ) =
      CharSpace.mk '' connectedComponent ρ := by
    intro ρ
    have hsat : CharSpace.mk ⁻¹' (CharSpace.mk '' connectedComponent ρ) = connectedComponent ρ := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro σ ⟨τ, hτ, h1⟩
      obtain ⟨h, rfl⟩ := CharSpace.mk_eq_mk.mp h1
      rw [hmem] at hτ ⊢
      rw [hτ, hconj]
    have hclopen : IsClopen (CharSpace.mk '' connectedComponent ρ) := by
      constructor
      · rw [← CharSpace.isQuotientMap_mk.isClosed_preimage, hsat]
        exact isClosed_connectedComponent
      · rw [← CharSpace.isQuotientMap_mk.isOpen_preimage, hsat]
        exact hopen ρ
    refine Subset.antisymm ?_ ?_
    · exact hclopen.connectedComponent_subset ⟨ρ, mem_connectedComponent, rfl⟩
    · exact (isPreconnected_connectedComponent.image _
        CharSpace.continuous_mk.continuousOn).subset_connectedComponent
          ⟨ρ, mem_connectedComponent, rfl⟩
  have hdown : ∀ ρ σ : Rep g G, CharSpace.mk σ ∈ connectedComponent (CharSpace.mk ρ) ↔ ob ρ = ob σ := by
    intro ρ σ
    rw [himage]
    constructor
    · rintro ⟨τ, hτ, h1⟩
      obtain ⟨h, rfl⟩ := CharSpace.mk_eq_mk.mp h1
      rw [(hmem _ _).mp hτ, hconj]
    · intro h
      exact ⟨σ, (hmem _ _).mpr h, rfl⟩
  refine ⟨fun x => ?_, fun φ x => ?_, fun ρ i p q => ?_⟩
  · obtain ⟨ρ, rfl⟩ := CharSpace.mk_surjective x
    have h1 : CharSpace.mk ⁻¹' connectedComponent (CharSpace.mk ρ) = connectedComponent ρ := by
      ext σ; rw [mem_preimage, hdown, hmem]
    rw [← CharSpace.isQuotientMap_mk.isOpen_preimage, h1]
    exact hopen ρ
  · obtain ⟨ρ, rfl⟩ := CharSpace.mk_surjective x
    rw [CharSpace.smul_mk, hdown, hmcg]
  · -- prescribe one handle, and put the remaining commutator on another one
    obtain ⟨p', hp⟩ := hsurj p
    obtain ⟨q', hq⟩ := hsurj q
    obtain ⟨j, hj⟩ : ∃ j : Fin g, j ≠ i := by
      have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.mpr hg
      exact exists_ne i
    have hobc : ob ρ ∈ commutator K := lift_relator_mem_commutator _
    have hobz : ob ρ ∈ Subgroup.center K := by
      refine hker ?_
      change pr _ = 1
      rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ρ.rel]
    obtain ⟨u, v, huv⟩ := hcommu (⁅p', q'⁆⁻¹ * ob ρ) (mul_mem (inv_mem
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) hobc)
    let a : Gen g → K := fun s =>
      if s = (i, false) then p' else if s = (i, true) then q' else
        if s = (j, false) then u else if s = (j, true) then v else 1
    have hcomm : Commute ⁅p', q'⁆ ⁅u, v⁆ := by
      rw [← huv]
      have h1 := Subgroup.mem_center_iff.mp hobz ⁅p', q'⁆
      change _ * _ = _ * _
      rw [mul_assoc, ← h1]; group
    have hrel : FreeGroup.lift a (relator g) = ob ρ := by
      have hi : ⁅a (i, false), a (i, true)⁆ = ⁅p', q'⁆ := by simp [a]
      have hj' : ⁅a (j, false), a (j, true)⁆ = ⁅u, v⁆ := by simp [a, hj]
      rw [lift_relator, list_prod_two (fun k => ⁅a (k, false), a (k, true)⁆) hj
        (fun k h1 h2 => by simp [a, h1, h2]) (by rw [hi, hj']; exact hcomm) _ (List.nodup_finRange g)]
      simp only [List.mem_finRange, ite_true, hi, hj', ← huv]
      group
    refine ⟨⟨fun s => pr (a s), ?_⟩, ?_, ?_, ?_⟩
    · rw [← pr_lift, hrel]
      change pr _ = 1
      rw [pr_lift, show (fun s => pr (lft ρ s)) = ρ.val from funext (hlft ρ), ρ.rel]
    · rw [hdown]
      exact hrel.symm.trans (hob _ a fun s => rfl)
    · simp [a, hp]
    · simp [a, hq]

end GoldmanDenseOrbits
