-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Extend
public import GoldmanDenseOrbits.Average.Positive.Limit
public import GoldmanDenseOrbits.Average.Positive.Endgame

/-!
# Proposition 9.1: from an individual character to a set of positive volume

Suppose all kernel words from a character passing the tests give full mass to a null set `Z`. The
characters with this property form a set `Y` which the averages do not leave. Among the analytic families
through `ρ` with characters almost surely in `Y`, take one of maximal rank. By maximality its tangent
spaces contain the coboundaries and the twists in the directions of the Lie algebras of the cyclic
closures, and these contain the invariant parts of the logarithmic derivatives of the holonomies. A limit
of the tangent spaces at `ρ` has the same properties there, so by the tests it is the space of all
cocycles. Hence the family is submersive at some parameter, and `Z` is not a null set.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory

namespace GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### The set of characters that all words send into a null set -/

instance countable_mcg : Countable (mcg g) := by
  have h1 : Function.Injective fun (φ : mcg g) (s : Gen g) =>
      (φ : MulAut (FreeGroup (Gen g))) (FreeGroup.of s) := by
    intro φ ψ h
    refine Subtype.ext (MulEquiv.toMonoidHom_injective ?_)
    ext s
    exact congrFun h s
  exact h1.countable

/-- The characters from which every word of kernels stays in `Z` almost surely. -/
def staySet (K : mcg g → Kernel (CharSpace g G) (CharSpace g G)) (Z : Set (CharSpace g G)) :
    Set (CharSpace g G) := {x | ∀ w, kernelWord K w x Zᶜ = 0}

section StaySet

variable {K : mcg g → Kernel (CharSpace g G) (CharSpace g G)} {Z : Set (CharSpace g G)}

theorem measurableSet_staySet (hZ : MeasurableSet Z) : MeasurableSet (staySet K Z) := by
  have h1 : staySet K Z = ⋂ w, {x | kernelWord K w x Zᶜ = 0} := by ext x; simp [staySet]
  rw [h1]
  exact MeasurableSet.iInter fun w =>
    (Kernel.measurable_coe (kernelWord K w) hZ.compl) (measurableSet_singleton 0)

theorem staySet_subset (hZ : MeasurableSet Z) : staySet K Z ⊆ Z := by
  intro x hx
  have h1 := hx []
  rw [kernelWord, Kernel.id_apply, Measure.dirac_apply' _ hZ.compl] at h1
  by_contra hcon
  rw [indicator_of_mem (show x ∈ Zᶜ from hcon)] at h1
  simp at h1

theorem ae_staySet {x : CharSpace g G} (hx : x ∈ staySet K Z) (ψ : mcg g) :
    ∀ᵐ y ∂K ψ x, y ∈ staySet K Z := by
  have h1 : ∀ᵐ y ∂K ψ x, ∀ w, kernelWord K w y Zᶜ = 0 := by
    rw [ae_all_iff]
    intro w
    have h2 : ∀ᵐ z ∂(kernelWord K w ∘ₘ K ψ x), z ∈ Z := by
      have h3 := hx (ψ :: w)
      rw [kernelWord, Kernel.comp_apply] at h3
      exact h3
    exact Measure.ae_ae_of_ae_comp h2
  exact h1

/-- Twisting is continuous in the gluing parameter. -/
theorem continuous_twistBy [NeZero g] (ψ : mcg g) (σ : Rep g G) :
    Continuous fun z : Subgroup.centralizer {σ.ev (curve ψ)} => twistBy ψ σ z := by
  have h1 : ∀ x, Continuous fun z : Subgroup.centralizer {σ.ev (curve ψ)} => (twistBy ψ σ z).ev x := by
    refine gen_induction ψ ?_ ?_ ?_ fun s => ?_
    · simp only [ev_one]; exact continuous_const
    · intro x y hx hy
      simp only [ev_mul]; exact hx.mul hy
    · intro x hx
      simp only [ev_inv]; exact hx.inv
    · simp only [twistBy_ev_gen]
      split_ifs
      · exact continuous_const.mul continuous_subtype_val
      · exact continuous_const
  rw [Rep.continuous_iff]
  intro s
  simp only [← ev_of]
  exact h1 _

theorem twistInvariant_staySet [NeZero g] {m : mcg g → ℕ} (hK : IsTwistKernel m K) :
    TwistInvariant (staySet K Z) m := by
  intro ψ σ hσ
  obtain ⟨C, θ, hC, hθ, hinv, hP⟩ := hK.average ψ σ
  refine ⟨C, θ, hC, hθ, hinv, ?_⟩
  have h1 := ae_staySet hσ ψ
  rw [hP] at h1
  have hm : Continuous fun z : C => CharSpace.mk (twistBy ψ σ z.1) :=
    CharSpace.continuous_mk.comp ((continuous_twistBy ψ σ).comp continuous_subtype_val)
  exact ae_of_ae_map hm.measurable.aemeasurable h1

end StaySet

theorem isMarkovKernel_word {K : mcg g → Kernel (CharSpace g G) (CharSpace g G)}
    (hK : ∀ ψ, IsMarkovKernel (K ψ)) (w : List (mcg g)) : IsMarkovKernel (kernelWord K w) := by
  induction w with
  | nil => rw [kernelWord]; infer_instance
  | cons ψ w ih => rw [kernelWord]; have := hK ψ; infer_instance

/-! ### Values on the generators -/

/-- The values of a function on the standard generators. -/
def evL (g n : ℕ) : (SurfaceGroup g → Mat n) →ₗ[ℝ] (Gen g → Mat n) where
  toFun u := fun s => u (PresentedGroup.of s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evL_apply (u : SurfaceGroup g → Mat n) (s : Gen g) :
    evL g n u s = u (PresentedGroup.of s) := rfl

theorem z1_ext_evL {σ : Rep g G} {u v : SurfaceGroup g → Mat n} (hu : u ∈ Z1 σ) (hv : v ∈ Z1 σ)
    (h : evL g n u = evL g n v) : u = v := z1_ext 1 hu hv fun s => congrFun h s

/-! ### The limit of the tangent spaces -/

section Main

variable [NeZero g] {Y : Set (CharSpace g G)} {m : mcg g → ℕ} {ρ : Rep g G} {d r : ℕ}
  {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} {𝒰 : Ultrafilter (Fin d → ℝ)}

/-- The cocycles at `ρ` that are limits of tangent vectors. -/
def limTangent (φ : (Fin d → ℝ) → Rep g G) (𝒰 : Ultrafilter (Fin d → ℝ)) (ρ : Rep g G) :
    Submodule ℝ (Z1 ρ) := (limSub 𝒰 (tanE φ)).comap ((evL g n).comp (Z1 ρ).subtype)

omit [NeZero g] in
theorem mem_limTangent {u : Z1 ρ} :
    u ∈ limTangent φ 𝒰 ρ ↔ evL g n u.1 ∈ limSub 𝒰 (tanE φ) := Iff.rfl

/-- Limits of twist cocycles in the directions of the cyclic Lie algebras are limits of tangent
vectors. -/
theorem limTangent_of_tendsto (hL : LieFacts G) (hO : OmegaStmt g G) (hnd : NondegenerateFact g G)
    (htop : CharSpace.mk ρ ∈ topStratum G) (hφ : Tendsto φ 𝒰 (𝓝 ρ))
    (hB : B1 ρ ≤ limTangent φ 𝒰 ρ) {ψ : mcg g} {k : ℕ}
    (h18 : ∀ᶠ t in 𝒰, ∀ X ∈ Lz ((φ t).ev (curve ψ) ^ k), ∀ u ∈ Z1 (φ t),
      (∀ s, u (gen ψ s) = if s = (0, true) then Ad ((φ t).ev (curveB ψ)) X else 0) →
        (fun s => u (PresentedGroup.of s)) ∈ tanE φ t)
    {X : (Fin d → ℝ) → Mat n} {X₀ : Mat n} (hX : ∀ᶠ t in 𝒰, X t ∈ Lz ((φ t).ev (curve ψ) ^ k))
    (hXlim : Tendsto X 𝒰 (𝓝 X₀)) (hX₀ : X₀ ∈ fixAlg (ρ.ev (curve ψ))) {u' : Z1 ρ}
    (hu' : ∀ v ∈ Z1 ρ, omega ρ u'.1 v = -ip X₀ (v (curve ψ))) : u' ∈ limTangent φ 𝒰 ρ := by
  classical
  obtain ⟨u₀, hu₀, hu₀gen, hu₀ω, -⟩ := exists_twist_cocycle hL (hO ρ) ψ hX₀
  -- it is enough to treat the twist cocycle itself
  have hdiff : u' - ⟨u₀, hu₀⟩ ∈ B1 ρ := by
    refine hnd ρ htop _ fun v => ?_
    have h1 : (u' - ⟨u₀, hu₀⟩ : Z1 ρ).1 = u'.1 + (-1 : ℝ) • u₀ := by
      ext x : 1; simp [sub_eq_add_neg]
    rw [h1, omega_add_left, omega_smul_left, hu' v.1 v.2, hu₀ω v.1 v.2]
    ring
  have hsuff : (⟨u₀, hu₀⟩ : Z1 ρ) ∈ limTangent φ 𝒰 ρ := by
    have hex : ∀ t, ∃ u : SurfaceGroup g → Mat n, X t ∈ Lz ((φ t).ev (curve ψ) ^ k) → u ∈ Z1 (φ t) ∧
        ∀ s, u (gen ψ s) = if s = (0, true) then Ad ((φ t).ev (curveB ψ)) (X t) else 0 := by
      intro t
      by_cases ht : X t ∈ Lz ((φ t).ev (curve ψ) ^ k)
      · obtain ⟨u, hu, hugen, -, -⟩ := exists_twist_cocycle hL (hO (φ t)) ψ (Lz_pow_le_fixAlg ht)
        exact ⟨u, fun _ => ⟨hu, hugen⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose u hu using hex
    have hgen : ∀ s, Tendsto (fun t => u t (gen ψ s)) 𝒰
        (𝓝 (if s = (0, true) then Ad (ρ.ev (curveB ψ)) X₀ else 0)) := by
      intro s
      split_ifs with hs
      · refine (tendsto_Ad (((continuous_ev (curveB ψ)).tendsto ρ).comp hφ) hXlim).congr' ?_
        filter_upwards [hX] with t ht
        rw [(hu t ht).2 s, ite_eq_left hs]; rfl
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hX] with t ht
        rw [(hu t ht).2 s, ite_eq_right hs]
    obtain ⟨w, hw, hwlim, hwgen⟩ := exists_limit_cocycle hφ (hX.mono fun t ht => (hu t ht).1) ψ hgen
    have hwu : w = u₀ := z1_ext ψ hw hu₀ fun s => by rw [hwgen, hu₀gen]
    refine ⟨fun t => evL g n (u t), ?_, ?_⟩
    · filter_upwards [hX, h18] with t ht ht'
      exact ht' (X t) ht (u t) (hu t ht).1 (hu t ht).2
    · refine tendsto_pi_nhds.mpr fun s => ?_
      change Tendsto (fun t => u t (PresentedGroup.of s)) 𝒰 (𝓝 (u₀ (PresentedGroup.of s)))
      rw [← hwu]
      exact hwlim _
  have h2 := (limTangent φ 𝒰 ρ).add_mem (hB hdiff) hsuff
  rwa [sub_add_cancel] at h2

/-- **The limit of the tangent spaces of a family of maximal rank is the space of all cocycles.** -/
theorem limTangent_eq_top (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G)
    (hnd : NondegenerateFact g G) (hYm : MeasurableSet Y) (hm : ∀ ψ, 0 < m ψ) (hY : TwistInvariant Y m)
    (hcent : CentralizerTest ρ) (hab : AbelianTest ρ) (halg : AlgebraTest ρ) (hmot : MotionTest ρ)
    (h : MaxAvail Y ρ d φ U r) (hφ : Tendsto φ 𝒰 (𝓝 ρ))
    (hev : ∀ {p : (Fin d → ℝ) → Prop}, (∀ᵐ t ∂volume.restrict U, p t) → ∀ᶠ t in 𝒰, p t) :
    limTangent φ 𝒰 ρ = ⊤ := by
  classical
  have htop := mem_top_of_centralizerTest hconn hL hcent
  have hevlim : ∀ x, Tendsto (fun t => (φ t).ev x) 𝒰 (𝓝 (ρ.ev x)) := fun x =>
    ((continuous_ev x).tendsto ρ).comp hφ
  have hU : ∀ᶠ t in 𝒰, t ∈ U := hev (ae_restrict_mem h.analytic.1.measurableSet)
  have hB : B1 ρ ≤ limTangent φ 𝒰 ρ := by
    rintro u ⟨X, hX, hu⟩
    refine ⟨fun t s => Ad ((φ t).ev (PresentedGroup.of s)) X - X, ?_, ?_⟩
    · exact (hev (h.coboundary hL hYm)).mono fun t ht => ht X hX
    · refine tendsto_pi_nhds.mpr fun s => ?_
      have h1 : evL g n u.1 s = Ad (ρ.ev (PresentedGroup.of s)) X - X := hu _
      change Tendsto (fun t => Ad ((φ t).ev (PresentedGroup.of s)) X - X) 𝒰 (𝓝 (evL g n u.1 s))
      rw [h1]
      exact (tendsto_Ad (hevlim _) tendsto_const_nhds).sub tendsto_const_nhds
  refine stable_eq_top hG hconn hL hnd (hO ρ) hcent hab halg hmot hm hB ?_ ?_
  · -- stability under the infinitesimal twists at regular holonomies
    intro ψ hreg u hu P hP hPu u' hu'
    obtain ⟨N₀, h1⟩ := h.twist hG hL hO hC hYm hm hY ψ
    have h1' := hev h1
    obtain ⟨f, hf, hflim⟩ := hu
    have hex : ∀ t, ∃ a : Fin d → ℝ, f t ∈ tanE φ t → f t = evL g n (dirCocycle φ t a) := by
      intro t
      by_cases ht : f t ∈ tanE φ t
      · obtain ⟨a, ha⟩ := mem_tanE.mp ht
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose a ha using hex
    have hZ : ∀ᶠ t in 𝒰, dirCocycle φ t (a t) ∈ Z1 (φ t) :=
      hU.mono fun t ht => dirCocycle_mem_Z1 hC h.analytic ht (a t)
    have hgen : ∀ s, Tendsto (fun t => dirCocycle φ t (a t) (gen (1 : mcg g) s)) 𝒰
        (𝓝 (evL g n u.1 s)) := by
      intro s
      refine (tendsto_pi_nhds.mp hflim s).congr' ?_
      filter_upwards [hf] with t ht
      rw [ha t ht]; rfl
    obtain ⟨w, hw, hwlim, hwgen⟩ := exists_limit_cocycle hφ hZ 1 hgen
    have hwu : w = u.1 := z1_ext_evL hw u.2 (funext hwgen)
    have hc : Tendsto (fun t => dirCocycle φ t (a t) (curve ψ)) 𝒰 (𝓝 (u.1 (curve ψ))) := by
      rw [← hwu]; exact hwlim _
    have hPeq : orthProj (fixAlg (ρ.ev (curve ψ))) (u.1 (curve ψ)) = P := orthProj_unique hP hPu
    have hlim := tendsto_orthProj_fixAlg (hevlim (curve ψ)) hreg hc
    rw [hPeq] at hlim
    refine limTangent_of_tendsto hL hO hnd htop hφ hB (ψ := ψ) (k := m ψ)
      (h1'.mono fun t ht => ht.1) (X := fun t => -orthProj (fixAlg ((φ t).ev (curve ψ)))
        (dirCocycle φ t (a t) (curve ψ))) (X₀ := -P) ?_ hlim.neg (Submodule.neg_mem _ hP) fun v hv => ?_
    · exact h1'.mono fun t ht => Lz_neg (ht.2.1 (a t))
    · rw [hu' v hv, ip_neg_left, neg_neg]
  · -- the directions of the cyclic Lie algebras
    intro ψ X hX u hu
    obtain ⟨N₀, h1⟩ := h.twist hG hL hO hC hYm hm hY ψ
    have h1' := hev h1
    have hHlim : Tendsto (fun t => (φ t).ev (curve ψ) ^ m ψ) 𝒰 (𝓝 (ρ.ev (curve ψ) ^ m ψ)) :=
      (hevlim (curve ψ)).pow (m ψ)
    obtain ⟨X', hX', hX'lim⟩ := exists_tendsto_Lz hHlim (h1'.mono fun t ht => ht.2.2) hX
    exact limTangent_of_tendsto hL hO hnd htop hφ hB (h1'.mono fun t ht => ht.1) hX' hX'lim
      (Lz_pow_le_fixAlg hX) hu

/-- **A family of maximal rank is submersive** at some parameter in the top stratum. -/
theorem exists_submersive (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G)
    (hnd : NondegenerateFact g G) (hYm : MeasurableSet Y) (hm : ∀ ψ, 0 < m ψ) (hY : TwistInvariant Y m)
    (hcent : CentralizerTest ρ) (hab : AbelianTest ρ) (halg : AlgebraTest ρ) (hmot : MotionTest ρ)
    (h : MaxAvail Y ρ d φ U r) :
    ∃ t ∈ U, CharSpace.mk (φ t) ∈ topStratum G ∧ IsSubmersiveAt φ t := by
  classical
  have hUnhds : U ∈ 𝓝 (0 : Fin d → ℝ) := h.analytic.1.mem_nhds h.zero_mem
  have hNe : (𝓝 (0 : Fin d → ℝ) ⊓ ae volume).NeBot := by
    rw [Filter.inf_neBot_iff]
    intro s hs s' hs'
    by_contra hcon
    have h1 : s ⊆ s'ᶜ := fun x hx hx' => hcon ⟨x, hx, hx'⟩
    exact (Measure.measure_pos_of_mem_nhds volume hs).ne' (measure_mono_null h1 hs')
  let 𝒰 : Ultrafilter (Fin d → ℝ) := Ultrafilter.of (𝓝 (0 : Fin d → ℝ) ⊓ ae volume)
  have h𝒰 : (𝒰 : Filter (Fin d → ℝ)) ≤ 𝓝 0 ⊓ ae volume := Ultrafilter.of_le _
  have hUev : ∀ᶠ t in 𝒰, t ∈ U := (h𝒰.trans inf_le_left) hUnhds
  have hev : ∀ {p : (Fin d → ℝ) → Prop}, (∀ᵐ t ∂volume.restrict U, p t) → ∀ᶠ t in 𝒰, p t := by
    intro p hp
    rw [ae_restrict_iff' h.analytic.1.measurableSet] at hp
    filter_upwards [hUev, (h𝒰.trans inf_le_right) hp] with t ht ht' using ht' ht
  have hφ : Tendsto φ 𝒰 (𝓝 ρ) := by
    have h1 : ContinuousAt φ 0 := (continuousOn_family h.analytic.2).continuousAt hUnhds
    have h2 := h1.tendsto
    rw [h.base] at h2
    exact h2.mono_left (h𝒰.trans inf_le_left)
  have htopS := limTangent_eq_top hG hconn hL hO hC hnd hYm hm hY hcent hab halg hmot h hφ hev
  -- all cocycles, on the generators
  let E : (Fin d → ℝ) → Submodule ℝ (Gen g → Mat n) := fun t => (Z1 (φ t)).map (evL g n)
  have hEle : limSub 𝒰 E ≤ limSub 𝒰 (tanE φ) := by
    rintro e ⟨f, hf, hflim⟩
    have hex : ∀ t, ∃ u, f t ∈ E t → u ∈ Z1 (φ t) ∧ evL g n u = f t := by
      intro t
      by_cases ht : f t ∈ E t
      · obtain ⟨u, hu, hu'⟩ := ht
        exact ⟨u, fun _ => ⟨hu, hu'⟩⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose u hu using hex
    have hgen : ∀ s, Tendsto (fun t => u t (gen (1 : mcg g) s)) 𝒰 (𝓝 (e s)) := by
      intro s
      refine (tendsto_pi_nhds.mp hflim s).congr' ?_
      filter_upwards [hf] with t ht
      rw [← (hu t ht).2]; rfl
    obtain ⟨w, hw, -, hwgen⟩ := exists_limit_cocycle hφ (hf.mono fun t ht => (hu t ht).1) 1 hgen
    have h1 : (⟨w, hw⟩ : Z1 ρ) ∈ limTangent φ 𝒰 ρ := by rw [htopS]; trivial
    have h2 : evL g n w = e := funext hwgen
    rw [← h2]; exact h1
  have hrank := hev h.rank_ae
  have hsub : ∀ᶠ t in 𝒰, E t ≤ tanE φ t := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have h1 : ∀ᶠ t in 𝒰, r + 1 ≤ Module.finrank ℝ (E t) := by
      filter_upwards [hcon, hrank, hUev] with t ht htr htU
      have h2 : tanE φ t ≤ E t := by
        intro e he
        obtain ⟨a, rfl⟩ := mem_tanE.mp he
        exact ⟨_, dirCocycle_mem_Z1 hC h.analytic htU a, rfl⟩
      have h3 : tanE φ t < E t := lt_of_le_not_ge h2 ht
      have h4 := Submodule.finrank_lt_finrank_of_lt h3
      omega
    have h5 := le_finrank_limSub 𝒰 E (r + 1) h1
    have h6 := Submodule.finrank_mono hEle
    have h7 := finrank_limSub_le 𝒰 (tanE φ) r (hrank.mono fun t ht => ht.le)
    omega
  have htop : ∀ᶠ t in 𝒰, CharSpace.mk (φ t) ∈ topStratum G := by
    have h1 := (CharSpace.continuous_mk.tendsto ρ).comp hφ
    exact h1 (hC.isOpen_top.mem_nhds (mem_top_of_centralizerTest hconn hL hcent))
  obtain ⟨t, ht1, ht2, ht3⟩ := (hsub.and (htop.and hUev)).exists
  refine ⟨t, ht3, ht2, fun u => ?_⟩
  obtain ⟨a, ha⟩ := mem_tanE.mp (ht1 ⟨u.1, u.2, rfl⟩)
  have h1 : u.1 = dirCocycle φ t a := z1_ext_evL u.2 (dirCocycle_mem_Z1 hC h.analytic ht3 a) ha
  refine ⟨a, 0, Submodule.zero_mem _, fun x => ?_⟩
  rw [h1]
  simp [dirCocycle]

end Main

end GoldmanDenseOrbits.Positive

namespace GoldmanDenseOrbits

open _root_.GoldmanDenseOrbits.Positive

variable {n g : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-- **Proposition 9.1.** From a representation passing the tests, no null set of the symplectic volume
has full mass for all words. Given `NondegenerateFact`. -/
theorem positive [NeZero g] (hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hconn : ConnectedSpace G) (hL : LieFacts G) (hO : OmegaStmt g G) (hC : ChartFacts g G)
    (hnd : NondegenerateFact g G) {ν : Measure (CharSpace g G)} (hν : IsSymplecticVolume ν) :
    PositiveStmt g G ν := by
  intro m hm K hK ρ hcent hab halg hmot Z hZ hZν
  by_contra! hcon
  have hρ : CharSpace.mk ρ ∈ staySet K Z := by
    intro w
    have h1 := isMarkovKernel_word hK.markov w
    exact (prob_compl_eq_zero_iff hZ).mpr (hcon w)
  have hYm := measurableSet_staySet (K := K) hZ
  obtain ⟨d, φ, U, r, h⟩ := exists_maxAvail hρ
  obtain ⟨t, htU, httop, htsub⟩ := exists_submersive hG hconn hL hO hC hnd hYm hm
    (twistInvariant_staySet hK) hcent hab halg hmot h
  obtain ⟨U', hU', hnull⟩ := hC.null_of_submersive ν hν φ U h.analytic t htU httop htsub
  have h1 := hnull (staySet K Z) (measure_mono_null (staySet_subset hZ) hZν)
  have h2 := h.ae_mem
  rw [ae_restrict_iff' h.analytic.1.measurableSet, ae_iff] at h2
  have h3 : volume (U' ∩ U) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (measure_union_null h1 h2)
    by_cases hsY : CharSpace.mk (φ s) ∈ staySet K Z
    · exact Or.inl ⟨hs.1, hsY⟩
    · exact Or.inr fun hcon => hsY (hcon hs.2)
  exact (Measure.measure_pos_of_mem_nhds volume
    (inter_mem hU' (h.analytic.1.mem_nhds htU))).ne' h3

end GoldmanDenseOrbits
