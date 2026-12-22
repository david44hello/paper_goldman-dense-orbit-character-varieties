-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Average.Positive.Cocycle
public import GoldmanDenseOrbits.Average.Positive.LimSub

/-!
# Analytic families of representations through a given one

An available family for a set `Y` of characters is an analytic family over a convex open set, with value
`ρ` at `0`, whose characters lie in `Y` for almost every parameter. The space spanned by the tangent
vectors at `t`, computed on the generators, is `tanE φ t`. In a family of maximal rank no extension by
further parameters has new tangent vectors.
-/

@[expose] public noncomputable section

open Set Filter Topology Matrix MeasureTheory

namespace GoldmanDenseOrbits.Positive

variable {n g d l : ℕ} {G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}

/-! ### Splitting the parameters -/

/-- The first `d` parameters. -/
def fstP (r : Fin (d + l) → ℝ) : Fin d → ℝ := fun i => r (Fin.castAdd l i)

/-- The last `l` parameters. -/
def sndP (r : Fin (d + l) → ℝ) : Fin l → ℝ := fun i => r (Fin.natAdd d i)

@[simp] theorem fstP_append (t : Fin d → ℝ) (s : Fin l → ℝ) : fstP (Fin.append t s) = t := by
  ext i; simp [fstP]

@[simp] theorem sndP_append (t : Fin d → ℝ) (s : Fin l → ℝ) : sndP (Fin.append t s) = s := by
  ext i; simp [sndP]

theorem append_fstP_sndP (r : Fin (d + l) → ℝ) : Fin.append (fstP r) (sndP r) = r := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fstP, sndP]

theorem append_zero_zero : Fin.append (0 : Fin d → ℝ) (0 : Fin l → ℝ) = 0 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem continuous_fstP : Continuous (fstP : (Fin (d + l) → ℝ) → _) := by unfold fstP; fun_prop

theorem continuous_sndP : Continuous (sndP : (Fin (d + l) → ℝ) → _) := by unfold sndP; fun_prop

theorem continuous_append : Continuous fun p : (Fin d → ℝ) × (Fin l → ℝ) => Fin.append p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; fun_prop
  · simp only [Fin.append_right]; fun_prop

theorem measurePreserving_split :
    MeasurePreserving (fun r : Fin (d + l) → ℝ => (fstP r, sndP r)) volume (volume.prod volume) := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + l) => ℝ)
    (finSumFinEquiv (m := d) (n := l))).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin l => ℝ)
  have h3 := h2.comp h1
  exact h3

theorem ae_split {U : Set (Fin d → ℝ)} {p : (Fin (d + l) → ℝ) → Prop}
    (hp : MeasurableSet {r : Fin (d + l) → ℝ | fstP r ∈ U ∧ ¬ p r}) (hU : MeasurableSet U)
    (h : ∀ᵐ t ∂volume.restrict U, ∀ᵐ s : Fin l → ℝ, p (Fin.append t s)) :
    ∀ᵐ r ∂volume.restrict {r : Fin (d + l) → ℝ | fstP r ∈ U}, p r := by
  have hU' : MeasurableSet {r : Fin (d + l) → ℝ | fstP r ∈ U} := continuous_fstP.measurable hU
  rw [ae_restrict_iff' hU', ae_iff]
  let N : Set ((Fin d → ℝ) × (Fin l → ℝ)) := {x | x.1 ∈ U ∧ ¬ p (Fin.append x.1 x.2)}
  have hN : MeasurableSet N := by
    have h1 : N = (fun x : (Fin d → ℝ) × (Fin l → ℝ) => Fin.append x.1 x.2) ⁻¹'
        {r | fstP r ∈ U ∧ ¬ p r} := by
      ext x; simp [N]
    rw [h1]; exact continuous_append.measurable hp
  have hN0 : (volume.prod volume) N = 0 := by
    rw [Measure.prod_apply hN, lintegral_eq_zero_iff (measurable_measure_prodMk_left hN)]
    rw [ae_restrict_iff' hU] at h
    filter_upwards [h] with t ht
    by_cases htU : t ∈ U
    · refine measure_mono_null ?_ (ae_iff.mp (ht htU))
      rintro s ⟨-, hs⟩; exact hs
    · have h2 : Prod.mk t ⁻¹' N = ∅ := by
        ext s; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact fun hs => htU hs.1
      simp [h2]
  have h3 := measurePreserving_split.measure_preimage (μb := volume.prod volume) hN.nullMeasurableSet
  rw [hN0] at h3
  refine measure_mono_null ?_ h3
  intro r hr
  simp only [mem_ofPred_eq, Classical.not_imp] at hr
  exact ⟨hr.1, by simpa [append_fstP_sndP] using hr.2⟩

/-! ### Tangent vectors -/

/-- The tangent cocycle in the direction `a`. -/
def dirCocycle (φ : (Fin d → ℝ) → Rep g G) (t a : Fin d → ℝ) : SurfaceGroup g → Mat n :=
  fun x => ∑ i, a i • tangentCocycle φ t i x

/-- The span of the tangent vectors, on the generators. -/
def tanE (φ : (Fin d → ℝ) → Rep g G) (t : Fin d → ℝ) : Submodule ℝ (Gen g → Mat n) :=
  Submodule.span ℝ (range fun i s => tangentCocycle φ t i (PresentedGroup.of s))

theorem mem_tanE {φ : (Fin d → ℝ) → Rep g G} {t : Fin d → ℝ} {e : Gen g → Mat n} :
    e ∈ tanE φ t ↔ ∃ a, e = fun s => dirCocycle φ t a (PresentedGroup.of s) := by
  rw [tanE, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext s : 1; simp [dirCocycle, Finset.sum_apply]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by ext s : 1; simp [dirCocycle, Finset.sum_apply]⟩

theorem anMat_ev {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsAnalyticFamily φ U)
    (x : SurfaceGroup g) : AnMat U fun t => toMat ((φ t).ev x) := by
  refine gen_induction (1 : mcg g) (p := fun x => AnMat U fun t => toMat ((φ t).ev x)) ?_ ?_ ?_ ?_ x
  · simp only [ev_one, toMat_one]; exact AnMat.const _
  · intro x y hx hy
    simp only [ev_mul, toMat_mul]; exact hx.mul hy
  · intro x hx
    simp only [ev_inv, toMat_inv]; exact hx.star
  · intro s
    simp only [gen_one, ev_of]; exact h.2 s

/-- The derivative of a family along a path. -/
theorem HD_path {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsAnalyticFamily φ U)
    {t : Fin d → ℝ} (ht : t ∈ U) {γ : ℝ → Fin d → ℝ} {a : Fin d → ℝ} (hγ : HasDerivAt γ a 0)
    (hγ0 : γ 0 = t) (x : SurfaceGroup g) :
    HD (fun r => toMat ((φ (γ r)).ev x) * star (toMat ((φ t).ev x))) (dirCocycle φ t a x) 0 := by
  let L : Fin n → Fin n → (Fin d → ℝ) →L[ℝ] ℂ := fun j k =>
    fderiv ℝ (fun s => toMat ((φ s).ev x) j k) t
  have h1 : HD (fun r => toMat ((φ (γ r)).ev x)) (Matrix.of fun j k => L j k a) 0 := by
    intro j k
    have h2 : HasFDerivAt (fun s => toMat ((φ s).ev x) j k) (L j k) (γ 0) := by
      rw [hγ0]; exact (anMat_ev h x j k t ht).differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt 0 hγ
  have h3 := h1.mul_const (star (toMat ((φ t).ev x)))
  have h4 : (Matrix.of fun j k => L j k a) * star (toMat ((φ t).ev x)) = dirCocycle φ t a x := by
    have h5 : (Matrix.of fun j k => L j k a) =
        ∑ i, a i • Matrix.of fun j k => L j k (Pi.single i 1) := by
      have h6 : a = ∑ i, a i • (Pi.single i 1 : Fin d → ℝ) := by
        ext l; simp [Finset.sum_apply, Pi.single_apply]
      ext j k
      conv_lhs => rw [h6]
      simp [Matrix.sum_apply]
    rw [h5, Finset.sum_mul, dirCocycle]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]; rfl
  rw [h4] at h3
  exact h3

theorem dirCocycle_mem_Z1 (hC : ChartFacts g G) {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)}
    (h : IsAnalyticFamily φ U) {t : Fin d → ℝ} (ht : t ∈ U) (a : Fin d → ℝ) :
    dirCocycle φ t a ∈ Z1 (φ t) := by
  have h1 : dirCocycle φ t a = ∑ i, a i • tangentCocycle φ t i := by
    ext x : 1; simp [dirCocycle, Finset.sum_apply]
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hC.tangent_mem φ U h t ht i)

/-! ### Real linear functions of analytic matrices -/

theorem analytic_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (Λ : Mat n →ₗ[ℝ] ℝ) {M : E → Mat n} (h : AnMat U M) : AnalyticOnNhd ℝ (fun t => Λ (M t)) U := by
  have h1 : ∀ t, Λ (M t) = ∑ i, ∑ j, ((M t i j).re * Λ (Matrix.single i j 1) +
      (M t i j).im * Λ (Matrix.single i j Complex.I)) := by
    intro t
    have h2 : M t = ∑ i, ∑ j, ((M t i j).re • (Matrix.single i j 1 : Mat n) +
        (M t i j).im • Matrix.single i j Complex.I) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (M t)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_single, Matrix.smul_single, ← Matrix.single_add]
      congr 1
      simp [Complex.re_add_im]
    conv_lhs => rw [h2]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  intro t ht
  simp only [h1]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact ((Complex.reCLM.analyticAt _).comp (h i j t ht) |>.mul analyticAt_const).add
    ((Complex.imCLM.analyticAt _).comp (h i j t ht) |>.mul analyticAt_const)

theorem analytic_linear_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (Λ : (Gen g → Mat n) →ₗ[ℝ] ℝ) {M : E → Gen g → Mat n} (h : ∀ s, AnMat U fun t => M t s) :
    AnalyticOnNhd ℝ (fun t => Λ (M t)) U := by
  have h1 : ∀ t, Λ (M t) = ∑ s, (Λ ∘ₗ LinearMap.single ℝ (fun _ : Gen g => Mat n) s) (M t s) := by
    intro t
    conv_lhs => rw [← Finset.univ_sum_single (M t), map_sum]
    rfl
  intro t ht
  simp only [h1]
  exact Finset.analyticAt_fun_sum _ fun s _ => analytic_linear _ (h s) t ht

theorem anMat_tangent {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsAnalyticFamily φ U)
    (i : Fin d) (x : SurfaceGroup g) : AnMat U fun t => tangentCocycle φ t i x := by
  have h1 : AnMat U fun t => (Matrix.of fun j k =>
      fderiv ℝ (fun s => toMat ((φ s).ev x) j k) t (Pi.single i 1) : Mat n) := by
    intro j k t ht
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1 : Fin d → ℝ)).analyticAt _ |>.comp
      ((anMat_ev h x j k).fderiv t ht)
  exact h1.mul (anMat_ev h x).star

/-- The rank of a family is almost everywhere at least its value at any one parameter. -/
theorem rank_ae {φ : (Fin d → ℝ) → Rep g G} {U : Set (Fin d → ℝ)} (h : IsAnalyticFamily φ U)
    (hU : IsPreconnected U) {t₁ : Fin d → ℝ} (ht₁ : t₁ ∈ U) :
    ∀ᵐ t ∂volume.restrict U, Module.finrank ℝ (tanE φ t₁) ≤ Module.finrank ℝ (tanE φ t) := by
  set r := Module.finrank ℝ (tanE φ t₁) with hr
  let b := Module.finBasis ℝ (tanE φ t₁)
  choose a ha using fun j => mem_tanE.mp (b j).2
  let e : (Gen g → Mat n) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Gen g → Mat n)) → ℝ) :=
    (Module.finBasis ℝ (Gen g → Mat n)).equivFun
  let w : (Fin d → ℝ) → Fin r → Gen g → Mat n := fun t j s => dirCocycle φ t (a j) (PresentedGroup.of s)
  let v : (Fin d → ℝ) → Fin r → Fin (Module.finrank ℝ (Gen g → Mat n)) → ℝ := fun t j => e (w t j)
  have hv : ∀ j k, AnalyticOnNhd ℝ (fun t => v t j k) U := by
    intro j k
    refine analytic_linear_gen (LinearMap.proj k ∘ₗ e.toLinearMap) (M := fun t => w t j) fun s => ?_
    intro p q t ht
    simp only [w, dirCocycle, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.fun_smul (anMat_tangent h i (PresentedGroup.of s) p q t ht)
  have hind : LinearIndependent ℝ (v t₁) := by
    have h1 : v t₁ = fun j => e (b j : Gen g → Mat n) := by
      ext j : 1; simp only [v, w]; rw [ha j]
    rw [h1]
    exact (b.linearIndependent.map' (tanE φ t₁).subtype (Submodule.ker_subtype _)).map' e.toLinearMap
      (LinearEquiv.ker _)
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_det_of_linearIndependent v hv hind
  filter_upwards [ae_ne_zero_of_analytic h.1 hU hB2 ht₁ hB1] with t ht
  have h2 := hB3 t ht
  have hmem : ∀ j, w t j ∈ tanE φ t := fun j => mem_tanE.mpr ⟨a j, rfl⟩
  have h3 : LinearIndependent ℝ fun j => (⟨w t j, hmem j⟩ : tanE φ t) :=
    LinearIndependent.of_comp (e.toLinearMap ∘ₗ (tanE φ t).subtype) h2
  simpa using h3.fintype_card_le_finrank

/-! ### Available families -/

/-- An analytic family through `ρ` whose characters almost surely lie in `Y`. -/
structure Avail (Y : Set (CharSpace g G)) (ρ : Rep g G) (d : ℕ) (φ : (Fin d → ℝ) → Rep g G)
    (U : Set (Fin d → ℝ)) : Prop where
  analytic : IsAnalyticFamily φ U
  convex : Convex ℝ U
  zero_mem : (0 : Fin d → ℝ) ∈ U
  base : φ 0 = ρ
  ae_mem : ∀ᵐ t ∂volume.restrict U, CharSpace.mk (φ t) ∈ Y

/-- A family of maximal rank. -/
structure MaxAvail (Y : Set (CharSpace g G)) (ρ : Rep g G) (d : ℕ) (φ : (Fin d → ℝ) → Rep g G)
    (U : Set (Fin d → ℝ)) (r : ℕ) : Prop extends Avail Y ρ d φ U where
  rank_ae : ∀ᵐ t ∂volume.restrict U, Module.finrank ℝ (tanE φ t) = r
  maximal : ∀ (d' : ℕ) (φ' : (Fin d' → ℝ) → Rep g G) (U' : Set (Fin d' → ℝ)), Avail Y ρ d' φ' U' →
    ∀ t ∈ U', Module.finrank ℝ (tanE φ' t) ≤ r

/-- The constant family is available, so there is a family of maximal rank. -/
theorem exists_maxAvail {Y : Set (CharSpace g G)} {ρ : Rep g G} (hρ : CharSpace.mk ρ ∈ Y) :
    ∃ d φ U r, MaxAvail Y ρ d φ U r := by
  let R : Set ℕ := {r | ∃ d φ U, Avail Y ρ d φ U ∧ ∃ t ∈ U, Module.finrank ℝ (tanE φ t) = r}
  have h0 : R.Nonempty := by
    refine ⟨_, 0, fun _ => ρ, univ, ⟨⟨isOpen_univ, fun s j k => analyticOnNhd_const⟩, convex_univ,
      mem_univ _, rfl, ae_of_all _ fun _ => hρ⟩, 0, mem_univ _, rfl⟩
  have hb : BddAbove R := by
    refine ⟨Module.finrank ℝ (Gen g → Mat n), ?_⟩
    rintro r ⟨d, φ, U, -, t, -, rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨d, φ, U, hav, t₁, ht₁, hr⟩ := Nat.sSup_mem h0 hb
  have hmax : ∀ (d' : ℕ) (φ' : (Fin d' → ℝ) → Rep g G) (U' : Set (Fin d' → ℝ)), Avail Y ρ d' φ' U' →
      ∀ t ∈ U', Module.finrank ℝ (tanE φ' t) ≤ sSup R :=
    fun d' φ' U' h' t ht => le_csSup hb ⟨d', φ', U', h', t, ht, rfl⟩
  refine ⟨d, φ, U, sSup R, hav, ?_, hmax⟩
  filter_upwards [rank_ae hav.analytic hav.convex.isPreconnected ht₁,
    ae_restrict_mem hav.analytic.1.measurableSet] with t ht htU
  exact le_antisymm (hmax d φ U hav t htU) (hr ▸ ht)

/-- **Extensions of a family of maximal rank have no new tangent vectors.** -/
theorem MaxAvail.extension {Y : Set (CharSpace g G)} {ρ : Rep g G} {φ : (Fin d → ℝ) → Rep g G}
    {U : Set (Fin d → ℝ)} {r : ℕ} (h : MaxAvail Y ρ d φ U r) {φ' : (Fin (d + l) → ℝ) → Rep g G}
    {U' : Set (Fin (d + l) → ℝ)} (h' : Avail Y ρ (d + l) φ' U')
    (hU' : ∀ t ∈ U, Fin.append t (0 : Fin l → ℝ) ∈ U')
    (hφ' : ∀ t ∈ U, φ' (Fin.append t (0 : Fin l → ℝ)) = φ t) :
    ∀ᵐ t ∂volume.restrict U, ∀ b : Fin l → ℝ, ∀ v : SurfaceGroup g → Mat n,
      (∀ x, HD (fun s : ℝ => toMat ((φ' (Fin.append t (s • b))).ev x) * star (toMat ((φ t).ev x)))
        (v x) 0) → (fun s => v (PresentedGroup.of s)) ∈ tanE φ t := by
  filter_upwards [h.rank_ae, ae_restrict_mem h.analytic.1.measurableSet] with t htr ht b v hv
  have hd : ∀ (t : Fin d → ℝ) (s : ℝ) (a : Fin d → ℝ) (b : Fin l → ℝ),
      Fin.append (t + s • a) (s • b) = Fin.append t 0 + s • Fin.append a b := by
    intro t s a b
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hpath : ∀ {k : ℕ} (t a : Fin k → ℝ), HasDerivAt (fun s : ℝ => t + s • a) a 0 := by
    intro k t a
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add t
  have hle : tanE φ t ≤ tanE φ' (Fin.append t 0) := by
    intro e he
    obtain ⟨a, rfl⟩ := mem_tanE.mp he
    refine mem_tanE.mpr ⟨Fin.append a 0, funext fun s => ?_⟩
    have h1 := HD_path h.analytic ht (hpath t a) (by simp) (PresentedGroup.of s)
    have h2 := HD_path h'.analytic (hU' t ht) (hpath (Fin.append t 0) (Fin.append a 0)) (by simp)
      (PresentedGroup.of s)
    refine h1.unique (h2.congr ?_)
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, t + s • a ∈ U := by
      have h4 : Continuous fun s : ℝ => t + s • a := by fun_prop
      exact h4.continuousAt.eventually_mem (h.analytic.1.mem_nhds (by simpa using ht))
    filter_upwards [h3] with s hs
    rw [← hd, smul_zero, hφ' _ hs, hφ' _ ht]
  have heq : tanE φ t = tanE φ' (Fin.append t 0) :=
    Submodule.eq_of_le_of_finrank_le hle
      ((h.maximal _ φ' U' h' _ (hU' t ht)).trans htr.ge)
  rw [heq]
  refine mem_tanE.mpr ⟨Fin.append 0 b, funext fun s => ?_⟩
  have h2 := HD_path h'.analytic (hU' t ht) (hpath (Fin.append t 0) (Fin.append 0 b)) (by simp)
    (PresentedGroup.of s)
  refine (hv _).unique (h2.congr (Eventually.of_forall fun s => ?_))
  rw [← hd, smul_zero, add_zero, hφ' _ ht]

end GoldmanDenseOrbits.Positive
