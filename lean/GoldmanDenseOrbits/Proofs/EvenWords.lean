-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GoldmanDenseOrbits.Proofs.Sec10Circle
public import GoldmanDenseOrbits.Proofs.Sec10Matrices
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.Monoid

public section

namespace GoldmanDenseOrbits

open Set Matrix Complex

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ

/-- Every even word factors into successive pairs of reflections. -/
@[expose] noncomputable def products (s : Fin 3 → Mat) : Submonoid Mat :=
  Submonoid.closure (range fun ij : Fin 3 × Fin 3 ↦ s ij.1 * s ij.2)

private theorem pair_mem (s : Fin 3 → Mat) (i j : Fin 3) : s i * s j ∈ products s :=
  Submonoid.subset_closure ⟨(i,j), rfl⟩

/-- Conjugation by the third involution preserves the closed even-word image. -/
theorem involution_conj (s : Fin 3 → Mat) (hs : s 2 * s 2 = 1)
    {A : Mat} (hA : A ∈ (products s).topologicalClosure) :
    s 2 * A * s 2 ∈ (products s).topologicalClosure := by
  have hmap : MapsTo (fun B ↦ s 2 * B * s 2) (products s : Set Mat) (products s) := by
    intro B hB
    change B ∈ Submonoid.closure _ at hB
    induction hB using Submonoid.closure_induction with
    | mem x h =>
      obtain ⟨⟨i, j⟩, rfl⟩ := h
      change s 2 * (s i * s j) * s 2 ∈ products s
      simpa only [mul_assoc] using (products s).mul_mem (pair_mem s 2 i) (pair_mem s j 2)
    | one =>
      change s 2 * 1 * s 2 ∈ products s
      rw [mul_one, hs]
      exact (products s).one_mem
    | mul B C _ _ hb hc =>
      have he : s 2 * (B * C) * s 2 = (s 2 * B * s 2) * (s 2 * C * s 2) := by
        rw [← mul_assoc _ (s 2 * C) (s 2), mul_assoc (s 2 * B) (s 2) (s 2 * C),
          ← mul_assoc (s 2) (s 2), hs, one_mul]
        simp only [mul_assoc]
      change s 2 * (B * C) * s 2 ∈ products s
      rw [he]
      exact (products s).mul_mem hb hc
  exact hmap.closure ((continuous_const.mul continuous_id).mul continuous_const) hA

@[expose] noncomputable def triple (α β : ℝ) : Fin 3 → Mat :=
  ![sMat (planeVec α), sMat (planeVec β), sMat v3]

private theorem v3_unit : star v3 ⬝ᵥ v3 = 1 := by
  apply realVec_unit
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem third_sq (α β : ℝ) : triple α β 2 * triple α β 2 = 1 :=
  sMat_mul_self v3 v3_unit

/-- All the even words and all their limits are special unitary. -/
theorem products_special (α β : ℝ) :
    (products (triple α β)).topologicalClosure ≤ specialUnitaryGroup (Fin 3) ℂ := by
  have h (i : Fin 3) : triple α β i ∈ specialUnitaryGroup (Fin 3) ℂ := by
    fin_cases i
    · exact (sec10_s_mem_SU3_proof _ (planeVec_unit α)).1
    · exact (sec10_s_mem_SU3_proof _ (planeVec_unit β)).1
    · exact (sec10_s_mem_SU3_proof _ v3_unit).1
  apply Submonoid.topologicalClosure_minimal
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨ij, rfl⟩
    exact (specialUnitaryGroup (Fin 3) ℂ).mul_mem (h _) (h _)
  · have he : (specialUnitaryGroup (Fin 3) ℂ : Set Mat) =
        (unitary Mat : Set Mat) ∩ {A : Mat | A.det = 1} := by
      ext A
      exact mem_specialUnitaryGroup_iff
    rw [he]
    exact isClosed_unitary.inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- Integer powers in the dense circle are limits of even words. Both
directions are represented by positive-length words in the involutions. -/
theorem circle_in_even_closure (α β : ℝ) (hirr : Irrational ((α - β) / Real.pi)) (t : ℝ) :
    circleMat t ∈ (products (triple α β)).topologicalClosure := by
  have hsub : (range fun n : ℤ ↦ circleMat (n * (2 * (α - β)))) ⊆
      (products (triple α β) : Set Mat) := by
    rintro _ ⟨z, rfl⟩
    change circleMat (z * (2 * (α - β))) ∈ products (triple α β)
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · rw [Int.cast_natCast, ← (sec10_s1s2_circle_proof α β).2.2.2 n]
      exact (products _).pow_mem (pair_mem (triple α β) 0 1) n
    · rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← mul_neg, ← circleMat_pow,
        ← (sec10_s1s2_circle_proof α β).2.2.1]
      exact (products _).pow_mem (pair_mem (triple α β) 1 0) n
  apply closure_mono hsub
  rw [sec10_circle_dense_proof α β hirr]
  exact mem_range_self t

end GoldmanDenseOrbits
