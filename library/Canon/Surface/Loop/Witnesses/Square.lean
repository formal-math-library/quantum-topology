/-
The square as a piecewise-linear circle of the plane.
-/
import Canon.PL.Map.Sanity
import Mathlib.Analysis.Complex.Circle

/-!
# Squares and circles in the plane

Lemmas for the tests of loops on surfaces: the boundary of a square is piecewise linearly embedded
and is a topological circle, and a piecewise-linearly embedded circle is not round.
-/

open Topology Function Set
open scoped Manifold

namespace Surface.LoopWitness

/-- The plane is a piecewise-linear manifold. -/
theorem isPLManifold_complex : PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ :=
  { toHasGroupoid := hasGroupoid_model_space ℂ _ }

/-- The boundary of the square `[-1, 1]²` in the plane. -/
def square : Set ℂ := {w | max |w.re| |w.im| = 1}

/-- The standard piecewise-linear circle, read in the plane. -/
noncomputable def squareMap (p : Metric.sphere (0 : ℝ × ℝ) 1) : ℂ :=
  Complex.equivRealProdCLM.symm (p : ℝ × ℝ)

/-- The square is the image of the standard piecewise-linear circle. -/
theorem range_squareMap : range squareMap = square := by
  ext w
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm, Prod.norm_def] at hp
    simpa [square, squareMap, Real.norm_eq_abs] using hp
  · intro hw
    exact ⟨⟨(w.re, w.im), mem_sphere_zero_iff_norm.2 (by
        simpa [Prod.norm_def, Real.norm_eq_abs, square] using hw)⟩,
      Complex.equivRealProdCLM.symm_apply_apply w⟩

/-- The square is piecewise-linearly embedded in the plane. -/
theorem isPLMap_squareMap [PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ] :
    PL.IsPLMap 𝓘(ℝ, ℂ) squareMap :=
  PL.MapSanity.isPLMap_of_affine_on_finite_cover
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val) {univ} (by simp)
    fun _ _ => ⟨(Complex.equivRealProdCLM.symm :
      (ℝ × ℝ) →L[ℝ] ℂ).toLinearMap.toAffineMap, fun _ _ => rfl⟩

/-- The square map is a topological embedding. -/
theorem isEmbedding_squareMap : IsEmbedding squareMap :=
  Complex.equivRealProdCLM.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

/-- A piecewise-linearly embedded circle of the plane is not contained in the unit circle. -/
theorem not_range_subset_unitCircle [PL.IsPLManifold 𝓘(ℝ, ℂ) ℂ]
    {γ : Metric.sphere (0 : ℝ × ℝ) 1 → ℂ} (hγ : PL.IsPLMap 𝓘(ℝ, ℂ) γ) (hinj : Injective γ) :
    ¬ range γ ⊆ Metric.sphere (0 : ℂ) 1 := by
  intro hsub
  obtain ⟨-, F, hF, haff⟩ :=
    (PL.MapSanity.isPLMap_iff_affine_on_finite_cover_of_isCompact (isCompact_sphere _ _)).1 hγ
  have hside : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (1 : ℝ)) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := fun t ht => by
    simp [Prod.norm_def, Real.norm_eq_abs, abs_le.2 ⟨ht.1, ht.2⟩]
  have hcov : Icc (-1 : ℝ) 1 ⊆ ⋃ s ∈ F, {t | t ∈ Icc (-1 : ℝ) 1 ∧ (t, (1 : ℝ)) ∈ s} := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hF (hside t ht))
    exact mem_iUnion₂.2 ⟨s, hs, ht, hts⟩
  obtain ⟨s, hs, hinf⟩ : ∃ s ∈ F, {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧ (t, (1 : ℝ)) ∈ s}.Infinite := by
    by_contra! hfin
    exact (Icc_infinite (by norm_num : (-1 : ℝ) < 1))
      ((F.finite_toSet.biUnion hfin).subset hcov)
  obtain ⟨a, ha⟩ := haff s hs
  obtain ⟨u, hu⟩ := hinf.nonempty
  obtain ⟨v, hv, hvu⟩ := (hinf.sdiff (finite_singleton u)).nonempty
  obtain ⟨w, hw, hwuv⟩ := (hinf.sdiff ((finite_singleton u).insert v)).nonempty
  simp only [mem_singleton_iff, mem_insert_iff, not_or] at hvu hwuv
  -- On the top side the map is `t ↦ b + t • d`.
  set d : ℂ := a.linear (1, 0) with hd
  set b : ℂ := a (0, 1) with hb
  have hval : ∀ t, a (t, 1) = b + t • d := fun t => by
    rw [hd, hb, ← map_smul, add_comm, ← vadd_eq_add, ← a.map_vadd]
    simp
  have key : ∀ t, ∀ ht : t ∈ Icc (-1 : ℝ) 1, (t, (1 : ℝ)) ∈ s →
      γ ⟨(t, 1), hside t ht⟩ = b + t • d := fun t ht hts => by rw [ha _ hts, hval]
  have hd0 : d ≠ 0 := by
    intro h0
    have := (key v hv.1 hv.2).trans ((key u hu.1 hu.2).trans (by simp [h0])).symm
    exact hvu (congrArg Prod.fst (congrArg Subtype.val (hinj this)))
  have hsq : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (1 : ℝ)) ∈ s →
      (b.re + t * d.re) ^ 2 + (b.im + t * d.im) ^ 2 = 1 := fun t ht hts => by
    have h := hsub ⟨_, key t ht hts⟩
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      Complex.sq_norm, Complex.normSq_apply] at h
    simpa [sq] using h
  have e1 := hsq u hu.1 hu.2
  have e2 := hsq v hv.1 hv.2
  have e3 := hsq w hw.1 hw.2
  have h12 : (v + u) * (d.re ^ 2 + d.im ^ 2) + 2 * (b.re * d.re + b.im * d.im) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hvu) (by linear_combination e2 - e1)
  have h13 : (w + u) * (d.re ^ 2 + d.im ^ 2) + 2 * (b.re * d.re + b.im * d.im) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hwuv.2) (by linear_combination e3 - e1)
  have h0 : d.re ^ 2 + d.im ^ 2 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 hwuv.1) (by linear_combination h13 - h12)
  exact hd0 (Complex.ext (by simp; nlinarith [sq_nonneg d.im, sq_nonneg d.re])
    (by simp; nlinarith [sq_nonneg d.im, sq_nonneg d.re]))

end Surface.LoopWitness
