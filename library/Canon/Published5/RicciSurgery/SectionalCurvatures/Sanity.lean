/-
Tests of the sectional curvatures at a point.
-/
import Canon.Lemmas.Published5.SectionalCurvatures
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Riemannian.ThreeDim.Curvature
import Canon.Lemmas.Riemannian.WarpedExpCurvature
import Canon.Lemmas.Riemannian.WarpedFields
import Canon.Published5.RicciSurgery.ScalarCurvature.Sanity
import Canon.Published5.RicciSurgery.SectionalCurvatures
import Canon.Riemannian.CurvatureNorm

/-!
# Tests for `Published5.RicciSurgery.sectionalCurvatures`
-/

namespace Published5.RicciSurgery.sectionalCurvatures

open scoped Manifold ContDiff
open Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The sectional curvatures may be computed in any chart. -/
theorem eq_of_mem_atlas (g : RiemannianMetric n M)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he : e ∈ atlas _ M) {x : M}
    (hx : x ∈ e.source) : sectionalCurvatures g x = {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧
      sectionalCurvature (chartMetric g.inner e) (e x) v w = κ} :=
  setOf_sectionalCurvature_eq g g (f := id) isOpen_univ contMDiffOn_id
    (fun z _ v w => by rw [mfderiv_id]; rfl) he (chart_mem_atlas _ x) hx trivial
      (mem_chart_source _ x)

/-- Isometries preserve the sectional curvatures. -/
theorem comp_isometry {g : RiemannianMetric n M} {h : RiemannianMetric n N}
    {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : IsIsometry g h f) (x : M) :
    sectionalCurvatures h (f x) = sectionalCurvatures g x :=
  setOf_sectionalCurvature_eq g h isOpen_univ f.contMDiff.contMDiffOn
    (fun z _ v w => (hf z v w).symm) (chart_mem_atlas _ x) (chart_mem_atlas _ (f x))
      (mem_chart_source _ x) trivial (mem_chart_source _ (f x))

/-- The sectional curvatures at a point form a compact set, so there is a least one and a greatest
one. -/
theorem isCompact (g : RiemannianMetric n M) (x : M) : IsCompact (sectionalCurvatures g x) :=
  isCompact_setOf_sectionalCurvature (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt _ x).map_source (mem_chart_source _ x))

/-- In dimension two and above there are sectional curvatures. -/
theorem nonempty (hn : 2 ≤ n) (g : RiemannianMetric n M) (x : M) :
    (sectionalCurvatures g x).Nonempty := by
  have h2 : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  have := Module.nontrivial_of_finrank_pos (one_pos.trans h2)
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨w, hvw⟩ := exists_linearIndependent_pair_of_one_lt_finrank h2 hv
  exact ⟨_, v, w, hvw, rfl⟩

/-- A metric of constant curvature `κ` has no other sectional curvature. -/
theorem of_hasConstantCurvature (hn : 2 ≤ n) {g : RiemannianMetric n M} {κ : ℝ}
    (h : HasConstantCurvature g κ) (x : M) : sectionalCurvatures g x = {κ} :=
  Set.eq_singleton_iff_nonempty_unique_mem.2
    ⟨nonempty hn g x, fun _ ⟨v, w, hvw, hκ⟩ => hκ.symm.trans (h.at_chartAt x v w hvw)⟩

/-- If the sectional curvatures at a point are at least `m`, then the scalar curvature is at least
`n (n - 1) m` there. -/
theorem mul_le_scalarCurvature {g : RiemannianMetric n M} {x : M} {m : ℝ}
    (h : ∀ κ ∈ sectionalCurvatures g x, m ≤ κ) : n * (n - 1) * m ≤ scalarCurvature g x := by
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  obtain ⟨b, hb⟩ := hm.exists_orthogonal_basis (chartAt (EuclideanSpace ℝ (Fin n)) x x)
  rw [scalarCurvature.eq_scal]
  refine le_of_le_of_eq ?_ (scal_eq_sum_sectionalCurvature hm hy b hb).symm
  calc (n * (n - 1) * m : ℝ) = ∑ i : Fin n, ∑ j : Fin n, (m - if i = j then m else 0) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · rw [sub_self]
  · rw [sub_zero]
    refine h _ ⟨b i, b j, LinearIndependent.pair_iff.2 fun s t hst => ⟨?_, ?_⟩, rfl⟩
    · simpa [hij, Ne.symm hij] using congrArg (b.coord i) hst
    · simpa [hij, Ne.symm hij] using congrArg (b.coord j) hst

/-- The sectional curvatures are bounded by the norm of the curvature tensor. -/
theorem abs_le_curvatureNorm {g : RiemannianMetric n M} {x : M} {κ : ℝ}
    (hκ : κ ∈ sectionalCurvatures g x) : |κ| ≤ curvatureNorm g x := by
  obtain ⟨v, w, hvw, rfl⟩ := hκ
  exact Real.abs_le_sqrt (sq_sectionalCurvature_le
    (isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x))
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) hvw)

/-- The unit sphere has the single sectional curvature one. -/
theorem unitSphere (hn : 2 ≤ n) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sectionalCurvatures (sphereRoundMetric n) x = {1} :=
  of_hasConstantCurvature hn (hasConstantCurvature_sphereRoundMetric n) x

/-- For the metric `dr² + e^{2r} dμ² + cosh² r dλ²` on `ℝ³` the sectional curvatures at a point fill
the interval from `-1` to `-tanh r`: there are many of them, and they change with the point. -/
theorem exists_warpedMetric : ∃ g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)),
    (∀ x, g.inner x = warpedMetric Real.exp Real.cosh x) ∧
    ∀ x, sectionalCurvatures g x = Set.Icc (-1) (-Real.tanh (x 0)) := by
  have hg : LocalModels.IsLocalMetric (X := EuclideanSpace ℝ (Fin 3))
      fun _ => warpedMetric Real.exp Real.cosh :=
    { contDiffOn := fun _ _ =>
        (contDiff_warpedMetric Real.contDiff_exp Real.contDiff_cosh).contDiffOn
      symm := fun _ _ y _ => warpedMetric_comm _ _ y
      pos := fun _ _ y _ _ => warpedMetric_self_pos (Real.exp_ne_zero _) (Real.cosh_pos _).ne'
      compat := fun e he e' he' x _ _ u v => by
        rw [chartedSpaceSelf_atlas] at he he'
        subst he he'
        simp }
  refine ⟨LocalModels.metric hg, fun x => rfl, fun x => ?_⟩
  have hE := Real.exp_pos (x 0)
  have hC := Real.cosh_pos (x 0)
  set T := Real.tanh (x 0) with hT
  have hS : Real.sinh (x 0) = T * Real.cosh (x 0) := by
    rw [hT, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hC.ne']
  have hT1 : T < 1 := Real.tanh_lt_one _
  have key (v w : EuclideanSpace ℝ (Fin 3)) :
      sectionalCurvature (AdmitsCompleteMetricWithCurvatureIn.chartMetric
        (LocalModels.metric hg).inner (chartAt _ x)) (chartAt (EuclideanSpace ℝ (Fin 3)) x x) v w =
      -(Real.exp (x 0) ^ 2 * (v 0 * w 1 - v 1 * w 0) ^ 2 +
          Real.cosh (x 0) ^ 2 * (v 0 * w 2 - v 2 * w 0) ^ 2 +
          T * (Real.exp (x 0) ^ 2 * Real.cosh (x 0) ^ 2 * (v 1 * w 2 - v 2 * w 1) ^ 2)) /
        (Real.exp (x 0) ^ 2 * (v 0 * w 1 - v 1 * w 0) ^ 2 +
          Real.cosh (x 0) ^ 2 * (v 0 * w 2 - v 2 * w 0) ^ 2 +
          Real.exp (x 0) ^ 2 * Real.cosh (x 0) ^ 2 * (v 1 * w 2 - v 2 * w 1) ^ 2) := by
    rw [hg.sectionalCurvature_chartMetric (chart_mem_atlas _ x)
      ((chartAt _ x).map_source (mem_chart_source _ x))]
    change sectionalCurvature _ x v w = _
    rw [sectionalCurvature, warpedMetric_gram, warpedMetric_exp_curvature_apply
      Real.contDiff_cosh.contDiffAt hC.ne']
    simp only [Real.deriv_cosh, Real.deriv_sinh, hS]
    congr 1
    ring
  ext κ
  constructor
  · rintro ⟨v, w, hvw, rfl⟩
    have hD := warpedMetric_gram_pos (f := Real.exp) (h := Real.cosh) hE.ne' hC.ne' hvw
    have hA : 0 ≤ Real.exp (x 0) ^ 2 * (v 0 * w 1 - v 1 * w 0) ^ 2 := by positivity
    have hB : 0 ≤ Real.cosh (x 0) ^ 2 * (v 0 * w 2 - v 2 * w 0) ^ 2 := by positivity
    have hc : 0 ≤ Real.exp (x 0) ^ 2 * Real.cosh (x 0) ^ 2 * (v 1 * w 2 - v 2 * w 1) ^ 2 := by
      positivity
    change sectionalCurvature _ _ v w ∈ _
    rw [key, Set.mem_Icc, le_div_iff₀ hD, div_le_iff₀ hD]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have h3 := Real.sq_sqrt (sub_nonneg.2 (le_neg.1 h2))
    have h4 := Real.sq_sqrt (neg_le_iff_add_nonneg'.1 h1)
    have hvw : LinearIndependent ℝ
        ![!₂[0, 1, 0], !₂[√(-κ - T), 0, √(1 + κ) / Real.cosh (x 0)]] := by
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      have e0 : t = 0 ∨ √(-κ - T) = 0 := by simpa using congrArg (fun v => v 0) hst
      have e2 : t = 0 ∨ √(1 + κ) = 0 := by simpa [hC.ne'] using congrArg (fun v => v 2) hst
      refine ⟨by simpa using congrArg (fun v => v 1) hst, by_contra fun ht => ?_⟩
      rw [e0.resolve_left ht] at h3
      rw [e2.resolve_left ht] at h4
      linarith
    refine ⟨_, _, hvw, (key _ _).trans
      ((div_eq_iff (warpedMetric_gram_pos hE.ne' hC.ne' hvw).ne').2 ?_)⟩
    simp [div_pow, h3, h4]
    field_simp
    ring

end Published5.RicciSurgery.sectionalCurvatures
