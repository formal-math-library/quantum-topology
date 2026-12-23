/-
Tests of standard caps.
-/
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Lemmas.Published5.StandardCap
import Canon.Lemmas.Published5.VectorSpaceMetric
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Published5.RicciSurgery.Neck.Sanity

/-!
# Tests for `Published5.RicciSurgery.IsStandardCap`
-/

namespace Published5.RicciSurgery.IsStandardCap

open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set Metric Riemannian

variable {k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))}

/-- There is a standard cap. -/
theorem exists_isStandardCap :
    ∃ k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), IsStandardCap k :=
  (Published5.exists_isStandardCap 0).imp fun _ => And.left

/-- Outside the unit ball a standard cap has the scalar curvature of the cylinder. -/
theorem scalarCurvature_eq_one (h : IsStandardCap k) {y : EuclideanSpace ℝ (Fin 3)} (hy : 1 < ‖y‖) :
    scalarCurvature k y = 1 := by
  have h0 : ∀ z ∈ {z : EuclideanSpace ℝ (Fin 3) | 1 < ‖z‖}, 0 < ‖z‖ ^ 2 := fun z hz =>
    pow_pos (one_pos.trans hz) 2
  have hm : IsMetricOn cylinder {z : EuclideanSpace ℝ (Fin 3) | 1 < ‖z‖} :=
    isMetricOn_radialMetric (isOpen_lt continuous_const continuous_norm)
      (fun z hz => contDiffAt_const.div contDiffAt_id (h0 z hz).ne')
        fun z hz => div_pos two_pos (h0 z hz)
  refine (sum_inv_gram_mul_ricciTensor k y).trans ((scal_eq_of_chartMetric_eq k
    (StructureGroupoid.id_mem_maximalAtlas _) (mem_univ y) hm hy fun z hz => ?_).trans
      ((scal_radialMetric_div two_pos (norm_pos_iff.1 (one_pos.trans hy))).trans
        (div_self two_ne_zero)))
  exact (chartMetric_of_symm_eq_id k.inner rfl z).trans (h.eq_cylinder z (le_of_lt hz))

/-- Far from the origin all points of a standard cap are centres of long necks. -/
theorem exists_isNeck (h : IsStandardCap k) {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : neckRadius ε ≤ ‖x‖) : ∃ e, IsNeck ε k x e :=
  IsNeck.exists_of_eq_cylinder h.eq_cylinder hε hx

/-- A standard cap does not have constant sectional curvature. -/
theorem not_hasConstantCurvature (h : IsStandardCap k) (κ : ℝ) : ¬ HasConstantCurvature k κ := by
  intro hκ
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_two
  have hy1 : 1 < ‖y‖ := hy ▸ one_lt_two
  have hR := ((sum_inv_gram_mul_ricciTensor k y).trans
    (scal_of_hasConstantCurvature hκ y)).symm.trans
    (h.scalarCurvature_eq_one hy1)
  have hk : k.inner =ᶠ[𝓝 y] cylinder := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy1] with z hz
    exact h.eq_cylinder z (le_of_lt hz)
  have hy0 : y ≠ 0 := norm_pos_iff.1 (one_pos.trans hy1)
  obtain ⟨v, hv⟩ : ∃ v, LinearIndependent ℝ ![y, v] :=
    exists_linearIndependent_pair_of_one_lt_finrank (by simp) hy0
  have h1 := hκ (OpenPartialHomeomorph.refl _) (by simp) y (mem_univ y) y v hv
  rw [show AdmitsCompleteMetricWithCurvatureIn.chartMetric k.inner (OpenPartialHomeomorph.refl _) =
    k.inner from funext (chartMetric_of_symm_eq_id k.inner rfl),
      LocalModels.sectionalCurvature_congr hk,
    cylinder.sectionalCurvature_eq_zero hy0] at h1
  rw [← h1, mul_zero] at hR
  exact zero_ne_one hR

/-- The scalar curvature of a standard cap is nowhere negative. -/
theorem scalarCurvature_nonneg (h : IsStandardCap k) (y : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ scalarCurvature k y := by
  have hm := isMetricOn_chartMetric k (e := OpenPartialHomeomorph.refl _)
    (by rw [chartedSpaceSelf_atlas])
  rw [show AdmitsCompleteMetricWithCurvatureIn.chartMetric k.inner (OpenPartialHomeomorph.refl _) =
    k.inner from funext (chartMetric_of_symm_eq_id k.inner rfl)] at hm
  exact (hm.scal_nonneg_of_sectionalCurvature_nonneg (mem_univ y)
    fun u v _ => h.sectionalCurvature_nonneg y u v).trans_eq
      ((sum_inv_gram_mul_ricciTensor k y).trans (scal_eq_coord_scal k y)).symm

/-- At the origin a standard cap is a multiple of the Euclidean metric. -/
theorem exists_inner_zero_eq (h : IsStandardCap k) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : EuclideanSpace ℝ (Fin 3),
      k.inner (0 : EuclideanSpace ℝ (Fin 3)) u v = c * ⟪u, v⟫ := by
  let g : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    k.inner (0 : EuclideanSpace ℝ (Fin 3))
  have hs (u v : EuclideanSpace ℝ (Fin 3)) : g u v = g v u :=
    k.symm (0 : EuclideanSpace ℝ (Fin 3)) u v
  have hg (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (w : EuclideanSpace ℝ (Fin 3)) : g (A w) (A w) = g w w :=
    (congrArg (fun z => (k.inner z : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) (A w) (A w))
      (map_zero A)).symm.trans (h.inner_map A 0 w w)
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
  have hw (w : EuclideanSpace ℝ (Fin 3)) : g w w = g e e * ‖w‖ ^ 2 := by
    rw [← hg (Submodule.reflection (ℝ ∙ (w - ‖w‖ • e))ᗮ) w,
      Submodule.reflection_sub (by simp [norm_smul, he])]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  refine ⟨g e e, k.pos (0 : EuclideanSpace ℝ (Fin 3)) e (norm_ne_zero_iff.1 (he ▸ one_ne_zero)),
    fun u v => ?_⟩
  have huv := hw (u + v)
  rw [norm_add_sq_real] at huv
  simp only [map_add, add_apply] at huv
  change g u v = _
  linarith [hw u, hw v, hs u v]

end Published5.RicciSurgery.IsStandardCap
