import Canon.Geometry.Manifold.Instances.RealProjectiveSpace
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Published3.LinearAlgebra.AffineChart
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests of the affine charts of projective space

* The coordinates do not depend on the choice of the homogeneous coordinates, and the charts cover
  the space.
* The two charts of the projective line `K ∪ {∞}` are `t` and `t⁻¹`; the point `∞` is not in the
  domain of the first.
* The changes of charts are smooth.  Over `ℝ` the charts are homeomorphisms of the open sets
  `xᵢ ≠ 0` of real projective space onto `ℝⁿ`, and charts of the smooth manifold; over `ℂ` and for
  `n = 2` they are those of the complex projective plane.
-/

namespace Published3

namespace AffineChartSanity

open Set Projectivization
open scoped ContDiff LinearAlgebra.Projectivization Manifold

variable {K : Type*} [DivisionRing K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
  [T1Space K] {n : ℕ}

/-- Value. The coordinates of the point `[x₀ : … : xₙ]`. -/
theorem affineChart_mk (i : Fin (n + 1)) {x : Fin (n + 1) → K} (hx : x ≠ 0) (k : Fin n) :
    affineChart i (mk K x hx) k = (x i)⁻¹ * x (i.succAbove k) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  simp [affineChart, ← ha, Units.smul_def, mul_assoc]

/-- Value. The domain consists of the points `[x₀ : … : xₙ]` with `xᵢ ≠ 0`. -/
theorem mk_mem_source_affineChart {i : Fin (n + 1)} {x : Fin (n + 1) → K} {hx : x ≠ 0} :
    mk K x hx ∈ (affineChart i).source ↔ x i ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x hx
  simp [affineChart, ← ha, Units.smul_def]

/-- Property. Every point is in the domain of one of the charts. -/
theorem exists_mem_source_affineChart (p : ℙ K (Fin (n + 1) → K)) :
    ∃ i, p ∈ (affineChart i).source := by
  induction p with | h x hx =>
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact ⟨i, mk_mem_source_affineChart.2 hi⟩

/-- Property. The chart is onto `Kⁿ`. -/
theorem image_affineChart (i : Fin (n + 1)) :
    affineChart i '' (affineChart i).source = (univ : Set (Fin n → K)) :=
  (affineChart i).image_source_eq_target

/-- Example. The chart `x₁ ≠ 0` of the projective line `K ∪ {∞}` is the coordinate `t`. -/
theorem affineChart_one_projectiveLine [DecidableEq K] (t : K) :
    affineChart 1 (OnePoint.equivProjectivization K t) = fun _ => t := by
  ext k
  fin_cases k
  simp [affineChart_mk]

/-- Example. The chart `x₀ ≠ 0` of the projective line `K ∪ {∞}` is the coordinate `t⁻¹`. -/
theorem affineChart_zero_projectiveLine [DecidableEq K] (t : K) :
    affineChart 0 (OnePoint.equivProjectivization K t) = fun _ => t⁻¹ := by
  ext k
  fin_cases k
  simp [affineChart_mk]

/-- Non-example. The point `∞` of the projective line is not in the domain of the chart `x₁ ≠ 0`. -/
theorem infty_notMem_source_affineChart [DecidableEq K] :
    OnePoint.equivProjectivization K OnePoint.infty ∉ (affineChart 1).source := by
  simp [mk_mem_source_affineChart]

/-- Property. The changes of charts are analytic. -/
theorem contDiffOn_affineChart {𝕜 : Type*} [NontriviallyNormedField 𝕜] (i j : Fin (n + 1)) :
    ContDiffOn 𝕜 ω (affineChart j ∘ (affineChart i).symm)
      ((affineChart i).symm.trans (affineChart (K := 𝕜) j)).source := by
  have h (k : Fin (n + 1)) :
      ContDiff 𝕜 ω fun y : Fin n → 𝕜 => (i.insertNth 1 y : Fin (n + 1) → 𝕜) k := by
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨l, rfl⟩
    · simpa using contDiff_const
    · simpa using contDiff_apply 𝕜 𝕜 l
  refine contDiffOn_pi.2 fun k => ?_
  refine (((h j).contDiffOn.inv fun y hy => mk_mem_source_affineChart.1 hy.2).mul
    (h (j.succAbove k)).contDiffOn).congr fun y _ => ?_
  exact affineChart_mk j (insertNth_one_ne_zero i y) k

/-- Example. Over the real numbers the `i`-th chart is a homeomorphism of an open subset of real
projective space onto `ℝⁿ`, and belongs to the smooth manifold. -/
theorem exists_openPartialHomeomorph (i : Fin (n + 1)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (FinRealProjectiveSpace n), e.target = univ ∧
      ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : x ≠ 0) (hx' : x.ofLp ≠ 0),
        (mk ℝ x hx ∈ e.source ↔ mk ℝ x.ofLp hx' ∈ (affineChart i).source) ∧
          (e (mk ℝ x hx)).ofLp = affineChart i (mk ℝ x.ofLp hx') :=
  ⟨FinRealProjectiveSpace.affineChart i, IsManifold.subset_maximalAtlas (mem_range_self i), rfl,
    fun _ _ hx' => ⟨mk_mem_source_affineChart.symm, funext fun k =>
      (div_eq_inv_mul _ _).trans (affineChart_mk i hx' k).symm⟩⟩

/-- Example. The charts of the complex projective plane as a smooth 4-manifold. -/
theorem projectivePlane_chart (i : Fin 3) (p : Kirby.ProjectivePlane) :
    Kirby.ProjectivePlane.chart i p = Kirby.toR4 (affineChart i p 0, affineChart i p 1) ∧
      (p ∈ (Kirby.ProjectivePlane.chart i).source ↔ p ∈ (affineChart i).source) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
  refine ⟨congrArg Kirby.toR4 (Prod.ext ?_ ?_),
    Kirby.ProjectivePlane.mk_mem_affine.trans mk_mem_source_affineChart.symm⟩
  · exact (div_eq_inv_mul _ _).trans (affineChart_mk i hx 0).symm
  · exact (div_eq_inv_mul _ _).trans (affineChart_mk i hx 1).symm

end AffineChartSanity

end Published3
