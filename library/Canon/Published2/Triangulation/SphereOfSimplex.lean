import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.SimplexBoundary
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The sphere triangulated by the boundary of a simplex

Let a simplex of a normed space contain the origin in its interior. Each ray from the origin meets
the boundary of the simplex in one point, so the radial projection is a homeomorphism from the
boundary onto the unit sphere.

## Main definitions

* `Published2.Triangulation.sphereOfSimplex b h`: the triangulation of the unit sphere by the
  boundary of the simplex with the vertices `b`.
-/

noncomputable section

open AbstractSimplicialComplex

namespace Published2.Triangulation

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable (b : AffineBasis (Fin (n + 2)) ℝ E)

private theorem mem_boundary_iff {y : Fin (n + 2) → ℝ} :
    y ∈ (simplexBoundaryB n).stdRealization ↔ y ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ i, y i = 0 := by
  constructor
  · intro hy
    obtain ⟨s, hs, hy1, hy2⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra hcon
      exact hs.2 (Finset.eq_univ_iff_forall.2 fun i => by_contra fun hi => hcon ⟨i, hi⟩)
    exact ⟨hy1, i, hy2 i hi⟩
  · rintro ⟨hy, i, hi⟩
    refine Set.mem_iUnion₂.2 ⟨Finset.univ.erase i, erase_univ_mem_faces_simplexBoundary i, hy,
      fun j hj => ?_⟩
    have hji : j = i := by simpa using hj
    rw [hji]
    exact hi

private theorem coord_sum {y : Fin (n + 2) → ℝ} (hy : ∑ i, y i = 1) (i : Fin (n + 2)) :
    b.coord i (∑ j, y j • b j) = y i := by
  rw [← Finset.univ.affineCombination_eq_linear_combination b y hy]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hy

private theorem coord_smul (i : Fin (n + 2)) (t : ℝ) (u : E) :
    b.coord i (t • u) = b.coord i 0 + t * (b.coord i u - b.coord i 0) := by
  have := (b.coord i).apply_lineMap 0 u t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, smul_zero, zero_add] at this
  rw [this]
  ring

variable {b} (h : (0 : E) ∈ interior (convexHull ℝ (Set.range b)))
include h

private theorem coord_zero_pos (i : Fin (n + 2)) : 0 < b.coord i 0 := by
  rw [b.interior_convexHull] at h
  exact h i

private theorem sum_ne_zero {y : Fin (n + 2) → ℝ} (hy : y ∈ (simplexBoundaryB n).stdRealization) :
    ∑ i, y i • b i ≠ 0 := by
  obtain ⟨hy1, i, hi⟩ := mem_boundary_iff.1 hy
  intro h0
  have h1 := coord_sum b hy1.2 i
  rw [h0, hi] at h1
  exact (coord_zero_pos h i).ne' h1

private theorem eq_of_eq_smul {y z : Fin (n + 2) → ℝ} (hy : y ∈ (simplexBoundaryB n).stdRealization)
    (hz : z ∈ (simplexBoundaryB n).stdRealization) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (e : ∑ i, y i • b i = r • ∑ i, z i • b i) : y = z := by
  obtain ⟨hy1, i, hi⟩ := mem_boundary_iff.1 hy
  obtain ⟨hz1, -⟩ := mem_boundary_iff.1 hz
  have key (j : Fin (n + 2)) : y j = (1 - r) * b.coord j 0 + r * z j := by
    rw [← coord_sum b hy1.2 j, e, coord_smul, coord_sum b hz1.2 j]
    ring
  have hr2 : r = 1 := by
    refine le_antisymm hr1 (not_lt.1 fun hlt => ?_)
    have h1 := mul_pos (sub_pos.2 hlt) (coord_zero_pos h i)
    have h2 := mul_nonneg hr.le (hz1.1 i)
    linarith [key i]
  funext j
  simpa [hr2] using key j

private theorem exists_eq_smul {u : E} (hu : u ≠ 0) :
    ∃ y ∈ (simplexBoundaryB n).stdRealization, ∃ t : ℝ, 0 < t ∧ ∑ i, y i • b i = t • u := by
  have hsum : ∑ i, (b.coord i u - b.coord i 0) = 0 := by
    rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have hne : ∃ i, b.coord i u - b.coord i 0 ≠ 0 := by
    by_contra! hall
    exact hu (b.ext_elem fun i => sub_eq_zero.1 (hall i))
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
    (fun i => -(b.coord i u - b.coord i 0)) (by rw [Finset.sum_neg_distrib, hsum, neg_zero])
    (by simpa only [Finset.mem_univ, true_and, neg_ne_zero] using hne)
  have hs : (Finset.univ.filter fun i => 0 < -(b.coord i u - b.coord i 0)).Nonempty :=
    ⟨i₀, by simpa using hi₀⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _
    (fun i => b.coord i 0 / -(b.coord i u - b.coord i 0)) hs
  have hj' : 0 < -(b.coord j u - b.coord j 0) := by simpa using hj
  set t := b.coord j 0 / -(b.coord j u - b.coord j 0) with ht
  have htpos : 0 < t := div_pos (coord_zero_pos h j) hj'
  refine ⟨fun i => b.coord i (t • u), mem_boundary_iff.2 ⟨⟨fun i => ?_, ?_⟩, j, ?_⟩, t, htpos, ?_⟩
  · change 0 ≤ b.coord i (t • u)
    rw [coord_smul]
    by_cases hi : 0 < -(b.coord i u - b.coord i 0)
    · have h1 := hmin i (by simpa using hi)
      rw [le_div_iff₀ hi] at h1
      linarith
    · have h1 := mul_nonneg htpos.le (not_lt.1 (fun h => hi (neg_pos.2 h)))
      linarith [coord_zero_pos h i]
  · exact b.sum_coord_apply_eq_one _
  · have h1 : t * -(b.coord j u - b.coord j 0) = b.coord j 0 := div_mul_cancel₀ _ hj'.ne'
    change b.coord j (t • u) = 0
    rw [coord_smul]
    linarith
  · exact b.linear_combination_coord_eq_self _

private theorem mem_sphere {y : Fin (n + 2) → ℝ} (hy : y ∈ (simplexBoundaryB n).stdRealization) :
    ‖∑ i, y i • b i‖⁻¹ • ∑ i, y i • b i ∈ Metric.sphere (0 : E) 1 := by
  simp [norm_smul, sum_ne_zero h hy]

private theorem bijective_radial : Function.Bijective
    fun y : (simplexBoundaryB n).stdRealization =>
      (⟨‖∑ i, y.1 i • b i‖⁻¹ • ∑ i, y.1 i • b i, mem_sphere h y.2⟩ : Metric.sphere (0 : E) 1) := by
  constructor
  · intro y z hyz
    replace hyz : ‖∑ i, y.1 i • b i‖⁻¹ • ∑ i, y.1 i • b i =
      ‖∑ i, z.1 i • b i‖⁻¹ • ∑ i, z.1 i • b i := congrArg Subtype.val hyz
    have hy := norm_pos_iff.2 (sum_ne_zero h y.2)
    have hz := norm_pos_iff.2 (sum_ne_zero h z.2)
    have e : ∑ i, y.1 i • b i =
        (‖∑ i, y.1 i • b i‖ * ‖∑ i, z.1 i • b i‖⁻¹) • ∑ i, z.1 i • b i := by
      rw [mul_smul, ← hyz, smul_inv_smul₀ hy.ne']
    have e' : ∑ i, z.1 i • b i =
        (‖∑ i, z.1 i • b i‖ * ‖∑ i, y.1 i • b i‖⁻¹) • ∑ i, y.1 i • b i := by
      rw [mul_smul, hyz, smul_inv_smul₀ hz.ne']
    refine Subtype.ext ?_
    rcases le_total ‖∑ i, y.1 i • b i‖ ‖∑ i, z.1 i • b i‖ with hle | hle
    · exact eq_of_eq_smul h y.2 z.2 (by positivity) (mul_inv_le_one_of_le₀ hle hz.le) e
    · exact (eq_of_eq_smul h z.2 y.2 (by positivity) (mul_inv_le_one_of_le₀ hle hy.le) e').symm
  · intro u
    have hu : ‖u.1‖ = 1 := by simp
    obtain ⟨y, hy, t, ht, e⟩ := exists_eq_smul h (norm_ne_zero_iff.1 (hu ▸ one_ne_zero))
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change ‖∑ i, y i • b i‖⁻¹ • ∑ i, y i • b i = u.1
    rw [e, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']

private theorem continuous_radial : Continuous
    fun y : (simplexBoundaryB n).stdRealization =>
      (⟨‖∑ i, y.1 i • b i‖⁻¹ • ∑ i, y.1 i • b i, mem_sphere h y.2⟩ : Metric.sphere (0 : E) 1) := by
  have hc : Continuous fun y : (simplexBoundaryB n).stdRealization => ∑ i, y.1 i • b i :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  exact ((hc.norm.inv₀ fun y => norm_ne_zero_iff.2 (sum_ne_zero h y.2)).smul hc).subtype_mk _

end

/-- The **triangulation of the unit sphere by the boundary of a simplex**, for a simplex with the
vertices `b` that contains the origin in its interior: a point of the boundary, given by its
barycentric coordinates, is sent to its radial projection, the point of the sphere on the same ray
from the origin.

See more: standard textbooks
Convention: the simplices of the triangulation are the nonempty proper sets of vertices, numbered as in `b`; the space is any normed space of dimension `n + 1`, `n ≥ 0`. -/
def sphereOfSimplex (b : AffineBasis (Fin (n + 2)) ℝ E)
    (h : (0 : E) ∈ interior (convexHull ℝ (Set.range b))) :
    TriangulationB (Metric.sphere (0 : E) 1) :=
  TriangulationB.ofHomeomorph (simplexBoundaryB n) <|
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun y => ⟨‖∑ i, y.1 i • b i‖⁻¹ • ∑ i, y.1 i • b i, mem_sphere h y.2⟩)
        (bijective_radial h))
      (continuous_radial h)

end Published2.Triangulation
