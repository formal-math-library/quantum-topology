import Canon.Skein.KauffmanPictures
import Canon.Lemmas.ComplementaryLemmas.SkeinFlap
import Canon.Lemmas.ComplementaryLemmas.SmoothSkeinTriples
import Canon.Lemmas.Skein.SkeinRelatedBall
import Canon.Lemmas.Skein.SkeinRelatedOpens
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Kauffman skein related framed links

* The three pictures: sample points, the cube, the faces `x = ±1` where the strands leave the
  ball, the horizontal cross-sections, and the comparison with the ribbons of
  `Canon.Skein.TameBalls`, which are the same sets inside the cube as a subtype.
* Oriented 3-manifolds and oriented balls: `ℝ³` and its open subsets, linear charts, the
  reflection, independence of the chart.
* The relation: the honest crossing link of `Canon.Skein.HonestTriple` and its two smoothings are
  a triple in the cube and are Kauffman skein related, as are their images under orientation
  preserving homeomorphisms of `ℝ³`; mirror images, exchanged smoothings, links which differ
  outside the ball and links with a flap in the place of a strand are not triples in the ball; the
  relation is invariant under isotopy, and it does not hold for the empty link.
* The skein triples of smooth framed links (`Skein.IsSkeinTriple`) are Kauffman skein related.
-/

namespace KauffmanSkein.Sanity

open Set Topology KauffmanSkein KauffmanSkein.IsSkeinRelated Canon.Skein Canon.Skein.HonestPort
open scoped Manifold ContDiff

/-! ### The three pictures -/

/-- The point `(1/2, 1/4, 1/4)` lies on the overstrand band of the crossing. -/
theorem mem_crossingRibbon_over : ((1 / 2, 1 / 4, 1 / 4) : ℝ × ℝ × ℝ) ∈ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- The point `(1/2, -1/4, -1/4)` lies on the understrand band of the crossing. -/
theorem mem_crossingRibbon_under :
    ((1 / 2, -1 / 4, -1 / 4) : ℝ × ℝ × ℝ) ∈ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- The mirror image `(1/2, 1/4, -1/4)` of a point of the overstrand is not on the crossing. -/
theorem notMem_crossingRibbon_mirror :
    ((1 / 2, 1 / 4, -1 / 4) : ℝ × ℝ × ℝ) ∉ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- At `x = 0` the overstrand passes at height `1/2` and the understrand at height `-1/2`. -/
theorem mem_crossingRibbon_center :
    ((0, 0, 1 / 2) : ℝ × ℝ × ℝ) ∈ crossingRibbon ∧
      ((0, 0, -1 / 2) : ℝ × ℝ × ℝ) ∈ crossingRibbon ∧
        ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- The overstrand runs from `(-1, -1/2, 0)` to `(1, 1/2, 0)`. -/
theorem mem_crossingRibbon_over_ends :
    ((-1, -1 / 2, 0) : ℝ × ℝ × ℝ) ∈ crossingRibbon ∧
      ((1, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- The cross-sections of the two bands of the crossing are horizontal segments of length
`1/4` in the direction of `y`, centred on the strands `y = x / 2` and `y = -x / 2`. -/
theorem crossingRibbon_section {x s : ℝ} (hx : |x| ≤ 1) (hs : |s| ≤ 1 / 8) :
    ((x, x / 2 + s, (1 - |x|) / 2) : ℝ × ℝ × ℝ) ∈ crossingRibbon ∧
      ((x, -(x / 2) + s, -((1 - |x|) / 2)) : ℝ × ℝ × ℝ) ∈ crossingRibbon := by
  refine ⟨⟨hx, Or.inl ⟨?_, rfl⟩⟩, ⟨hx, Or.inr ⟨?_, rfl⟩⟩⟩
  · simpa using hs
  · simpa using hs

/-- The band of the overstrand has half-width `1/8`: `(0, 1/8, 1/2)` is on it and
`(0, 1/4, 1/2)` is not. -/
theorem crossingRibbon_width :
    ((0, 1 / 8, 1 / 2) : ℝ × ℝ × ℝ) ∈ crossingRibbon ∧
      ((0, 1 / 4, 1 / 2) : ℝ × ℝ × ℝ) ∉ crossingRibbon := by
  norm_num [crossingRibbon, abs_le]

/-- Two points of the crossing ribbon over the same point of the `xy`-plane are at the same
height or at opposite heights: each of the two bands projects injectively, and the overstrand
passes above the understrand. -/
theorem crossingRibbon_projection {p q : ℝ × ℝ × ℝ} (hp : p ∈ crossingRibbon)
    (hq : q ∈ crossingRibbon) (hx : p.1 = q.1) : p.2.2 = q.2.2 ∨ p.2.2 = -q.2.2 := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ := hp <;> obtain ⟨-, ⟨-, h'⟩ | ⟨-, h'⟩⟩ := hq <;>
    rw [h, h', hx] <;> simp

/-- The point `(1/2, 0, 0)` lies on the right cap of the `a`-smoothing. -/
theorem mem_aSmoothingRibbon_cap : ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ aSmoothingRibbon := by
  norm_num [aSmoothingRibbon, abs_le]

/-- The point `(7/8, 0, 0)` lies in the notch of the right cap, off the `a`-smoothing. -/
theorem notMem_aSmoothingRibbon_notch :
    ((7 / 8, 0, 0) : ℝ × ℝ × ℝ) ∉ aSmoothingRibbon := by
  norm_num [aSmoothingRibbon, abs_le]

/-- The two caps of the `a`-smoothing are apart: the centre of the cube is on neither, while
`(-1/2, 0, 0)` is on the left cap. -/
theorem aSmoothingRibbon_caps :
    ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ aSmoothingRibbon ∧
      ((-1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ aSmoothingRibbon := by
  norm_num [aSmoothingRibbon, abs_le]

/-- The corner `(3/8, 5/8, 0)` of the right cap is on the `a`-smoothing; `(1/4, 5/8, 0)` and
`(3/8, 3/4, 0)` are beyond it. -/
theorem aSmoothingRibbon_corner :
    ((3 / 8, 5 / 8, 0) : ℝ × ℝ × ℝ) ∈ aSmoothingRibbon ∧
      ((1 / 4, 5 / 8, 0) : ℝ × ℝ × ℝ) ∉ aSmoothingRibbon ∧
        ((3 / 8, 3 / 4, 0) : ℝ × ℝ × ℝ) ∉ aSmoothingRibbon := by
  norm_num [aSmoothingRibbon, abs_le]

/-- The point `(0, 1/2, 0)` lies on the upper band of the `b`-smoothing. -/
theorem mem_bSmoothingRibbon_band : ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ bSmoothingRibbon := by
  norm_num [bSmoothingRibbon, abs_le]

/-- The lower band of the `b`-smoothing passes through `(0, -1/2, 0)`; the centre of the cube
and the point `(0, 1/2, 1/4)` above the upper band are off the ribbon. -/
theorem bSmoothingRibbon_bands :
    ((0, -1 / 2, 0) : ℝ × ℝ × ℝ) ∈ bSmoothingRibbon ∧
      ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ bSmoothingRibbon ∧
        ((0, 1 / 2, 1 / 4) : ℝ × ℝ × ℝ) ∉ bSmoothingRibbon := by
  norm_num [bSmoothingRibbon, abs_le]

/-- The two smoothings differ: the point `(0, 1/2, 0)` of the `b`-smoothing is not on the
`a`-smoothing, and the point `(1/2, 0, 0)` of the `a`-smoothing is not on the `b`-smoothing. -/
theorem aSmoothingRibbon_ne_bSmoothingRibbon :
    ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) ∉ aSmoothingRibbon ∧
      ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∉ bSmoothingRibbon := by
  norm_num [aSmoothingRibbon, bSmoothingRibbon, abs_le]

/-- The crossing ribbon lies in the cube `[-1, 1]³`. -/
theorem crossingRibbon_subset_cube : crossingRibbon ⊆ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rintro ⟨x, y, z⟩ ⟨hx, h⟩
  rw [mem_cube_iff]
  simp only at hx h ⊢
  have hx' := abs_le.1 hx
  have h0 := abs_nonneg x
  rcases h with ⟨hy, hz⟩ | ⟨hy, hz⟩
  all_goals
    have hy' := abs_le.1 hy
    refine ⟨hx, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hz, abs_le]
    constructor <;> linarith

/-- The `a`-smoothing ribbon lies in the cube `[-1, 1]³`. -/
theorem aSmoothingRibbon_subset_cube : aSmoothingRibbon ⊆ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rintro p ⟨hz, _, hx, hy, _⟩
  rw [mem_cube_iff]
  exact ⟨hx, hy.trans (by norm_num), by rw [hz]; norm_num⟩

/-- The `b`-smoothing ribbon lies in the cube `[-1, 1]³`. -/
theorem bSmoothingRibbon_subset_cube : bSmoothingRibbon ⊆ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
  rintro p ⟨hz, hx, hy⟩
  rw [mem_cube_iff]
  refine ⟨hx, ?_, by rw [hz]; norm_num⟩
  rw [abs_le]
  rcases hy with hy | hy <;> rw [abs_le] at hy <;> constructor <;> linarith [hy.1, hy.2]

/-- The crossing ribbon meets the faces `x = ±1` of the cube in the four segments
`|y ∓ 1/2| ≤ 1/8`, `z = 0`, where the strands leave the ball. -/
theorem mem_crossingRibbon_iff_of_abs_eq_one {p : ℝ × ℝ × ℝ} (hx : |p.1| = 1) :
    p ∈ crossingRibbon ↔ p.2.2 = 0 ∧ (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hx ⊢
  show (|x| ≤ 1 ∧ ((|y - x / 2| ≤ 1 / 8 ∧ z = (1 - |x|) / 2) ∨
    (|y + x / 2| ≤ 1 / 8 ∧ z = -((1 - |x|) / 2)))) ↔ _
  rw [hx]
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with rfl | rfl
  · norm_num
    tauto
  · norm_num
    tauto

/-- The `a`-smoothing ribbon meets the faces `x = ±1` of the cube in the same four segments as
the crossing ribbon. -/
theorem mem_aSmoothingRibbon_iff_of_abs_eq_one {p : ℝ × ℝ × ℝ} (hx : |p.1| = 1) :
    p ∈ aSmoothingRibbon ↔
      p.2.2 = 0 ∧ (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hx ⊢
  show (z = 0 ∧ 3 / 8 ≤ |x| ∧ |x| ≤ 1 ∧ |y| ≤ 5 / 8 ∧ ¬(5 / 8 < |x| ∧ |y| < 3 / 8)) ↔ _
  rw [hx]
  norm_num
  intro _
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_abs'.1 h2 with h | h
    · right
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    · left
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
  · rintro (h | h) <;> rw [abs_le] at h <;>
      refine ⟨abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
    · exact le_abs.2 (Or.inl (by linarith [h.1]))
    · exact le_abs.2 (Or.inr (by linarith [h.2]))

/-- The `b`-smoothing ribbon meets the faces `x = ±1` of the cube in the same four segments as
the crossing ribbon. -/
theorem mem_bSmoothingRibbon_iff_of_abs_eq_one {p : ℝ × ℝ × ℝ} (hx : |p.1| = 1) :
    p ∈ bSmoothingRibbon ↔
      p.2.2 = 0 ∧ (|p.2.1 - 1 / 2| ≤ 1 / 8 ∨ |p.2.1 + 1 / 2| ≤ 1 / 8) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hx ⊢
  show (z = 0 ∧ |x| ≤ 1 ∧ (|y - 1 / 2| ≤ 1 / 8 ∨ |y + 1 / 2| ≤ 1 / 8)) ↔ _
  rw [hx]
  norm_num

/-- The two smoothings lie in the plane `z = 0`, so they project injectively to the
`xy`-plane. -/
theorem eq_of_mem_smoothing {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ aSmoothingRibbon ∨ p ∈ bSmoothingRibbon)
    (hq : q ∈ aSmoothingRibbon ∨ q ∈ bSmoothingRibbon) (hx : p.1 = q.1) (hy : p.2.1 = q.2.1) :
    p = q := by
  have hp0 : p.2.2 = 0 := by rcases hp with hp | hp <;> exact hp.1
  have hq0 : q.2.2 = 0 := by rcases hq with hq | hq <;> exact hq.1
  exact Prod.ext hx (Prod.ext hy (hp0.trans hq0.symm))

/-- The crossing ribbon of `Canon.Skein.TameBalls` is the crossing ribbon here, read in the
cube as a subtype. -/
theorem crossingRibbon_eq :
    Canon.Skein.Kauffman.crossingRibbon =
      {p | ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ crossingRibbon} := by
  ext p
  have hx : |(p.1 : ℝ)| ≤ 1 := abs_le.2 p.1.2
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- The `a`-smoothing ribbon of `Canon.Skein.TameBalls` is the `a`-smoothing ribbon here. -/
theorem aSmoothingRibbon_eq :
    Canon.Skein.Kauffman.aSmoothingRibbon =
      {p | ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ aSmoothingRibbon} := by
  ext p
  have hx : |(p.1 : ℝ)| ≤ 1 := abs_le.2 p.1.2
  exact ⟨fun h => ⟨h.1, h.2.1, hx, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- The `b`-smoothing ribbon of `Canon.Skein.TameBalls` is the `b`-smoothing ribbon here. -/
theorem bSmoothingRibbon_eq :
    Canon.Skein.Kauffman.bSmoothingRibbon =
      {p | ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)) ∈ bSmoothingRibbon} := by
  ext p
  have hx : |(p.1 : ℝ)| ≤ 1 := abs_le.2 p.1.2
  exact ⟨fun h => ⟨h.1, hx, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-! ### Oriented 3-manifolds -/

/-- The space `ℝ³` with its identity chart is an oriented 3-manifold. -/
theorem hasGroupoid_model : HasGroupoid (ℝ × ℝ × ℝ) orientedGroupoid :=
  inferInstance

/-- An open subset of an oriented 3-manifold is an oriented 3-manifold. -/
theorem hasGroupoid_opens {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]
    [HasGroupoid M orientedGroupoid] (U : TopologicalSpace.Opens M) :
    HasGroupoid U orientedGroupoid :=
  inferInstance

/-- A local homeomorphism of `ℝ³` is a coordinate change of oriented 3-manifolds exactly when
it has local degree one at every point of its source. -/
theorem mem_orientedGroupoid_iff_forall
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :
    e ∈ orientedGroupoid ↔ ∀ x ∈ e.source, IsOrientationPreservingAt e x :=
  mem_orientedGroupoid_iff e

/-- A linear homeomorphism of `ℝ³` is a coordinate change of oriented 3-manifolds exactly when
its determinant is positive. -/
theorem clm_mem_orientedGroupoid_iff (A : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) :
    A.toHomeomorph.toOpenPartialHomeomorph ∈ orientedGroupoid ↔
      0 < (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det := by
  rw [mem_orientedGroupoid_iff]
  constructor
  · intro h
    exact (ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos_of_normedSpace
      (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) 0).1 (h 0 (mem_univ _))
  · intro h x _
    exact (ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos_of_normedSpace
      (A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) x).2 h

/-- The reflection `z ↦ -z` of `ℝ³` is not a coordinate change of oriented 3-manifolds: an
atlas containing the identity chart of `ℝ³` and its mirror image is not oriented. -/
theorem mirror_notMem_orientedGroupoid :
    mirror.toHomeomorph.toOpenPartialHomeomorph ∉ orientedGroupoid := by
  rw [clm_mem_orientedGroupoid_iff, det_mirror]
  norm_num

/-! ### Oriented balls -/

/-- The identity parametrises an oriented ball of `ℝ³`, the cube itself. -/
theorem isOrientedBall_id' : IsOrientedBall (M := ℝ × ℝ × ℝ) id :=
  isOrientedBall_id

/-- Every point `c` of `ℝ³` is the centre of oriented balls of every size: the cubes
`c + r • [-1, 1]³` with `r > 0`. -/
theorem isOrientedBall_add_smul (c : ℝ × ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    IsOrientedBall (M := ℝ × ℝ × ℝ) fun p => c + r • p := by
  have h := isOrientedBall_add_clm c
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) (by
      have e : ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') :
          (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).det =
          LinearMap.det (r • (LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) := rfl
      rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hr _)
  exact h

/-- The reflection `z ↦ -z` of `ℝ³` restricts to an embedding of the cube, but it does not
parametrise an oriented ball: it reverses the orientation. -/
theorem not_isOrientedBall_mirror' :
    IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict mirror) ∧
      ¬ IsOrientedBall (M := ℝ × ℝ × ℝ) mirror :=
  ⟨isEmbedding_domRestrict_homeomorph mirror.toHomeomorph, not_isOrientedBall_mirror⟩

/-- A constant map does not parametrise an oriented ball. -/
theorem not_isOrientedBall_const (c : ℝ × ℝ × ℝ) :
    ¬ IsOrientedBall (M := ℝ × ℝ × ℝ) fun _ => c := by
  intro h
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by rw [mem_cube_iff]; norm_num
  have h1 : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 := by rw [mem_cube_iff]; norm_num
  have := h.1.injective (a₁ := ⟨0, h0⟩) (a₂ := ⟨(1, 0, 0), h1⟩) rfl
  simp [Subtype.ext_iff, Prod.ext_iff] at this

/-- In an oriented 3-manifold the orientation of a ball may be tested in the preferred charts:
the charts around a point all give the same answer. -/
theorem isOrientedBall_iff_chartAt' {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] [HasGroupoid M orientedGroupoid] {φ : ℝ × ℝ × ℝ → M} :
    IsOrientedBall φ ↔ IsEmbedding ((Icc (-1 : ℝ × ℝ × ℝ) 1).domRestrict φ) ∧
      ∀ p ∈ interior (Icc (-1 : ℝ × ℝ × ℝ) 1),
        IsOrientationPreservingAt (chartAt (ℝ × ℝ × ℝ) (φ p) ∘ φ) p :=
  isOrientedBall_iff_chartAt

/-- The ball of an oriented ball is compact, and its parametrisation is injective on the
cube. -/
theorem isCompact_image_of_isOrientedBall {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] {φ : ℝ × ℝ × ℝ → M} (h : IsOrientedBall φ) :
    IsCompact (φ '' Icc (-1 : ℝ × ℝ × ℝ) 1) ∧ InjOn φ (Icc (-1 : ℝ × ℝ × ℝ) 1) :=
  ⟨isCompact_Icc.image_of_continuousOn (continuousOn_iff_continuous_domRestrict.2 h.1.continuous),
    fun p hp q hq hpq => congrArg Subtype.val (h.1.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq)⟩

/-! ### Triples in a ball -/

/-- The honest crossing link and its two smoothings are a crossing and its two smoothings in
the cube of `ℝ³`. -/
theorem isTripleAt_honest' : IsTripleAt (M := ℝ × ℝ × ℝ) id LxFull La Lb :=
  isTripleAt_honest

/-- In the ball of a triple, the three framed links are the images of the three pictures. -/
theorem ribbon_inter_image_of_isTripleAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] {φ : ℝ × ℝ × ℝ → M} {K K₀ Kinf : FramedLink M ∅}
    (h : IsTripleAt φ K K₀ Kinf) :
    K.ribbon ∩ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 = φ '' crossingRibbon ∧
      K₀.ribbon ∩ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 = φ '' aSmoothingRibbon ∧
      Kinf.ribbon ∩ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 = φ '' bSmoothingRibbon := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := h
  have key : ∀ S : Set M, S ∩ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 =
      φ '' (Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ φ ⁻¹' S) := fun S => by
    rw [inter_comm, image_inter_preimage]
  exact ⟨by rw [key, h1], by rw [key, h2], by rw [key, h3]⟩

/-- The two smoothings of a triple coincide outside the ball. -/
theorem ribbon_diff_eq_of_isTripleAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] {φ : ℝ × ℝ × ℝ → M} {K K₀ Kinf : FramedLink M ∅}
    (h : IsTripleAt φ K K₀ Kinf) :
    K₀.ribbon \ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 = Kinf.ribbon \ φ '' Icc (-1 : ℝ × ℝ × ℝ) 1 :=
  h.2.1.symm.trans h.2.2.1

/-- The two smoothings may not be exchanged: the honest crossing link with its `b`-smoothing in
the place of the `a`-smoothing, and conversely, is not a triple in the cube. -/
theorem not_isTripleAt_swap : ¬ IsTripleAt (M := ℝ × ℝ × ℝ) id LxFull Lb La := by
  rintro ⟨-, -, -, -, h, -⟩
  have h1 : ((0, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ Lb.ribbon := by
    rw [cube_inter_ribbon_Lb]
    norm_num
  rw [preimage_id] at h
  rw [h] at h1
  exact aSmoothingRibbon_ne_bSmoothingRibbon.1 h1

/-- The crossing may not be replaced by its mirror image: the mirror image of the honest
crossing link, with the two honest smoothings, is not a triple in the cube. -/
theorem not_isTripleAt_mirror_crossing :
    ¬ IsTripleAt (M := ℝ × ℝ × ℝ) id (LxFull.image mirror.toHomeomorph) La Lb := by
  rintro ⟨-, -, -, h, -, -⟩
  rw [preimage_id, FramedLink.ribbon_image] at h
  have h1 : ((1 / 2, 1 / 4, 1 / 4) : ℝ × ℝ × ℝ) ∈
      Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ mirror.toHomeomorph '' LxFull.ribbon := by
    rw [h]
    exact mem_crossingRibbon_over
  obtain ⟨h2, q, hq, hq'⟩ := h1
  have hq2 : q = ((1 / 2, 1 / 4, -(1 / 4)) : ℝ × ℝ × ℝ) := by
    have := congrArg mirror hq'
    rw [show mirror.toHomeomorph q = mirror q from rfl, mirror_mirror] at this
    rw [this, mirror_apply]
  have h3 : q ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 ∩ LxFull.ribbon := by
    refine ⟨?_, hq⟩
    rw [hq2, mem_cube_iff]
    norm_num [abs_le]
  rw [cube_inter_ribbon_LxFull, hq2] at h3
  norm_num [abs_le] at h3

/-- The ball must be oriented: the mirror images of the three honest links coincide outside the
mirror image of the cube and are the three pictures in it, read through the reflection, but
the reflection reverses the orientation and they are not a triple in this ball. -/
theorem not_isTripleAt_mirror :
    ¬ IsTripleAt (M := ℝ × ℝ × ℝ) mirror (LxFull.image mirror.toHomeomorph)
      (La.image mirror.toHomeomorph) (Lb.image mirror.toHomeomorph) :=
  fun h => not_isOrientedBall_mirror h.1

/-- The links must coincide outside the ball: the image of the honest `b`-smoothing under a
shear which fixes the cube is the `b`-smoothing picture in the cube, but differs from the
honest crossing link above the cube, and is not its `b`-smoothing in the cube. -/
theorem not_isTripleAt_shear :
    ¬ IsTripleAt (M := ℝ × ℝ × ℝ) id LxFull La (Lb.image shear) := by
  rintro ⟨-, -, h, -, -, -⟩
  rw [image_id, FramedLink.ribbon_image, ribbon_diff_cube_eq.2] at h
  have h0 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1 : shear ((0, 3 / 8, 1 + √2) : ℝ × ℝ × ℝ) ∈
      shear '' Lb.ribbon \ Icc (-1 : ℝ × ℝ × ℝ) 1 := by
    refine ⟨⟨_, mem_ribbon_Lb_above.1, rfl⟩, ?_⟩
    rw [shear_apply, mem_cube_iff]
    rintro ⟨-, -, hz⟩
    linarith [(abs_le.1 hz).2]
  rw [← h] at h1
  have h2 := (abs_le.1 (abs_le_of_mem_ribbon_diff_cube h1)).2
  rw [shear_apply] at h2
  dsimp only at h2
  linarith [le_max_right (0 : ℝ) (1 + √2 - 1)]

/-- The strands of a triple run lengthwise through the ball: each of the four ends of the crossing
at the wall of the ball is the whole cross-section `{z} × [0, 1]` of an annulus `S¹ × [0, 1]` of
the crossing link. -/
theorem exists_crossSection_of_isTripleAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] {φ : ℝ × ℝ × ℝ → M} {K K₀ Kinf : FramedLink M ∅}
    (h : IsTripleAt φ K K₀ Kinf) {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 / 2 ∨ y = -1 / 2) :
    ∃ (i : Fin K.n) (z : Circle), range (fun t => K.toFun (i, z, t)) =
      (fun s => φ (x, y + s, 0)) '' Icc (-1 / 8) (1 / 8) := by
  obtain ⟨-, -, -, -, -, -, β, hβ, ⟨i, j, a, ℓ, a', ℓ', -, -, -, -, -, -, ⟨-, h1⟩, -, h2⟩, -⟩ := h
  have hfib : ∀ (i : Fin K.n) (θ : ℝ), K.toFun '' arcFibre i θ =
      range fun t => K.toFun (i, Circle.exp θ, t) := fun i θ => by
    ext m
    constructor
    · rintro ⟨⟨i', z, t⟩, ⟨h, h'⟩, rfl⟩
      obtain rfl : i' = i := h
      obtain rfl : z = Circle.exp θ := h'
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
  have hseg : β '' Canon.Skein.Kauffman.endSeg x y =
      (fun s => φ (x, y + s, 0)) '' Icc (-1 / 8) (1 / 8) := by
    ext m
    constructor
    · rintro ⟨p, ⟨h3, h4, h5⟩, rfl⟩
      obtain ⟨h6, h7⟩ := abs_le.1 h4
      refine ⟨(p.2.1 : ℝ) - y, ⟨by linarith, h7⟩, ?_⟩
      rw [hβ, h3, h5]
      simp only [add_sub_cancel]
    · rintro ⟨s, ⟨h3, h4⟩, rfl⟩
      have hx' : x ∈ Icc (-1 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
      have hy' : y + s ∈ Icc (-1 : ℝ) 1 := by
        rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      exact ⟨(⟨x, hx'⟩, ⟨y + s, hy'⟩, ⟨0, by norm_num⟩),
        ⟨rfl, abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩, rfl⟩, hβ _⟩
  have key : ∀ {i : Fin K.n} {θ θ' : ℝ} {E E' : Set StandardBall},
      K.toFun '' arcFibre i θ = β '' E ∧ K.toFun '' arcFibre i θ' = β '' E' ∨
        K.toFun '' arcFibre i θ = β '' E' ∧ K.toFun '' arcFibre i θ' = β '' E →
      (∃ z : Circle, range (fun t => K.toFun (i, z, t)) = β '' E) ∧
        ∃ z : Circle, range (fun t => K.toFun (i, z, t)) = β '' E' := by
    rintro i θ θ' E E' (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨⟨_, (hfib i θ).symm.trans h⟩, _, (hfib i θ').symm.trans h'⟩
    · exact ⟨⟨_, (hfib i θ').symm.trans h'⟩, _, (hfib i θ).symm.trans h⟩
  rw [← hseg]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨i, (key h1).2⟩
  · exact ⟨j, (key h2).2⟩
  · exact ⟨j, (key h2).1⟩
  · exact ⟨i, (key h1).1⟩

/-- A flap is not a strand.  The three framed links of `ComplementaryLemmas.SkeinFlap` coincide outside
the cube, and as subsets they are the three pictures in it, but the upper strip of the crossing is
a flap at the side of an annulus, which enters the cube and stops at its wall: the links are not a
crossing and its two smoothings. -/
theorem not_isTripleAt_flap :
    ¬ IsTripleAt (M := ℝ × ℝ × ℝ) id ComplementaryLemmas.SkeinFlap.crossing
      ComplementaryLemmas.SkeinFlap.aSmoothing ComplementaryLemmas.SkeinFlap.bSmoothing := by
  rintro ⟨-, -, -, -, -, -, β', hβ', h⟩
  obtain rfl : β' = β := ContinuousMap.ext hβ'
  exact ComplementaryLemmas.SkeinFlap.not_isFibredTriple _ _ h

/-! ### The relation -/

/-- The honest crossing link, a knot, is Kauffman skein related in `ℝ³` to its `a`-smoothing,
a knot, and its `b`-smoothing, a link with two components. -/
theorem isSkeinRelated_honest' :
    IsSkeinRelated (M := ℝ × ℝ × ℝ) LxFull La Lb ∧ LxFull.n = 1 ∧ La.n = 1 ∧ Lb.n = 2 :=
  ⟨isSkeinRelated_honest, rfl, rfl, rfl⟩

/-- The translates of the honest triple are Kauffman skein related: the ball is any translate of
the cube. -/
theorem isSkeinRelated_translate (c : ℝ × ℝ × ℝ) :
    IsSkeinRelated (M := ℝ × ℝ × ℝ) (LxFull.image (Homeomorph.addLeft c))
      (La.image (Homeomorph.addLeft c)) (Lb.image (Homeomorph.addLeft c)) :=
  isSkeinRelated_honest.image _ fun p => isOrientationPreservingAt_add_left c p

/-- A homeomorphism of `ℝ³` of local degree one at every point carries Kauffman skein related
framed links to Kauffman skein related framed links. -/
theorem isSkeinRelated_image {L L₀ Linf : FramedLink (ℝ × ℝ × ℝ) ∅}
    (h : IsSkeinRelated L L₀ Linf) (f : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ))
    (hf : ∀ p, IsOrientationPreservingAt f p) :
    IsSkeinRelated (L.image f) (L₀.image f) (Linf.image f) :=
  h.image f hf

/-- The relation is a relation between isotopy classes: Kauffman skein related framed links
remain so when each of them is replaced by an isotopic framed link. -/
theorem isSkeinRelated_of_isotopic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] [HasGroupoid M orientedGroupoid]
    {L L₀ Linf L' L₀' Linf' : FramedLink M ∅} (h : IsSkeinRelated L L₀ Linf)
    (hL : L.Isotopic L') (hL₀ : L₀.Isotopic L₀') (hLinf : Linf.Isotopic Linf') :
    IsSkeinRelated L' L₀' Linf' :=
  h.of_isotopic hL hL₀ hLinf

/-- Three framed links which are a crossing and its two smoothings in an oriented ball are
Kauffman skein related. -/
theorem isSkeinRelated_of_isTripleAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] [HasGroupoid M orientedGroupoid] {φ : ℝ × ℝ × ℝ → M}
    {K K₀ Kinf : FramedLink M ∅} (h : IsTripleAt φ K K₀ Kinf) : IsSkeinRelated K K₀ Kinf :=
  ⟨K, K₀, Kinf, AmbientIsotopic.refl _, AmbientIsotopic.refl _, AmbientIsotopic.refl _, φ, h⟩

/-- Kauffman skein related framed links are not empty: each of them meets the ball. -/
theorem nonempty_of_isSkeinRelated {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ℝ × ℝ × ℝ) M] [HasGroupoid M orientedGroupoid] {L L₀ Linf : FramedLink M ∅}
    (h : IsSkeinRelated L L₀ Linf) :
    L.ribbon.Nonempty ∧ L₀.ribbon.Nonempty ∧ Linf.ribbon.Nonempty :=
  h.nonempty

/-- The empty framed link is not Kauffman skein related to the two honest smoothings, nor is
it a smoothing of the honest crossing link. -/
theorem exists_not_isSkeinRelated :
    ∃ E : FramedLink (ℝ × ℝ × ℝ) ∅, E.n = 0 ∧ ¬ IsSkeinRelated E La Lb ∧
      ¬ IsSkeinRelated LxFull E Lb ∧ ¬ IsSkeinRelated LxFull La E := by
  obtain ⟨E, hn, hE⟩ := FramedLink.exists_ribbon_eq_empty (ℝ × ℝ × ℝ)
  refine ⟨E, hn, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (hE ▸ h.nonempty.1).ne_empty rfl
  · exact (hE ▸ h.nonempty.2.1).ne_empty rfl
  · exact (hE ▸ h.nonempty.2.2).ne_empty rfl

/-- The relation extends the one of smooth framed links: framed links with the annuli of a smooth
skein triple in an oriented 3-manifold are Kauffman skein related. -/
theorem isSkeinRelated_of_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M] [HasGroupoid M orientedGroupoid]
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M}
    (ho : ∀ x : M, o.PreservesAt (Manifold.Orientation.euclidean 3)
      (SharedLemmasB.SkeinPictures.coords ∘ chartAt (ℝ × ℝ × ℝ) x) x)
    {L L₀ Linf : _root_.Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) M}
    (h : _root_.Skein.IsSkeinTriple o L L₀ Linf) {K K₀ Kinf : FramedLink M ∅} (hK : K.ribbon = L)
    (hK₀ : K₀.ribbon = L₀) (hKinf : Kinf.ribbon = Linf) : IsSkeinRelated K K₀ Kinf :=
  ComplementaryLemmas.isSkeinRelated_of_isSkeinTriple ho h hK hK₀ hKinf

/-! ### Open subsets of `ℝ³`: the interior of a thickened plane -/

/-- The honest crossing link and its two smoothings are Kauffman skein related in the open slab
`ℝ × (-2, 2) × ℝ`, the interior of the thickened plane `ℝ × [-2, 2] × ℝ` with the charts that it
inherits from `ℝ³`.  The slab is not all of `ℝ³`, and the ribbons of the three links in the slab
are their ribbons in `ℝ³`. -/
theorem isSkeinRelated_honest_slab' :
    IsSkeinRelated (M := slab) (LxFull.toOpens slab ribbon_subset_slab.1)
        (La.toOpens slab ribbon_subset_slab.2.1) (Lb.toOpens slab ribbon_subset_slab.2.2) ∧
      ((0, 3, 0) : ℝ × ℝ × ℝ) ∉ slab ∧
      (LxFull.toOpens slab ribbon_subset_slab.1).ribbon = Subtype.val ⁻¹' LxFull.ribbon ∧
      (La.toOpens slab ribbon_subset_slab.2.1).ribbon = Subtype.val ⁻¹' La.ribbon ∧
      (Lb.toOpens slab ribbon_subset_slab.2.2).ribbon = Subtype.val ⁻¹' Lb.ribbon :=
  ⟨isSkeinRelated_honest_slab, by norm_num [mem_slab_iff], FramedLink.ribbon_toOpens _ _ _,
    FramedLink.ribbon_toOpens _ _ _, FramedLink.ribbon_toOpens _ _ _⟩

/-- The relation is local: a crossing and its two smoothings in a ball of `ℝ³` are Kauffman
skein related in every open subset of `ℝ³` which contains the ball and the three links, such as
the interior of a 3-manifold with boundary embedded in `ℝ³`. -/
theorem isSkeinRelated_toOpens {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K K₀ Kinf : FramedLink (ℝ × ℝ × ℝ) ∅}
    (h : IsTripleAt φ K K₀ Kinf) (U : TopologicalSpace.Opens (ℝ × ℝ × ℝ))
    (hφ : φ '' Icc (-1) 1 ⊆ U) (hK : K.ribbon ⊆ U) (hK₀ : K₀.ribbon ⊆ U)
    (hKinf : Kinf.ribbon ⊆ U) :
    IsSkeinRelated (M := U) (K.toOpens U hK) (K₀.toOpens U hK₀) (Kinf.toOpens U hKinf) :=
  toOpens_of_isTripleAt h U hφ hK hK₀ hKinf

/-- In an open subset of `ℝ³` the ball of a triple is the ball in `ℝ³`: the parametrisation of
the ball in the open subset has the values of the given one on the cube. -/
theorem exists_isTripleAt_toOpens {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {K K₀ Kinf : FramedLink (ℝ × ℝ × ℝ) ∅} (h : IsTripleAt φ K K₀ Kinf)
    (U : TopologicalSpace.Opens (ℝ × ℝ × ℝ)) (hφ : φ '' Icc (-1) 1 ⊆ U) (hK : K.ribbon ⊆ U)
    (hK₀ : K₀.ribbon ⊆ U) (hKinf : Kinf.ribbon ⊆ U) :
    ∃ φ' : ℝ × ℝ × ℝ → U, (∀ p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, (φ' p : ℝ × ℝ × ℝ) = φ p) ∧
      IsTripleAt φ' (K.toOpens U hK) (K₀.toOpens U hK₀) (Kinf.toOpens U hKinf) :=
  h.exists_toOpens U hφ hK hK₀ hKinf

end KauffmanSkein.Sanity
