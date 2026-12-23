import Canon.Lemmas.MarkedSurface.HalfPlanePolygon
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity
import Canon.Skein.PPolygon

/-!
# Tests for `Skein.PointedSurface.IsPPolygon`

* Properties: a `P`-`n`-gon is injective on the interior of the polygon and its differential is
  injective there, it sends the vertices to marked points and the other points of the edges off
  the marked points; there is no `P`-`n`-gon for `n < 3` and none in a surface without marked
  points; the condition depends only on the values of the map on the polygon and only on the set
  of marked points.
* Examples in the closed half-plane: the image of the regular `n`-gon under
  `x + i y ↦ (exp x, y)`, for every `n ≥ 3`, the marked points being the images of the vertices,
  with or without the image of the centre.
* Non-examples: a constant map; the image of the segment run there and back, with two sides; the
  image of the triangle when no point is marked; the triangle folded by `z ↦ z²`, whose edges
  are sent to `P`-arcs; the triangle under `z ↦ |z|² z`, a smooth injective map which sends the
  edges to `P`-arcs and whose differential vanishes at the centre.
-/

namespace Skein.PointedSurface.PPolygonSanity

open Manifold Set
open scoped Manifold ContDiff

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {S : PointedSurface F} {n : ℕ} {γ : ℂ → F}

/-- A `P`-`n`-gon is injective on the interior of the polygon. -/
theorem injOn_interior_of_isPPolygon (h : S.IsPPolygon n γ) :
    InjOn γ (interior (regularPolygon n)) := by
  obtain ⟨g, -, hg⟩ := h.2.2.1
  exact hg.injOn

/-- A `P`-`n`-gon is an immersion of the interior of the polygon: its differential at every
interior point is injective. -/
theorem injective_mfderiv_of_isPPolygon (h : S.IsPPolygon n γ) {z : ℂ}
    (hz : z ∈ interior (regularPolygon n)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) γ z) := by
  obtain ⟨g, hg, hl⟩ := h.2.2.1
  have hU : IsOpen (interior (regularPolygon n)) := isOpen_interior
  have hγ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) γ z :=
    ((h.2.1 z (interior_subset hz)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz)).mdifferentiableAt (by simp)
  have hgz : MDifferentiableWithinAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g (γ '' interior (regularPolygon n)) (γ z) :=
    (hg (γ z) (mem_image_of_mem γ hz)).mdifferentiableWithinAt (by simp)
  have h1 := hgz.hasMFDerivWithinAt.comp z hγ.hasMFDerivAt.hasMFDerivWithinAt
    (s := interior (regularPolygon n)) (fun w hw => mem_image_of_mem γ hw)
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) (interior (regularPolygon n)) z
      ((mfderivWithin (𝓡∂ 2) 𝓘(ℝ, ℂ) g (γ '' interior (regularPolygon n)) (γ z)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) γ z)) :=
    h1.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun w hw => (hl hw).symm)
      (hl hz).symm
  have h3 := (hU.uniqueMDiffWithinAt (I := 𝓘(ℝ, ℂ)) hz).eq h2 (hasMFDerivWithinAt_id _ z)
  intro a b hab
  have h4 : mfderivWithin (𝓡∂ 2) 𝓘(ℝ, ℂ) g (γ '' interior (regularPolygon n)) (γ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) γ z a) = a := DFunLike.congr_fun h3 a
  have h5 : mfderivWithin (𝓡∂ 2) 𝓘(ℝ, ℂ) g (γ '' interior (regularPolygon n)) (γ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) γ z b) = b := DFunLike.congr_fun h3 b
  rw [hab] at h4
  exact h4.symm.trans h5

/-- A `P`-`n`-gon sends the vertices of the polygon to marked points. -/
theorem vertex_mem_marked_of_isPPolygon (h : S.IsPPolygon n γ) (k : Fin n) :
    γ (regularPolygonVertex n k) ∈ S.marked := by
  have h1 : γ (regularPolygonEdge n k ⊥) ∈ S.marked :=
    (h.2.2.2 k).2.2.2.2.2 ⊥ (by rw [boundary_Icc]; exact mem_insert _ _)
  rwa [regularPolygonEdge_bot] at h1

/-- A `P`-`n`-gon sends no point of an edge other than its two ends to a marked point. -/
theorem edge_notMem_marked_of_isPPolygon (h : S.IsPPolygon n γ) (k : Fin n)
    {t : Icc (0 : ℝ) 1} (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    γ (regularPolygonEdge n k t) ∉ S.marked :=
  (h.2.2.2 k).2.2.2.2.1 t ((mem_interior_Icc_iff t).2 ⟨h0, h1⟩)

/-- There are no `P`-`n`-gons for `n < 3`: no monogons and no digons. -/
theorem not_isPPolygon_of_lt_three (S : PointedSurface F) (hn : n < 3) (γ : ℂ → F) :
    ¬ S.IsPPolygon n γ := fun h => absurd h.1 (by omega)

/-- In a surface without marked points there is no `P`-`n`-gon. -/
theorem not_isPPolygon_of_marked_eq_empty (hS : S.marked = ∅) : ¬ S.IsPPolygon n γ := fun h => by
  have h1 := vertex_mem_marked_of_isPPolygon h ⟨0, by have := h.1; omega⟩
  rw [hS] at h1
  exact Finset.notMem_empty _ h1

/-- Being a `P`-`n`-gon depends only on the values of the map on the polygon. -/
theorem isPPolygon_congr {γ' : ℂ → F} (hγ : EqOn γ γ' (regularPolygon n)) :
    S.IsPPolygon n γ ↔ S.IsPPolygon n γ' := by
  have key : ∀ {γ γ' : ℂ → F}, EqOn γ γ' (regularPolygon n) → S.IsPPolygon n γ →
      S.IsPPolygon n γ' := by
    intro γ γ' hγ h
    have hint : EqOn γ γ' (interior (regularPolygon n)) := hγ.mono interior_subset
    refine ⟨h.1, h.2.1.congr fun z hz => (hγ hz).symm, ?_, fun k => ?_⟩
    · obtain ⟨g, hg, hl⟩ := h.2.2.1
      refine ⟨g, ?_, fun z hz => ?_⟩
      · rwa [← hint.image_eq]
      · rw [← hint hz]
        exact hl hz
    · have h1 : (fun t => γ' (regularPolygonEdge n k t)) =
          fun t => γ (regularPolygonEdge n k t) :=
        funext fun t => (hγ (regularPolygonEdge_mem k.isLt t)).symm
      rw [h1]
      exact h.2.2.2 k
  exact ⟨key hγ, key hγ.symm⟩

/-- Being a `P`-`n`-gon depends on the generalized marked surface only through its set of marked
points, and not on the orientation. -/
theorem isPPolygon_iff_of_marked_eq {S' : PointedSurface F} (h : S.marked = S'.marked) :
    S.IsPPolygon n γ ↔ S'.IsPPolygon n γ := by
  unfold IsPPolygon
  simp only [PLinkSanity.isPLink_iff_of_marked_eq h]

/-- A constant map is not a `P`-`n`-gon. -/
theorem not_isPPolygon_const (S : PointedSurface F) (n : ℕ) (q : F) :
    ¬ S.IsPPolygon n fun _ => q := fun h =>
  PLinkSanity.not_isPLink_const S q (h.2.2.2 ⟨0, by have := h.1; omega⟩)

end Properties

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example.** For every `n ≥ 3` the image of the regular `n`-gon under the map
`x + i y ↦ (exp x, y)` is a `P`-`n`-gon of the closed half-plane whose marked points are the
images of the vertices: an ideal triangle, an ideal square, and so on. -/
theorem isPPolygon_expPlane {n : ℕ} (hn : 3 ≤ n) :
    (halfPlane (finite_polygonMarks n)).IsPPolygon n expPlane :=
  ⟨hn, contMDiff_expPlane.contMDiffOn,
    ⟨logPlane, contMDiffOn_logPlane.mono (by rintro _ ⟨z, -, rfl⟩; exact val_expPlane_zero_pos z),
      fun z _ => logPlane_expPlane z⟩,
    fun k => isPLink_expPlane_regularPolygonEdge (by omega) k.isLt⟩

/-- The ideal triangle and the ideal square of the half-plane. -/
theorem isPPolygon_expPlane_three_four :
    (halfPlane (finite_polygonMarks 3)).IsPPolygon 3 expPlane ∧
      (halfPlane (finite_polygonMarks 4)).IsPPolygon 4 expPlane :=
  ⟨isPPolygon_expPlane le_rfl, isPPolygon_expPlane (by norm_num)⟩

/-- **Example.** The image of the regular `n`-gon is still a `P`-`n`-gon when the image of the
centre of the polygon is marked as well: the image of the interior of the polygon may contain
marked points, the edges may not. -/
theorem isPPolygon_expPlane_insert_zero {n : ℕ} (hn : 3 ≤ n) :
    (halfPlane ((finite_polygonMarks n).insert (expPlane 0))).IsPPolygon n expPlane :=
  ⟨hn, contMDiff_expPlane.contMDiffOn,
    ⟨logPlane, contMDiffOn_logPlane.mono (by rintro _ ⟨z, -, rfl⟩; exact val_expPlane_zero_pos z),
      fun z _ => logPlane_expPlane z⟩,
    fun k => isPLink_expPlane_regularPolygonEdge_insert hn k.isLt⟩

/-- The ideal square of the half-plane with the image of its centre marked: its edges are the
four sides of the square, which avoid the centre, and not the diagonals. -/
theorem isPPolygon_expPlane_insert_zero_four :
    (halfPlane ((finite_polygonMarks 4).insert (expPlane 0))).IsPPolygon 4 expPlane :=
  isPPolygon_expPlane_insert_zero (by norm_num)

/-- **Non-example.** The map `z ↦ (exp (re z²), im z²)` folds the regular triangle onto itself:
it sends each edge to a `P`-arc, but it takes the same value at the interior points `1/8` and
`-1/8`, and it is not a `P`-`3`-gon. -/
theorem not_isPPolygon_expPlane_sq :
    ¬ (halfPlane (finite_polygonMarks 3)).IsPPolygon 3 fun z => expPlane (z ^ 2) := fun h => by
  have h1 := injOn_interior_of_isPPolygon h eighth_mem_interior_regularPolygon_three.1
    eighth_mem_interior_regularPolygon_three.2 (by norm_num)
  norm_num at h1

/-- The map `z ↦ (exp (re w), im w)` with `w = |z|² z` is smooth and injective on the plane, and
it sends each edge of the regular triangle to a `P`-arc of the half-plane whose marked points
are the images of the vertices. -/
theorem expPlane_normSq_smul_smooth_injective :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z : ℂ => expPlane ((‖z‖ ^ 2) • z)) ∧
      Function.Injective (fun z : ℂ => expPlane ((‖z‖ ^ 2) • z)) ∧
      ∀ k : Fin 3, (halfPlane (finite_polygonMarks 3)).IsPLink (𝓡∂ 1) fun t =>
        expPlane ((‖regularPolygonEdge 3 k t‖ ^ 2) • regularPolygonEdge 3 k t) :=
  ⟨contMDiff_expPlane.comp contDiff_normSq_smul.contMDiff,
    injective_expPlane.comp injective_normSq_smul,
    fun k => isPLink_expPlane_normSq_smul_regularPolygonEdge le_rfl k.isLt⟩

/-- **Non-example.** The map `z ↦ (exp (re w), im w)` with `w = |z|² z`, which is smooth and
injective and sends the edges of the regular triangle to `P`-arcs, is not a `P`-`3`-gon: its
differential vanishes at the centre of the triangle, so that it is not a diffeomorphism from the
interior of the triangle onto its image. -/
theorem not_isPPolygon_expPlane_normSq_smul :
    ¬ (halfPlane (finite_polygonMarks 3)).IsPPolygon 3 fun z => expPlane ((‖z‖ ^ 2) • z) :=
  fun h => by
    have h1 := injective_mfderiv_of_isPPolygon h zero_mem_interior_regularPolygon_three
    rw [mfderiv_expPlane_normSq_smul_zero] at h1
    exact one_ne_zero (α := ℂ) (h1 (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) rfl)

/-- **Non-example.** The image of the segment from `1` to `-1`, run there and back, is not a
`P`-`2`-gon, although its two edges are `P`-arcs. -/
theorem not_isPPolygon_expPlane_two :
    ¬ (halfPlane (finite_polygonMarks 2)).IsPPolygon 2 expPlane :=
  not_isPPolygon_of_lt_three _ (by norm_num) _

/-- **Non-example.** The image of the regular triangle is not a `P`-`3`-gon of the half-plane
without marked points: the vertices are not sent to marked points. -/
theorem not_isPPolygon_expPlane_of_empty :
    ¬ (halfPlane (B := ∅) finite_empty).IsPPolygon 3 expPlane :=
  not_isPPolygon_of_marked_eq_empty (Finset.coe_injective (by
    rw [coe_marked_halfPlane]
    simp))

end HalfPlane

end Skein.PointedSurface.PPolygonSanity
