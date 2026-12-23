import Canon.TopManifold.SliceKnot
import Canon.TopManifold.SliceDisc.Sanity
import Canon.Lemmas.TopManifold.SliceDiscBasic
import Canon.FoxMilnor.Witnesses.Trefoil

/-!
# Tests for topologically slice knots in the `3`-sphere

* The link with the notion for arbitrary `4`-manifolds: `K` is topologically slice exactly when
  its image in the closed unit ball is `TopManifold.IsTopologicallySlice` there.
* The notion in terms of a map: `K` is topologically slice exactly when some embedding of the
  closed unit disc in the closed unit ball of `ℝ⁴` has a proper `2`-dimensional submanifold as
  its image and carries the unit circle onto `K`; such a disc meets the unit sphere in `K` only,
  and every point of it off `K` has a neighbourhood that, with its part in the disc, is the pair
  `(ℝ⁴, ℝ² × 0)`.
* Examples: the great circle `x₂ = x₃ = 0`; a knotted circle, the trefoil arc doubled by its
  mirror image; every knot with a smooth slice disc.
* Non-examples: the empty set, a point, the union of the two great circles `x₂ = x₃ = 0` and
  `x₀ = x₁ = 0`, a link of two components, and a knot: the trefoil, the torus knot `T(2, 3)`,
  whose determinant `3` is not a square.
* Properties: a topologically slice subset is the image of a locally flat knot in the sphere,
  and it is compact and connected.
-/

namespace TopManifold

open Set Metric Topology

open scoped Manifold

/-- The image in the closed unit ball of a subset of the unit sphere. -/
theorem image_inclusion_eq (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    inclusion (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := 1)) '' K =
      ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, hqp⟩
    exact ⟨q, hq, Subtype.ext hqp⟩

/-! ### The notion for arbitrary `4`-manifolds, and the notion in terms of a map -/

/-- The two notions agree: a subset `K` of the sphere is topologically slice exactly when its
image under the inclusion of the sphere in the closed ball is topologically slice there, in the
sense of `TopManifold.IsTopologicallySlice` for subsets of a `4`-manifold. -/
theorem isTopologicallySliceKnot_iff_image (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTopologicallySliceKnot K ↔ IsTopologicallySlice
      (inclusion (sphere_subset_closedBall (x := (0 : EuclideanSpace ℝ (Fin 4))) (ε := 1)) '' K) := by
  rw [image_inclusion_eq]
  exact Iff.rfl

/-- A subset `K` of the sphere is topologically slice exactly when there is a map `ι` from the
closed unit disc to the closed unit ball of `ℝ⁴` that is a homeomorphism onto its image, whose
image is a proper `2`-dimensional submanifold of the ball, and that carries the unit circle onto
`K`. -/
theorem isTopologicallySliceKnot_iff_exists_embedding
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsTopologicallySliceKnot K ↔
      ∃ ι : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        IsEmbedding ι ∧ IsProperSubmanifold 4 2 (range ι) ∧
          ι '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
            ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
              Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  constructor
  · rintro ⟨D, hD, h, hK⟩
    have hr : range (fun p => ((h p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) = D := by
      rw [show (fun p => ((h p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Subtype.val ∘ h from rfl, range_comp, h.surjective.range_eq, image_univ,
        Subtype.range_coe]
    refine ⟨fun p => (h p : D), IsEmbedding.subtypeVal.comp h.isEmbedding, ?_, hK⟩
    rw [hr]
    exact hD
  · rintro ⟨ι, hι, hD, hK⟩
    exact ⟨range ι, hD, hι.toHomeomorph, hK⟩

/-- A disc that shows `K` to be topologically slice meets the unit sphere exactly in `K`, and is
locally flat at the points off `K`: each has an open neighbourhood `U` in the ball with a
homeomorphism to `ℝ⁴` under which the disc corresponds to the plane of the first two
coordinates. -/
theorem exists_disc_of_isTopologicallySliceKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySliceKnot K) :
    ∃ ι : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding ι ∧
        ι '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
          ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        range ι ∩ {x | ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1} =
          ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        ∀ x ∈ range ι, (¬ ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = x) →
          ∃ (U : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hxU : x ∈ U), IsOpen U ∧
            ∃ e : U ≃ₜ EuclideanSpace ℝ (Fin 4), e ⟨x, hxU⟩ = 0 ∧
              ∀ y : U, (y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range ι ↔
                ∀ i : Fin 4, 2 ≤ (i : ℕ) → e y i = 0 := by
  obtain ⟨ι, hι, hD, hK⟩ := (isTopologicallySliceKnot_iff_exists_embedding K).1 h
  have hs : IsSliceDisc (range ι) ({p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨hD, hι.toHomeomorph, hK⟩
  exact ⟨ι, hι, hK, hs.boundary_eq_inter_sphere.symm,
    fun x hx hxK => hs.exists_homeomorph_euclideanSpace hx hxK⟩

/-! ### Examples -/

/-- The great circle `x₂ = x₃ = 0` of the unit sphere of `ℝ⁴`, the standard unknot, is
topologically slice: it bounds the flat disc `x₂ = x₃ = 0`. -/
theorem isTopologicallySliceKnot_greatCircle :
    IsTopologicallySliceKnot {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0} :=
  isTopologicallySlice_sphere_greatCircle

/-- A knotted example. The trefoil arc doubled by its mirror image, a curve of the type of the
square knot in the boundary `ℝ³` of the closed half-space of `ℝ⁴`, is carried by an open
embedding of the half-space in the closed unit ball to a topologically slice knot in the unit
sphere. -/
theorem exists_isTopologicallySliceKnot_doubledTrefoilArc :
    ∃ e : EuclideanHalfSpace 4 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding e ∧ IsTopologicallySliceKnot
        {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          inclusion sphere_subset_closedBall q ∈ e ''
            {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
              |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧
                y.1 3 = t ^ 5 - 10 * t}} := by
  obtain ⟨e, he, hs⟩ := doubledTrefoilArc_isTopologicallySlice_closedBall
  refine ⟨e, he, ?_⟩
  have hsub := subset_sphere_of_isTopologicallySlice hs
  have heq : ({p | ∃ q ∈ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        inclusion sphere_subset_closedBall q ∈ e ''
          {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
            |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧
              y.1 3 = t ^ 5 - 10 * t}}, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) = e ''
        {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
          |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧
            y.1 3 = t ^ 5 - 10 * t} := by
    ext p
    constructor
    · rintro ⟨q, hq, hqp⟩
      have : inclusion sphere_subset_closedBall q = p := Subtype.ext hqp
      exact this ▸ hq
    · intro hp
      have hp1 : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := hsub hp
      exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp1⟩, hp, rfl⟩
  show IsTopologicallySlice _
  rw [heq]
  exact hs

/-- Smoothly slice knots are topologically slice: a knot in the unit sphere of `ℝ⁴` with a smooth
slice surface of genus zero in the closed unit ball is topologically slice. -/
theorem isTopologicallySliceKnot_of_isSliceSurface
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} (h : Knot.IsSliceSurface K S 0) :
    IsTopologicallySliceKnot K.carrier :=
  isTopologicallySlice_of_isSliceSurface h

/-! ### Properties -/

/-- A topologically slice subset of the sphere is the image of a knot in the sphere: of a map
from the circle that is a homeomorphism onto a proper `1`-dimensional submanifold. So the notion
asks for no knot beforehand, and gives one back. -/
theorem exists_isLocallyFlatKnot_of_isTopologicallySliceKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySliceKnot K) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsLocallyFlatKnot f ∧ range f = K :=
  exists_isLocallyFlatKnot_of_isTopologicallySlice_sphere h

/-- A topologically slice subset of the sphere is connected. -/
theorem isConnected_of_isTopologicallySliceKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySliceKnot K) :
    IsConnected K := by
  obtain ⟨f, hf, rfl⟩ := exists_isLocallyFlatKnot_of_isTopologicallySliceKnot h
  have hc : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.1 hc
  exact isConnected_range hf.1.continuous

/-- A topologically slice subset of the sphere is compact. -/
theorem isCompact_of_isTopologicallySliceKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTopologicallySliceKnot K) :
    IsCompact K := by
  obtain ⟨f, hf, rfl⟩ := exists_isLocallyFlatKnot_of_isTopologicallySliceKnot h
  exact isCompact_range hf.1.continuous

/-! ### Non-examples -/

/-- The empty set is not topologically slice. -/
theorem not_isTopologicallySliceKnot_empty :
    ¬ IsTopologicallySliceKnot (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun h =>
  (isConnected_of_isTopologicallySliceKnot h).nonempty.ne_empty rfl

/-- A point of the sphere is not topologically slice. -/
theorem not_isTopologicallySliceKnot_singleton (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsTopologicallySliceKnot {x} := by
  rintro ⟨D, hD⟩
  have hx : ({p | ∃ q ∈ ({x} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (q : EuclideanSpace ℝ (Fin 4)) = p} : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      {inclusion sphere_subset_closedBall x} := by
    ext p
    constructor
    · rintro ⟨q, rfl, hqp⟩
      exact Subtype.ext hqp.symm
    · rintro rfl
      exact ⟨x, rfl, rfl⟩
  rw [hx] at hD
  exact IsSliceDisc.not_singleton D _ hD

/-- The union of the great circles `x₂ = x₃ = 0` and `x₀ = x₁ = 0`, a link of two components, is
not topologically slice: it is not connected. -/
theorem not_isTopologicallySliceKnot_twoGreatCircles :
    ¬ IsTopologicallySliceKnot {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ((x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0) ∨
        ((x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0)} := by
  intro h
  have hc := (isConnected_of_isTopologicallySliceKnot h).isPreconnected
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun x =>
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2
  have hg : Continuous g := by fun_prop
  have hsq : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
    intro x
    have h1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have h2 := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
    rw [h1, Fin.sum_univ_four] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    linarith
  have himg := hc.image g hg.continuousOn
  let a : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single 2 1, by simp⟩
  have ha : g a = 0 := by simp [g, a]
  have hb : g b = 1 := by simp [g, b]
  have hmid : (1 / 2 : ℝ) ∈ g '' {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ((x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0) ∨
        ((x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 1 = 0)} := by
    refine himg.Icc_subset ⟨a, Or.inl ⟨by simp [a], by simp [a]⟩, ha⟩
      ⟨b, Or.inr ⟨by simp [b], by simp [b]⟩, hb⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx, hgx⟩ := hmid
  have hx1 := hsq x
  rcases hx with ⟨h2, h3⟩ | ⟨h0, h1⟩
  · simp only [g, h2, h3] at hgx
    norm_num at hgx
  · simp only [g] at hgx
    rw [h0, h1] at hx1
    norm_num at hx1
    linarith

/-- The trefoil, the torus knot `T(2, 3)` in the unit sphere of `ℝ⁴`, is a knot that is not
topologically slice: by the theorem of Fox and Milnor the determinant of a knot that bounds a
locally flat disc in the ball is a square, and the determinant of the trefoil is `3`. -/
theorem not_isTopologicallySliceKnot_trefoil (h : Int.gcd 2 3 = 1) :
    ¬ IsTopologicallySliceKnot (Knot.torusKnot 2 3 h).carrier :=
  FoxMilnor.trefoil_not_isTopologicallySlice h

end TopManifold
