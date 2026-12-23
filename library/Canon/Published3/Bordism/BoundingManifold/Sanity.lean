/-
Tests for disjoint unions of bounding manifolds, and for bounding manifolds as bordisms.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Links3.Bordism.BoundingOfBordism
import Canon.Lemmas.Manifold.CylinderBounding
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Topology.UnitInterval
import Canon.Published3.Bordism.BoundingManifold
import Canon.Published3.Bordism.NullBordismSum
import Canon.Surface.Torus

namespace Published3

namespace BoundingManifoldSanity

open BordismB BordismB.ClosedOrientedManifold Manifold Set
open scoped Manifold ContDiff

noncomputable section

variable {m : ℕ}

/-! ### Disjoint unions -/

/-- For bounding manifolds that are given as bordisms from the empty manifold, the disjoint union is
that of bordisms from the empty manifold. -/
theorem exists_diffeomorph_nullBordismSum {N N' : ClosedOrientedManifold m}
    (W : BordismB (empty m) N) (W' : BordismB (empty m) N') :
    ∃ e : (nullBordismSum W W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯
        (boundingSum (Links.boundingOfBordism W) (Links.boundingOfBordism W')).carrier,
      (nullBordismSum W W').orientation.Preserves
        (boundingSum (Links.boundingOfBordism W) (Links.boundingOfBordism W')).orientation e ∧
      ∀ p, e ((nullBordismSum W W').outCollar p) =
        (boundingSum (Links.boundingOfBordism W) (Links.boundingOfBordism W')).collar p := by
  have h : IsLocalDiffeomorph (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Sum.map (Links.boundingOfBordismDiffeomorph W) (Links.boundingOfBordismDiffeomorph W')) :=
    (Links.boundingOfBordismDiffeomorph W).isLocalDiffeomorph.sum_map
      (Links.boundingOfBordismDiffeomorph W').isLocalDiffeomorph
  have hb := Function.Bijective.sumMap (Links.boundingOfBordismDiffeomorph W).bijective
    (Links.boundingOfBordismDiffeomorph W').bijective
  refine ⟨h.diffeomorphOfBijective hb,
    (Links.preserves_boundingOfBordismDiffeomorph W).sumMap
      (Links.preserves_boundingOfBordismDiffeomorph W'), ?_⟩
  rintro ⟨t, y | y⟩ <;> rfl

/-- The cylinder over the circle, with boundary two circles. -/
def annulus : Bounding (𝓡 1) (Circle ⊕ Circle)
    ((-Surface.circleOrientation).sum Surface.circleOrientation) :=
  Bounding.cylinder Surface.circleOrientation

/-- The point at height `1` over the incoming end of the second of two cylinders. -/
theorem boundingSum_annulus_collar (z : Circle) :
    (boundingSum annulus annulus).collar (halfLineMk 1, Sum.inr (Sum.inl z)) =
      Sum.inr ((⟨1 / 3, by norm_num⟩ : Icc (0 : ℝ) 1), z) := by
  refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
  refine (cylinderInCollar_fst (halfLineMk 1, z)).trans ?_
  rw [halfLineCoord_mk_of_nonneg zero_le_one]
  norm_num [collarProfile]

/-- Two cylinders are not connected. -/
theorem not_connectedSpace_boundingSum_annulus :
    ¬ ConnectedSpace (boundingSum annulus annulus).carrier :=
  have : Nonempty annulus.carrier := ⟨annulus.collar (halfLineMk 0, Sum.inl 1)⟩
  not_connectedSpace_sum annulus.carrier annulus.carrier

/-! ### Bounding manifolds as bordisms -/

/-- The 2-sphere, with its charts read in the half-plane. -/
abbrev Sphere2 : Type := OverHalfSpace 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Two 2-spheres with opposite orientations, as a bordism from the empty 1-manifold to itself. -/
def twoSpheres (o : Manifold.Orientation (𝓡∂ 2) Sphere2) : BordismB (empty 1) (empty 1) :=
  ofClosed (Sphere2 ⊕ Sphere2) ((-o).sum o)

/-- The cylinder over the 2-sphere is a bordism from the empty surface to the two spheres; the point
at height `1` over the second sphere. -/
theorem boundingTwoBordism_cylinder_targetCollar (o : Manifold.Orientation (𝓡∂ 2) Sphere2)
    (x : Sphere2) :
    (boundingTwoBordism (X := twoSpheres o) (Bounding.cylinder o)).targetCollar
      (halfLineMk 1, Sum.inr x) = ((⟨2 / 3, by norm_num⟩ : Icc (0 : ℝ) 1), x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  refine (cylinderOutCollar_fst (halfLineMk 1, x)).trans ?_
  rw [halfLineCoord_mk_of_nonneg zero_le_one]
  norm_num [collarProfile]

/-- Every bordism with corners from the empty bordism to `X` is a bounding manifold of `X`. -/
theorem exists_boundingTwoBordism_eq {X : BordismB (empty m) (empty m)}
    (V : TwoBordism (emptyBordism (empty m) (empty m)) X) : ∃ W, boundingTwoBordism W = V := by
  have := isEmpty_cylinder_empty m
  refine ⟨{
    carrier := V.carrier
    orientation := V.orientation
    collar := V.targetCollar
    isLocalDiffeomorph_collar := V.isLocalDiffeomorph_targetCollar
    injective_collar := V.injective_targetCollar
    reverses_collar := V.reverses_targetCollar
    boundary_eq := ?_ }, ?_⟩
  · rw [V.boundary_eq]
    simp [Set.eq_empty_of_isEmpty]
  · cases V
    unfold boundingTwoBordism
    congr 1 <;> exact Subsingleton.elim _ _

end

end BoundingManifoldSanity

end Published3
