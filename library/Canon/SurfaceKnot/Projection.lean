/-
The projection of a surface-knot to three-space and general position of this projection.
-/
import Canon.SurfaceKnot.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# The projection of a surface-knot

The projection `ℝ⁴ → ℝ³` forgets the last coordinate, which serves as the height.  Near a point of
the surface the projected surface is read in the chart at that point.  The projection is generic
when its only singular values are curves of transverse double points, isolated transverse triple
points, and isolated branch points at which it has Whitney umbrellas.

## Main definitions

* `SurfaceKnot.shadow`, `SurfaceKnot.height`: the projection and the height of a point.
* `SurfaceKnot.normal`: the normal of the projected surface given by the orientations.
* `SurfaceKnot.HasGenericProjection`: general position of the projection.
* `SurfaceKnot.overPoints`, `SurfaceKnot.underPoints`: crossing information.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- The projection of `ℝ⁴` to `ℝ³` that forgets the last coordinate. -/
def projection : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm :
      (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj i.castSucc)

/-- The point of `ℝ³` over which a point of the surface-knot lies. -/
def shadow (a : M) : EuclideanSpace ℝ (Fin 3) := projection (K.toFun a)

/-- The height of a point of the surface-knot: its last coordinate. -/
def height (a : M) : ℝ := K.toFun a 3

/-- The projected surface in the coordinates of the chart at `a`. -/
def localShadow (a : M) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
  K.shadow ∘ (extChartAt (𝓡 2) a).symm

/-- The differential of the projection at `a`, in the coordinates of the chart at `a`. -/
def shadowDeriv (a : M) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (K.localShadow a) (extChartAt (𝓡 2) a a)

/-- The second differential of the projection at `a`, in the coordinates of the chart at `a`. -/
def shadowHessian (a : M) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (fderiv ℝ (K.localShadow a)) (extChartAt (𝓡 2) a a)

open Classical in
/-- The normal of the projected surface at `a`: for a positive pair of tangent vectors `v₁, v₂` of
the surface with images `w₁, w₂`, it makes `(w₁, w₂, normal)` a positive frame of `ℝ³`.  It is the
cross product of the images of the coordinate vectors of the chart at `a`, with the sign that says
whether these vectors are positive on the surface; it is zero where the projection is no
immersion.

See more: cjkls-quandle-cohomology-state p.9
Convention: `ℝ³` has its standard, right-handed orientation; the normal is not normalised to length one, only its direction is used. -/
def normal (a : M) : EuclideanSpace ℝ (Fin 3) :=
  (if _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a) (finCongr finrank_euclideanSpace_fin)
        (K.orientation.toFun a) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    then (1 : ℝ) else -1) •
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (crossProduct (⇑(K.shadowDeriv a (EuclideanSpace.single 0 1)))
        (⇑(K.shadowDeriv a (EuclideanSpace.single 1 1))))

/-- The projection has a Whitney umbrella at `a`: for some vector `v` in the kernel of the
differential and some vector `w`, the image of `w` and the second derivatives along `(v, v)` and
along `(v, w)` are linearly independent. -/
def IsWhitneyUmbrella (a : M) : Prop :=
  ∃ v w, K.shadowDeriv a v = 0 ∧
    LinearIndependent ℝ
      ![K.shadowDeriv a w, K.shadowHessian a v v, K.shadowHessian a v w]

/-- The projection is in general position over the point `x` of `ℝ³`: every point over `x` is a
point of immersion or a Whitney umbrella, and an umbrella is alone over `x`; two sheets over `x`
cross transversely, three make a transverse triple point, and there are no four points over `x`. -/
structure IsGenericOver (x : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The singular points are Whitney umbrellas. -/
  immersed_or_umbrella : ∀ a, K.shadow a = x →
    Function.Injective (K.shadowDeriv a) ∨ K.IsWhitneyUmbrella a
  /-- A branch point is the only point over its image. -/
  branch_alone : ∀ a b, K.shadow a = x → K.shadow b = x →
    ¬ Function.Injective (K.shadowDeriv a) → b = a
  /-- Double points are transverse. -/
  double : ∀ a b, a ≠ b → K.shadow a = x → K.shadow b = x →
    LinearIndependent ℝ ![K.normal a, K.normal b]
  /-- Triple points are transverse. -/
  triple : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → K.shadow a = x → K.shadow b = x → K.shadow c = x →
    LinearIndependent ℝ ![K.normal a, K.normal b, K.normal c]
  /-- No four points lie over the point. -/
  no_quadruple : ∀ p : Fin 4 → M, Function.Injective p → ¬ ∀ i, K.shadow (p i) = x

/-- The projection of the surface-knot to `ℝ³` is generic: it is in general position over every
point, so that its singular values are curves of transverse double points, isolated triple points
and isolated branch points.

See more: cjkls-quandle-cohomology-state p.9
See more: kamada-knot-invariants-derived p.8
Convention: general position is spelt out by local conditions, a branch point being a Whitney umbrella and transversality of sheets linear independence of their normals. -/
def HasGenericProjection : Prop := ∀ x, K.IsGenericOver x

/-- The points over the same point of `ℝ³` as `a` and higher than `a`. -/
def overPoints (a : M) : Set M := {b | K.shadow b = K.shadow a ∧ K.height a < K.height b}

/-- The points that lie below another point: along these the diagram is broken, and its sheets
are the connected components of their complement. -/
def underPoints : Set M := {a | (K.overPoints a).Nonempty}

end SurfaceKnot
