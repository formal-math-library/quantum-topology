/-
Pointed complex curves on a marked surface, their smooth families and their motions.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.MarkedDiffeo
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Pointed curves on a marked surface

A modular functor built from conformal field theory reads a marked surface through the complex
structures on it.  A pointed curve on a marked surface is such a complex structure together with
holomorphic coordinates at the marked points which point along the tangent rays, and with further
points, which will carry the trivial label, so that every component has a point.  These data form
a space over the Teichmüller space of the marked surface; a smooth path in it moves the complex
structure, the further points and the coordinates, and a motion of the path at a time is a real
vector field off the points which says how the curves move there, up to a meromorphic field.

## Main definitions

* `FarTopology.ConformalBlocks.ComplexStructure`: the complex structures of an oriented surface.
* `FarTopology.ConformalBlocks.PointedCurve`: the pointed curves on a marked surface, with
  `PointedCurve.insertion`, their points and coordinates.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage`: the image under a diffeomorphism.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath` and
  `FarTopology.ConformalBlocks.PointedCurve.IsMotion`: smooth paths and their motions.
-/

open BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- The orientation of the complex plane in which `(1, i)` is a positive frame, as an orientation
of a manifold. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
      Complex.orientation)

/-- A **complex structure** on a closed oriented smooth surface: an atlas which makes it a
Riemann surface and whose charts are smooth and preserve the orientation, the complex plane
carrying the orientation in which `(1, i)` is positive.

See more: standard textbooks -/
structure ComplexStructure (S : ClosedOrientedManifold 2) where
  /-- The complex atlas. -/
  chartedSpace : ChartedSpace ℂ S.carrier
  /-- The changes of chart are holomorphic. -/
  isRiemannSurface : @RiemannSurface S.carrier _ chartedSpace
  /-- Each chart is smooth for the smooth structure of the surface. -/
  contMDiffOn_chart : ∀ e ∈ chartedSpace.atlas, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source
  /-- Each chart preserves the orientation, and so has invertible differentials. -/
  preservesAt_chart : ∀ e ∈ chartedSpace.atlas, ∀ x ∈ e.source,
    S.orientation.PreservesAt planeOrientation e x

namespace ComplexStructure

variable {S : ClosedOrientedManifold 2}

/-- The Riemann surface of a complex structure: the points of the surface. -/
def Curve (_C : ComplexStructure S) : Type :=
  S.carrier

instance (C : ComplexStructure S) : TopologicalSpace C.Curve :=
  inferInstanceAs (TopologicalSpace S.carrier)

instance (C : ComplexStructure S) : CompactSpace C.Curve :=
  inferInstanceAs (CompactSpace S.carrier)

instance (C : ComplexStructure S) : ChartedSpace ℂ C.Curve :=
  C.chartedSpace

instance (C : ComplexStructure S) : RiemannSurface C.Curve :=
  C.isRiemannSurface

/-- A complex-valued function on the surface is holomorphic on a set for a complex structure. -/
def IsHolomorphicOn (C : ComplexStructure S) (f : S.carrier → ℂ) (U : Set S.carrier) : Prop :=
  ∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f y

end ComplexStructure

/-- The indices of the points of a pointed curve with `m` further points: the marked points of
the surface and `Fin m`. -/
abbrev PointIndex (S : MarkedSurface) (m : ℕ) : Type :=
  S.points ⊕ Fin m

/-- A **pointed curve** on a marked surface `(Σ, P, V, L)` with `m` further points: a complex
structure on `Σ`; `m` distinct further points off `P`, so many that every component of `Σ` holds
a point of `P` or one of them; and a holomorphic coordinate vanishing at each of all these
points, which at a marked point takes the tangent ray there to the positive real axis.

See more: Andersen, Ueno, Geometric construction of modular functors from conformal field theory,
arXiv:math/0306235, Definition 3.6 (after Tsuchiya, Ueno, Yamada, 1989)
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 2 to 5
Convention: a point of Teichmüller space is met through the complex structures and coordinates that represent it; the further points stand for the points of label `0` which propagation of vacua adds or forgets, so that a component without marked points is allowed. -/
structure PointedCurve (S : MarkedSurface) (m : ℕ) where
  /-- The complex structure. -/
  complexStructure : ComplexStructure S.surface
  /-- The marked points and the further points, with a coordinate at each. -/
  insertion : CFT.InsertionData complexStructure.Curve (PointIndex S m)
  /-- The points indexed by the marked points are these marked points. -/
  point_inl : ∀ p : S.points, insertion.point (Sum.inl p) = (p : S.surface.carrier)
  /-- Every component holds one of the points. -/
  exists_point_mem : ∀ x : S.surface.carrier,
    ∃ i, insertion.point i ∈ connectedComponent (α := complexStructure.Curve) x
  /-- The coordinate at a marked point takes the tangent ray to the positive real axis. -/
  coord_ray : ∀ (p : S.points) (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
    rayOfNeZero ℝ v hv = S.ray p →
      (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (insertion.coord (Sum.inl p)) p v : ℂ).im = 0
        ∧ 0 < (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
          (insertion.coord (Sum.inl p)) p v : ℂ).re

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The point with a given index, on the surface. -/
def point (c : PointedCurve S m) (i : PointIndex S m) : S.surface.carrier :=
  c.insertion.point i

/-- The coordinate at the point with a given index, as a function on the surface; outside its
domain its values do not enter. -/
def coord (c : PointedCurve S m) (i : PointIndex S m) : S.surface.carrier → ℂ :=
  c.insertion.coord i

/-- The inverse of the coordinate at the point with a given index. -/
def coordInv (c : PointedCurve S m) (i : PointIndex S m) : ℂ → S.surface.carrier :=
  (c.insertion.coord i).symm

/-- The domain of the coordinate at the point with a given index. -/
def coordDomain (c : PointedCurve S m) (i : PointIndex S m) : Set S.surface.carrier :=
  (c.insertion.coord i).source

/-- The pointed curve `c'` on `S'` is the **image** of `c` on `S` under the diffeomorphism `φ` of
marked surfaces: `φ` is holomorphic from the one curve to the other, takes the further points to
the further points of the same index, and near every point the coordinate of `c'` at the image,
read through `φ`, is the coordinate of `c`.

See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 2 to 5
Convention: a relation, as coordinates are compared as germs at the points. -/
def IsImage {S' : MarkedSurface} (φ : MarkedSurface.Morphism.MarkedDiffeo S S')
    (c : PointedCurve S m) (c' : PointedCurve S' m) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) (M' := c'.complexStructure.Curve)
      φ.1 ∧
    (∀ k, c'.point (Sum.inr k) = φ.1 (c.point (Sum.inr k))) ∧
    (∀ k, ∀ᶠ y in 𝓝 (c.point (Sum.inr k)),
      c'.coord (Sum.inr k) (φ.1 y) = c.coord (Sum.inr k) y) ∧
    ∀ p : S.points, ∀ᶠ y in 𝓝 (p : S.surface.carrier),
      c'.coord (Sum.inl ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩) (φ.1 y) =
        c.coord (Sum.inl p) y

/-- A function of time and of a point, smooth near `(t, x)`, which at each time near `t` is a
holomorphic coordinate near `x` of the curve of that time: a coordinate of the family `c`. -/
def IsCoordinateFamilyAt (c : ℝ → PointedCurve S m) (z : ℝ → S.surface.carrier → ℂ) (t : ℝ)
    (x : S.surface.carrier) : Prop :=
  ∃ U ∈ 𝓝 (t, x),
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × S.surface.carrier => z q.1 q.2) U ∧
      (∀ τ, (c τ).complexStructure.IsHolomorphicOn (z τ) {y | (τ, y) ∈ U}) ∧
      Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) x)

/-- A **smooth path** of pointed curves: at every time and point some holomorphic coordinates
of the curves of the nearby times depend smoothly on time and point, and the coordinate at each
of the points is, near it, defined for the nearby times and depends smoothly on them.  The number
of further points is fixed along a path; adding or forgetting points is no motion, but goes by
propagation of vacua.

See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 2 to 5
Convention: smoothness of a path in Teichmüller space with coordinates, read on the surface; the further points then move smoothly, as the zeros of their coordinates. -/
def IsSmoothPath (c : ℝ → PointedCurve S m) : Prop :=
  (∀ t x, ∃ z, IsCoordinateFamilyAt c z t x) ∧
    ∀ t i, ∃ U ∈ 𝓝 (t, (c t).point i), (∀ q ∈ U, q.2 ∈ (c q.1).coordDomain i) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => (c q.1).coord i q.2) U

/-- The speed at `y` and time `t` of a family `z` of functions on the surface along the vector
field `V`: the derivative in time at `y` plus the derivative along `V`. -/
def flowSpeed (z : ℝ → S.surface.carrier → ℂ) (t : ℝ)
    (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y) (y : S.surface.carrier) : ℂ :=
  let w : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) y (V y)
  deriv (fun τ => z τ y) t + w

/-- A **motion** of the path `c` at time `t`: a real vector field `V` on the surface off the
points which carries the complex structure of time `t` into those of the nearby times to first
order, with the Laurent series `ℓ` at the points.  That is, the speed along `V` of every smooth
family of holomorphic coordinates of the curves is holomorphic, and `ℓ i` is the expansion, in
the coordinate at the point `i`, of the speed of that coordinate.  Two motions differ by a
meromorphic vector field of the curve of time `t`.

See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 2 to 5
Convention: the domain is smooth paths, where the speeds' derivatives exist; outside it the same formula is the default, a missing derivative reading as zero; the variation, moving points or coordinates included, is `ℓ` modulo meromorphic fields; holomorphy is asked of one coordinate family at each point. -/
def IsMotion (c : ℝ → PointedCurve S m) (t : ℝ)
    (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y)
    (ℓ : PointIndex S m → LaurentSeries ℂ) : Prop :=
  (∀ x ∉ Set.range (c t).point, ∃ z, IsCoordinateFamilyAt c z t x ∧
    ∃ W ∈ 𝓝 x, (c t).complexStructure.IsHolomorphicOn (flowSpeed z t V) W) ∧
  ∀ i, (ℓ i).IsExpansionAtZero
    fun s => flowSpeed (fun τ => (c τ).coord i) t V ((c t).coordInv i s)

end PointedCurve

end FarTopology.ConformalBlocks

end
