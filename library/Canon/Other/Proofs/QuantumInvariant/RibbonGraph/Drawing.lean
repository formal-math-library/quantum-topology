import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Other.Proofs.Skein.SkeinCategory

/-!
# Drawings of ribbon graphs over the plane

A ribbon graph over the plane, between points in standard rows, is sent to the cube of drawings:
the first coordinate of the plane goes from left to right, the height upwards and the second
coordinate away from the viewer. The classes of the sliced diagrams drawn by the graphs isotopic
to it are its classes in the category of ribbon graphs.

## Main definitions

* `Canon.SkeinDiagram.IsIsotopic`: isotopy of ribbon diagrams of a surface.
* `Canon.RibbonGraphCategory.IsRow`: points in a standard row.
* `Canon.RibbonGraphCategory.IsClassOf`: the classes of drawings of a graph up to isotopy.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon

universe u v w

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- Isotopy of ribbon diagrams of a surface: a finite chain of smooth families of diagrams between
the same two sets of points joins one to the other, in either direction.


-/
def SkeinDiagram.IsIsotopic (T T' : SkeinDiagram X Y) : Prop :=
  Relation.EqvGen SkeinDiagram.IsotopyStep T T'

end Isotopy

namespace RibbonGraphCategory

variable {V : Type u}

/-- The points of `X` form a standard row: numbered from left to right on the first axis, strictly
between `-1` and `1`, each framed by the unit vector to the left of its direction, seen in a
drawing.


-/
def IsRow (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) : Prop :=
  StrictMono (fun i => (X.point i).proj 0) ∧
    ∀ i, |(X.point i).proj 0| < 1 ∧ (X.point i).proj 1 = 0 ∧
      (X.point i).2 = if X.upward i then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1

/-- The colours and directions of the points of `X` in their order: the sequence that `X` is as an
object of the category of ribbon graphs in `ℝ² × [0, 1]`.


-/
def rowEnds (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) : List (TangleEnd V) :=
  List.ofFn fun i => (X.colour i, X.upward i)

/-- A point of the plane at a height in `[0, 1]` as a point of the cube of drawings. -/
def cubePoint (z : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.1 0, 2 * z.2 - 1, -(z.1 1)]

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The morphism `c` is the class of a tangle diagram of the coloured ribbon graph `T` in
`ℝ² × [0, 1]`: some graph isotopic to `T`, projected generically to `ℝ × [0, 1]`, shows a sliced
diagram of that class.


-/
def IsClassOf {X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (c : (⟨rowEnds X⟩ : SlicedTangle.DiagramCategory V (CouponColour V)) ⟶ ⟨rowEnds Y⟩)
    (T : SkeinDiagram X Y) : Prop :=
  ∃ (T' : SkeinDiagram X Y) (d : SlicedTangle V (CouponColour V) (rowEnds X) (rowEnds Y)),
    T.IsIsotopic T' ∧ IsDrawing (T'.picture.map cubePoint) d ∧
      SlicedTangle.DiagramCategory.homMk d = c

end RibbonGraphCategory

end Canon
