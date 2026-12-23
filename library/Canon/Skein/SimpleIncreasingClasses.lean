/-
The sets `B(S)` and `B(S; o)` of the classes of increasingly stated simple diagrams.
-/
import Canon.Skein.DiagramRewriting
import Canon.Skein.SimpleTangleDiagram
import Canon.Skein.OrderedAlong
import Canon.Skein.HeightOrderState

/-!
# The sets of simple increasingly stated diagrams

The isotopy classes of the positively ordered simple diagrams with increasing state form Lê's
basis `B(S)` of the stated skein module, a subset of the set of all classes of positively ordered
stated diagrams on which the rewriting rules act.  Costantino and Lê allow any orientation of the
boundary in place of the induced one, which gives the sets `B(S; o)`; for them an arc is trivial
when it can be moved into an edge with its end points fixed, with no condition on the other
components.

## Main definitions

* `Skein.PositiveDiagram.simpleIncreasingClasses o`: the set `B(S)`.
* `Skein.OrderedDiagram o d`: the stated diagrams ordered along the signs `d`, with their
  isotopy classes `Skein.OrderedDiagram.Class o d`.
* `Skein.OrderedDiagram.simpleIncreasingClasses o d`: the set `B(S; o)`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The positively ordered stated diagram `D` is simple and increasingly stated: it has no
double point, its curves form a simple tangle diagram (`Skein.IsSimpleTangleDiagram`), so none
of its components is trivial, and its state increases in the boundary order. -/
def PositiveDiagram.IsSimpleIncreasing {o : Manifold.Orientation I S} (D : PositiveDiagram o) :
    Prop :=
  D.1.doublePoints = ∅ ∧ IsSimpleTangleDiagram I (Prod.fst '' D.1.1.1) ∧ D.1.HasIncreasingState

/-- The set `B(S)` of the oriented surface `S`: the isotopy classes of the stated diagrams that
are positively ordered, simple and increasingly stated.  It is a subset of the set
`Skein.PositiveDiagram.Class o` of the classes of all positively ordered stated diagrams, and a
class belongs to it when some diagram of the class is simple with increasing state.  The class
of the empty diagram belongs to it.

See more: le-triangular p.9
See more: le-triangular p.9
Convention: isotopy is a smooth deformation through positively ordered diagrams, amounting to ambient isotopy; a diagram is a stated tangle in diagram position; edges are the components of the boundary; the source's S is a surface, and outside dimension 2 the same words are used. -/
def PositiveDiagram.simpleIncreasingClasses (o : Manifold.Orientation I S) :
    Set (PositiveDiagram.Class o) :=
  {x | ∃ D : PositiveDiagram o, PositiveDiagram.Class.mk D = x ∧ D.IsSimpleIncreasing}

/-- The type of the stated diagrams of the oriented surface `S` ordered along the orientation of
the boundary with the signs `d`: the stated tangles in diagram position whose heights are
ordered along `d` (`Skein.StatedTangle.IsOrderedAlong`). -/
def OrderedDiagram (o : Manifold.Orientation I S) (d : ConnectedComponents (I.boundary S) → ℤˣ) :
    Type _ :=
  {T : StatedSurfaceTangle I S // T.IsOrderedAlong o d}

namespace OrderedDiagram

variable {o : Manifold.Orientation I S} {d : ConnectedComponents (I.boundary S) → ℤˣ}

/-- Two ordered stated diagrams are isotopic: one is deformed into the other through stated
diagrams ordered along the same signs, by bands that depend smoothly on the parameter and keep
the states of their ends.  For all signs `1` this is `Skein.PositiveDiagram.Isotopic`. -/
def Isotopic (D D' : OrderedDiagram o d) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (σ : Fin m → Bool → ℤˣ) (T : ℝ → OrderedDiagram o d),
    IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsDiagramPosition I (I.boundary S) (c u) (a u) ∧
      (T u).1.1 = (bandSystemSet (c u) (a u), bandEnds (a u) σ)) ∧
    T 0 = D ∧ T 1 = D'

variable (o d) in
/-- The type of the isotopy classes of the stated diagrams ordered along `d`. -/
def Class : Type _ :=
  Quot (Isotopic (o := o) (d := d))

/-- The isotopy class of an ordered stated diagram. -/
def Class.mk (D : OrderedDiagram o d) : Class o d :=
  Quot.mk _ D

/-- The ordered stated diagram `D` is simple and increasingly stated: it has no double point,
each of its components, taken by itself, is a simple tangle diagram, so that no loop bounds a
disc and no arc can be moved into a boundary edge with its end points fixed, and its state
increases in the boundary order. -/
def IsSimpleIncreasing (D : OrderedDiagram o d) : Prop :=
  D.1.doublePoints = ∅ ∧
    (∀ x ∈ Prod.fst '' D.1.1.1,
      IsSimpleTangleDiagram I (connectedComponentIn (Prod.fst '' D.1.1.1) x)) ∧
    D.1.HasIncreasingState

variable (o d) in
/-- The set `B(S; o)` of the oriented surface `S` for an orientation of its boundary, given by
the signs `d` against the induced orientation: the isotopy classes of the stated diagrams that
are ordered along this orientation, simple and increasingly stated.  A component is trivial when
it is a loop that bounds a disc or an arc that can be moved into one edge with its end points
fixed; the other components are not asked to be avoided.  The empty diagram is simple.

See more: costantino-le-stated-skein p.15
See more: korinman-stated-skein-survey p.5
See more: le-triangular p.9
See more: costantino-le-stated-skein p.15
Convention: an orientation of the boundary is its sign on each edge against the induced one; isotopy is a smooth deformation through diagrams of the same order, amounting to ambient isotopy; diagrams are stated tangles in diagram position; outside dimension 2 the same words are used. -/
def simpleIncreasingClasses : Set (Class o d) :=
  {x | ∃ D : OrderedDiagram o d, Class.mk D = x ∧ D.IsSimpleIncreasing}

end OrderedDiagram

end Skein
