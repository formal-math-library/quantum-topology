/-
The faces of the compactified configuration space of points on a knot and in space.
-/
import Canon.Jacobi.KnotIntegral
import Mathlib.Algebra.Group.Indicator

/-!
# Faces where vertices collide

Consider `t` free points of space and `s` points on a knot `γ`, all distinct.  The configurations
are compactified by limits in which some of the points run together; the limit remembers their
relative positions, seen through a microscope at the point where they meet.  The limits in which
exactly the points of one set `A` with at least two elements run together, and stay distinct under
the microscope, form an open face of codimension one.

Coordinates are chosen by putting one point of `A`, the anchor, at the origin of the microscopic
picture.  A point on the knot has priority, for the other points of `A` on the knot then lie on the
tangent line through the origin and are given by one number each.

## Main definitions

* `Published3.KnotFace t s`: the colliding set with its anchor.
* `Published3.KnotFace.screen F γ c`: the microscopic picture of a point with coordinates `c`.
* `Published3.KnotFace.domain F γ`: the coordinates of the points of the open face.
-/

noncomputable section

namespace Published3

variable {t s : ℕ}

/-- A **face of colliding vertices**, also called a principal or a hidden face according to the
number of these vertices, of the compactified space of configurations of `t` free points of space,
the vertices `inl v`, and `s` points on a knot, the vertices `inr l`.  The face is given by the set
of the vertices that run together, which has at least two elements.  An anchor among them is chosen
to have coordinates on the face: it is put at the origin of the picture of their relative positions,
and is a point on the knot if there is one.

See more: thurston-integral-expressions-vassiliev p.26; poirier-configuration-space-integral p.11; axelrod-singer-chern-simons-perturbation p.22
Convention: two anchors in one colliding set give one face in two systems of coordinates; the faces at infinity, on which vertices leave every bounded set, are not of this kind. -/
structure KnotFace (t s : ℕ) where
  /-- The vertices that run together. -/
  colliding : Finset (Fin t ⊕ Fin s)
  /-- At least two vertices run together. -/
  nontrivial : colliding.Nontrivial
  /-- The vertex at the origin of the picture of the relative positions. -/
  anchor : Fin t ⊕ Fin s
  /-- The anchor is one of the colliding vertices. -/
  anchor_mem : anchor ∈ colliding
  /-- A vertex on the knot has priority. -/
  isRight_anchor : ∀ l, Sum.inr l ∈ colliding → anchor.isRight

namespace KnotFace

/-- The parameter on the knot of the anchor, and zero when the anchor is a free point. -/
def anchorParameter (F : KnotFace t s) (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    ℝ :=
  Sum.elim 0 c.1 F.anchor

/-- The **screen** of a point of the face with the coordinates `c`, the limit of the relative
positions of the colliding vertices: the anchor is at the origin, a free vertex `v` is at the
vector `c.2 v`, and a vertex `l` on the knot is on the tangent line of the knot at the anchor, at
`c.1 l` times the derivative of `γ` there.

See more: poirier-configuration-space-integral p.11; thurston-integral-expressions-vassiliev p.7; altschuler-freidel-vassiliev-knot-invariants p.10
Convention: the vertices that do not collide get zero; positive multiples of the coordinates of the other colliding vertices stand for the same point of the face. -/
def screen (F : KnotFace t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :
    Fin t ⊕ Fin s → EuclideanSpace ℝ (Fin 3) :=
  ((F.colliding : Set (Fin t ⊕ Fin s)) \ {F.anchor}).indicator
    (Sum.elim c.2 fun l => c.1 l • deriv γ (F.anchorParameter c))

/-- The limits of the points of the vertices: all colliding vertices are at the point of the
anchor, the others have their own points. -/
def collapsed (F : KnotFace t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) (v : Fin t ⊕ Fin s) :
    EuclideanSpace ℝ (Fin 3) :=
  Jacobi.Diagram.knotPosition γ c (if v ∈ F.colliding then F.anchor else v)

/-- The coordinates of the points of the **open face**: the limits of two vertices are equal only
if both are colliding, and the vectors of the colliding vertices in the screen are distinct.  The
coordinate of the anchor, and those of the vertices that do not collide, are positions in space or
parameters on the knot; those of the other colliding vertices are coordinates in the screen.

See more: axelrod-singer-chern-simons-perturbation p.22; poirier-configuration-space-integral p.11
Convention: a point of the knot is given by any of its parameters; the vertices on the knot may have any order; the dilations of the screen are not divided out. -/
def domain (F : KnotFace t s) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set ((Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3))) :=
  {c | (∀ v w, F.collapsed γ c v = F.collapsed γ c w →
      v = w ∨ v ∈ F.colliding ∧ w ∈ F.colliding) ∧
    Set.InjOn (F.screen γ c) F.colliding}

end KnotFace

end Published3

end
