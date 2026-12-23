/-
Tests for square complexes.
-/
import Canon.Lemmas.Links3.Topology.SquareComplex
import Canon.Lemmas.Links3.Topology.SquareComplexCubes
import Canon.Published3.Topology.SquareComplex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Tests for square complexes

* A single square, the torus with one square, the boundary of a cube, and two spheres with one and
  with two squares.
* The torus is a nonpositively curved VH-complex.  The spheres are not nonpositively curved: the
  links of their vertices have circuits with one, two and three edges.  The boundary of the cube is
  no VH-complex.
* The boundary of a square is a cycle.
* The curvature is that of the cube complex with the same vertices, edges and squares.
-/

namespace Published3.SquareComplexSanity

open SquareComplex

/-! ### Examples -/

/-- A single square with its four edges and its four vertices. -/
def square : SquareComplex (ZMod 4) (ZMod 4) Unit where
  ends e b := if b then e + 1 else e
  side _ i := (i, false)
  ends_side _ _ := rfl

/-- The torus: one vertex, two edges, which are loops, and one square, whose boundary runs through
the first loop, through the second, back through the first and back through the second. -/
def torus : SquareComplex Unit Bool Unit where
  ends _ _ := ()
  side _ i := (decide (i = 1 ∨ i = 3), decide (i = 2 ∨ i = 3))
  ends_side _ _ := rfl

/-- A sphere made of two squares, glued along their boundaries. -/
def pillow : SquareComplex (ZMod 4) (ZMod 4) Bool where
  ends e b := if b then e + 1 else e
  side _ i := (i, false)
  ends_side _ _ := rfl

/-- A cone: one square, two neighbouring sides of which are glued.  The vertex between them is the
apex, and the other two sides are the base. -/
def cone : SquareComplex (ZMod 3) (ZMod 3) Unit where
  ends e b := if e = 0 then (if b then 1 else 0) else if e = 1 then (if b then 2 else 0) else
    if b then 0 else 2
  side _ i := if i = 0 then (0, false) else if i = 1 then (0, true) else
    if i = 2 then (1, false) else (2, false)
  ends_side _ := by decide

/-- The boundary of a cube.  The edge `(k, x, y)` has the direction `k` and the coordinates `x` and
`y` in the two next directions; the square `(k, z)` has the coordinate `z` in the direction `k`. -/
def cube : SquareComplex (ZMod 3 → Bool) (ZMod 3 × Bool × Bool) (ZMod 3 × Bool) where
  ends e b j := if j = e.1 then b else if j = e.1 + 1 then e.2.1 else e.2.2
  side q i :=
    if i = 0 then ((q.1 + 1, false, q.2), false) else
    if i = 1 then ((q.1 + 2, q.2, true), false) else
    if i = 2 then ((q.1 + 1, true, q.2), true) else ((q.1 + 2, q.2, false), true)
  ends_side := by decide

/-! ### The boundary of a square -/

/-- The boundary of a square may pass four different vertices. -/
theorem exists_injective_corner : ∃ X : SquareComplex (ZMod 4) (ZMod 4) Unit,
    Function.Injective fun i => X.ends (X.side () i).1 (X.side () i).2 :=
  ⟨square, by decide⟩

/-- The boundary of a square is a cycle: the differences of a function at the ends of its sides add
up to zero. -/
theorem sum_side_eq_zero {P E Q : Type} (X : SquareComplex P E Q) (f : P → ℤ) (q : Q) :
    ∑ i, (f (X.ends (X.side q i).1 !(X.side q i).2) - f (X.ends (X.side q i).1 (X.side q i).2)) =
      0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [← X.ends_side]
  exact Equiv.sum_comp (Equiv.addRight 1) fun i => f (X.ends (X.side q i).1 (X.side q i).2)

/-! ### Curvature -/

/-- The torus is a VH-complex and nonpositively curved. -/
theorem isVH_torus : torus.IsVH (fun e => e = true) ∧ torus.IsNonpositivelyCurved := by
  have h : torus.IsVH (fun e => e = true) := isVH_iff.2 (by decide)
  refine ⟨h, h.isNonpositivelyCurved_iff.2 ?_⟩
  show ∀ c c' : Unit × ZMod 4, ∀ a b : Bool × Bool, s(a, b) = s(_, _) → s(a, b) = s(_, _) → c = c'
  decide

/-- At the apex of the cone an end of an edge is joined to itself. -/
theorem not_isNonpositivelyCurved_cone : ¬ cone.IsNonpositivelyCurved := fun h =>
  h.2 ((), 0) ((), 0) ((), 0) (0, true) (0, true) (0, true) rfl rfl rfl

/-- At a vertex of the sphere made of two squares, the same two ends of edges are joined by both
squares. -/
theorem not_isNonpositivelyCurved_pillow : ¬ pillow.IsNonpositivelyCurved := fun h =>
  absurd (h.1 (false, 0) (true, 0) (0, true) (1, false) rfl rfl) (by decide)

/-- At a vertex of the cube three squares meet; each of them joins two of the three edges there. -/
theorem isLink_cube :
    cube.link.IsLink ((0, false), 3) ((2, false, false), false) ((1, false, false), false) ∧
      cube.link.IsLink ((2, false), 3) ((1, false, false), false) ((0, false, false), false) ∧
      cube.link.IsLink ((1, false), 3) ((0, false, false), false) ((2, false, false), false) := by
  show s(_, _) = s(_, _) ∧ s(_, _) = s(_, _) ∧ s(_, _) = s(_, _)
  decide

/-- So the boundary of the cube is not nonpositively curved. -/
theorem not_isNonpositivelyCurved_cube : ¬ cube.IsNonpositivelyCurved := fun h =>
  h.2 _ _ _ _ _ _ isLink_cube.1 isLink_cube.2.1 isLink_cube.2.2

/-- The edges of the cube cannot be divided into vertical and horizontal ones. -/
theorem not_isVH_cube (vertical : ZMod 3 × Bool × Bool → Prop) : ¬ cube.IsVH vertical := by
  intro h
  have h1 := h _ _ _ isLink_cube.1
  have h2 := h _ _ _ isLink_cube.2.1
  have h3 := h _ _ _ isLink_cube.2.2
  tauto

/-! ### Cube complexes -/

/-- A square complex is nonpositively curved exactly when the cube complex with the same vertices,
edges and squares is. -/
theorem isNonpositivelyCurved_iff_cubeComplex {P E Q : Type} (X : SquareComplex P E Q) :
    X.IsNonpositivelyCurved ↔ X.table.complex.IsNonpositivelyCurved :=
  X.isNonpositivelyCurved_iff_table

end Published3.SquareComplexSanity
