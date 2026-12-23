/-
The edge-path groupoid of a two-dimensional complex.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus
import Canon.Surface.CutSystem.TwoComplex
import Mathlib.CategoryTheory.Groupoid

/-!
# The edge-path groupoid

A two-dimensional complex is given by its graph and by the closed edge paths along which the
two-cells are attached.  Its edge paths, up to homotopy with fixed ends, are the morphisms of a
groupoid whose objects are the vertices.  The closed edge paths at a vertex give the edge-path
group there.

## Main definitions

* `Published2.EdgePathClass K u v`: the edge paths from `u` to `v` up to homotopy.
* `Published2.EdgePathClass.mk`, `Published2.EdgePathClass.comp`: the class of an edge path, and the
  composition of classes.
* `Published2.EdgePathGroupoid K`: the edge-path groupoid.
* `Published2.EdgePathGroup K v`: the edge-path group at the vertex `v`.
-/

open CategoryTheory SimpleGraph

namespace Published2

variable {V : Type*} (K : Surface.TwoComplex V) {u v w : V}

/-- The homotopy classes of edge paths from the vertex `u` to the vertex `v` in a two-dimensional
complex `K`: two edge paths are in one class when they are joined by a finite sequence of changes
that insert or remove an edge run through there and back, or the boundary of a two-cell.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326
Convention: the complex may have polygonal two-cells and is given by its graph and their boundary paths; for a simplicial complex the two-cells are the triangles. -/
def EdgePathClass (u v : V) : Type _ :=
  Quot (WalkHomotopic K.cells (u := u) (v := v))

namespace EdgePathClass

variable {K}

/-- The homotopy class of an edge path.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326 -/
def mk (p : K.Walk u v) : EdgePathClass K u v :=
  Quot.mk _ p

/-- The composite of the class of an edge path from `u` to `v` and the class of an edge path from
`v` to `w`: the class of the first path followed by the second.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326 -/
def comp : EdgePathClass K u v → EdgePathClass K v w → EdgePathClass K u w :=
  Quot.map₂ (fun p q => p.append q) (fun p _ _ h => .append_left p h)
    fun _ _ q h => h.append_right q

/-- The class of an edge path run backwards. -/
def inv : EdgePathClass K u v → EdgePathClass K v u :=
  Quot.map (fun p => p.reverse) fun _ _ h => h.reverse

theorem nil_comp (c : EdgePathClass K u v) : (mk .nil).comp c = c := by
  obtain ⟨p⟩ := c
  rfl

theorem comp_nil (c : EdgePathClass K u v) : c.comp (mk .nil) = c := by
  obtain ⟨p⟩ := c
  exact congrArg mk p.append_nil

theorem comp_assoc {x : V} (c : EdgePathClass K u v) (d : EdgePathClass K v w)
    (e : EdgePathClass K w x) : (c.comp d).comp e = c.comp (d.comp e) := by
  obtain ⟨p⟩ := c
  obtain ⟨q⟩ := d
  obtain ⟨r⟩ := e
  exact congrArg mk (p.append_assoc q r).symm

theorem inv_comp (c : EdgePathClass K u v) : c.inv.comp c = mk .nil := by
  obtain ⟨p⟩ := c
  exact Quot.sound (.reverse_append_nil p)

theorem comp_inv (c : EdgePathClass K u v) : c.comp c.inv = mk .nil := by
  obtain ⟨p⟩ := c
  exact Quot.sound (.append_reverse_nil p)

end EdgePathClass

/-- An object of the edge-path groupoid of a two-dimensional complex `K`: a vertex of `K`.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326
Convention: this is the type of the objects; the morphisms, which are the classes of edge paths, and their composition are the instance `EdgePathGroupoid.groupoid`. -/
@[ext]
structure EdgePathGroupoid (K : Surface.TwoComplex V) where
  /-- The vertex. -/
  vertex : V

/-- The **edge-path groupoid** of a two-dimensional complex `K`.  Its objects are the vertices of
`K`, the morphisms from `u` to `v` are the homotopy classes of edge paths from `u` to `v`, and
`c ≫ d` runs through `c` and then through `d`.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326 -/
instance EdgePathGroupoid.groupoid : Groupoid (EdgePathGroupoid K) where
  Hom x y := EdgePathClass K x.vertex y.vertex
  id _ := .mk .nil
  comp c d := c.comp d
  inv c := c.inv
  id_comp c := c.nil_comp
  comp_id c := c.comp_nil
  assoc c d e := c.comp_assoc d e
  inv_comp c := c.inv_comp
  comp_inv c := c.comp_inv

/-- The **edge-path group** of a two-dimensional complex `K` at the vertex `v`: the homotopy classes
of closed edge paths that begin and end at `v`.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326
Convention: this is the type of the elements; the multiplication, which is concatenation, is the instance `EdgePathGroup.group`. -/
def EdgePathGroup (v : V) : Type _ :=
  EdgePathClass K v v

/-- The product of the edge-path group is concatenation: `c * d` runs through `c` and then through
`d`.

See more: standard textbooks
Original citation: Spanier, Algebraic Topology.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326 -/
instance EdgePathGroup.group (v : V) : Group (EdgePathGroup K v) where
  mul := EdgePathClass.comp
  one := EdgePathClass.mk .nil
  inv := EdgePathClass.inv
  mul_assoc := EdgePathClass.comp_assoc
  one_mul := EdgePathClass.nil_comp
  mul_one := EdgePathClass.comp_nil
  inv_mul_cancel := EdgePathClass.inv_comp

end Published2
