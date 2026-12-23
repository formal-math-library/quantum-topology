import Canon.Surface.IdealTriangulation
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Derived coverings of a surface glued from triangles

A voltage assignment describes a covering of a graph: every directed edge carries a permutation of
the set of sheets, which tells from which sheet to which sheet the lifts of the edge lead.  The
same data describe a covering of a surface that is glued from ideal triangles, when the graph has
one vertex in each triangle and one on each edge, and its edges join each triangle to its three
sides.

## Main definitions

* `Published2.Voltage.derivedSide side σ`: the gluing pattern of the covering.
* `Published2.Voltage.DerivedSurface side σ`: the covering surface.
* `Published2.Voltage.proj side σ`: its projection to the surface.
* `Published2.Voltage.ofGroup c`: the permutation voltages of a group-valued voltage assignment.
-/

namespace Published2.Voltage

open Surface

variable {F E X : Type*}

/-- The *derived gluing pattern* of a permutation voltage assignment.  Triangles indexed by `F` are
glued along their sides according to the labelling `side`, and `σ f k` is a permutation of the set
`X` of sheets, the voltage of the side `k` of the triangle `f`.  The covering surface has the
triangles `F × X` and the edges `E × X`, and the copy `i` of the triangle `f` has its side `k` on
the copy `σ f k i` of the edge `side f k`.

See more: Dalfó, Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs,
arXiv:1903.10776, §2.1 (after Gross and Tucker, 1977)
Convention: the voltage graph joins triangles to the edges on which their sides lie, directed towards the edges; so crossing from the side `k` of `f` to the side `l` of `g` has the voltage `(σ g l)⁻¹ * σ f k`, the inverse of that for crossing back, and every voltage assignment on the dual graph arises so. -/
def derivedSide (side : F → Fin 3 → E) (σ : F → Fin 3 → Equiv.Perm X) :
    F × X → Fin 3 → E × X :=
  fun p k => (side p.1 k, σ p.1 k p.2)

/-- The *derived surface* of a permutation voltage assignment: the covering surface that is glued
from one copy of each triangle for every sheet, according to the derived gluing pattern.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358 -/
def DerivedSurface (side : F → Fin 3 → E) (σ : F → Fin 3 → Equiv.Perm X) : Type _ :=
  IdealRealization (derivedSide side σ)

instance (side : F → Fin 3 → E) (σ : F → Fin 3 → Equiv.Perm X) :
    TopologicalSpace (DerivedSurface side σ) :=
  inferInstanceAs (TopologicalSpace (IdealRealization _))

/-- The *natural projection* of the derived surface to the surface glued from the triangles: each
copy of a triangle goes to the triangle by the identity.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358 -/
def proj (side : F → Fin 3 → E) (σ : F → Fin 3 → Equiv.Perm X) :
    DerivedSurface side σ → IdealRealization side :=
  Quot.map (fun p => ⟨p.1.1, p.2⟩) <| by
    rintro ⟨⟨f, i⟩, x⟩ ⟨⟨g, j⟩, y⟩ ⟨k, l, hne, h, hp⟩
    refine ⟨k, l, ?_, congrArg Prod.fst h, hp⟩
    rintro ⟨rfl, rfl⟩
    exact hne (congrArg (fun i => ((f, i), k)) ((σ f k).injective (congrArg Prod.snd h)))

/-- The permutation voltage assignment given by an *ordinary voltage assignment* `c`, which has
values in a group `G`: the sheets are the elements of the group, and the voltage of a side is the
right multiplication by the value of `c`.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358 -/
def ofGroup {G : Type*} [Group G] (c : F → Fin 3 → G) : F → Fin 3 → Equiv.Perm G :=
  fun f k => Equiv.mulRight (c f k)

end Published2.Voltage
