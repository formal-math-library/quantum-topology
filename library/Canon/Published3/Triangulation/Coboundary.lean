/-
The change of a colouring of an H-triangulation by a coboundary.
-/
import Canon.RelativeModular.Spherical.HTriangulation

/-!
# Adding a coboundary to a colouring

A function `c` of the vertices of an H-triangulation with values in the group `G` is a 0-cochain.
Its coboundary gives the edge from `v` to `w` the value `c w - c v`. Added to a `G`-colouring it
gives another colouring, which represents the same cohomology class.

## Main definition

* `Published3.HTriangulation.addCoboundary Φ c`: the colouring `Φ + δc`.
-/

namespace Published3.HTriangulation

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {L : Set M}

/-- The vertex `a` of the tetrahedron `t`, as a vertex of the triangulation. -/
def vertex (H : HTriangulation M L) (t : H.tri.Tet) (a : Fin 4) : H.tri.Vertex :=
  Quot.mk _ ⟨(t, a), H.quasiRegular.1 t a⟩

/-- Glued vertices of tetrahedra are one vertex of the triangulation. -/
theorem vertex_perm (H : HTriangulation M L) (f : H.tri.Face) {a : Fin 4}
    (ha : a ≠ (H.tri.side (f, false)).2) :
    vertex H (H.tri.side (f, true)).1 (H.tri.perm f a) = vertex H (H.tri.side (f, false)).1 a :=
  (Quot.sound ⟨f, rfl, ha, rfl⟩).symm

variable {H : HTriangulation M L} {G : Type*} [AddCommGroup G]

/-- The colouring `Φ + δc` obtained from the `G`-colouring `Φ` of an H-triangulation by **adding the
coboundary** of the 0-cochain `c`, a function of the vertices: the edge from the vertex `v` to the
vertex `w`, which has the value `Φ(vw)`, gets the value `Φ(vw) + c(w) - c(v)`.

See more: gpt-modified-6j-symbols p.27 -/
def addCoboundary (Φ : H.Colouring G) (c : H.tri.Vertex → G) : H.Colouring G where
  value t a b := Φ.value t a b + (c (vertex H t b) - c (vertex H t a))
  value_perm f a b ha hb := by
    rw [Φ.value_perm f a b ha hb, vertex_perm H f ha, vertex_perm H f hb]
  value_add t a b d := by
    rw [Φ.value_add t a b d]
    abel

end Published3.HTriangulation
