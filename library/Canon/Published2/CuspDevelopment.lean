/-
The developing image of the cusp triangles along a peripheral loop, and its translation.
-/
import Canon.KnotResurgence.CuspLoop

/-!
# Developing the cusp along a loop

The truncation triangles of an ideal triangulation with given shapes are triangles of the plane, up
to similarity.  Along a loop on the cusp they can be laid out in the plane one after the other, each
next to the previous one.  After one turn the first triangle comes back, moved by the holonomy of
the loop. For a Euclidean cusp this is a translation.

## Main definitions

* `Published2.CuspDevelopment.IsCuspTriangle z a D`: a triangle of the plane has the shape of the
  truncation triangle at the vertex `a` of an ideal tetrahedron with the shape `z`.
* `Published2.CuspDevelopment.IsDevelopment z L D`: the triangles `D 0, D 1, …` of the plane are the
  developing image of the triangles of the loop `L`, for the shapes `z`.
* `Published2.CuspDevelopment.IsTranslation z L D w`: in this developing image the loop `L` acts as
  the translation by the complex number `w`.
-/

namespace Published2.CuspDevelopment

open TuraevViro GluedTetrahedra UpperHalfSpace

/-- The points `D b` of the plane, for the three vertices `b ≠ a`, are the corners of a triangle
similar to the **truncation triangle** at the vertex `a` of an ideal tetrahedron with the shape `z`.
The corner `D b` lies on the edge `{a, b}`, and the parameter of this edge is the quotient of the
two sides at the corner.

See more: purcell-hyperbolic-knot-theory p.82
See more: purcell-hyperbolic-knot-theory p.86
Convention: the triangle is seen from the ideal vertex `a`, for the orientation given by the numbering of the vertices; the point `D a` is not used; any shape but `0` and `1` is allowed, so the triangle may be flat or reversed. -/
structure IsCuspTriangle (z : ℂ) (a : Fin 4) (D : Fin 4 → ℂ) : Prop where
  /-- The three corners are distinct. -/
  injOn : Set.InjOn D {a}ᶜ
  /-- The quotient of the two sides at each corner is the parameter of the edge on which it lies. -/
  side (π : Equiv.Perm (Fin 4)) : π 0 = a → Equiv.Perm.sign π = 1 →
    D (π 3) - D (π 1) =
      edgeParameters z (leadingEdge π).parameterIndex * (D (π 2) - D (π 1))

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The triangles of the plane with the corners `D k b` are a **developing image** of the truncation
triangles that the loop `L` crosses, for the shapes `z` of the tetrahedra: the triangle `D k` has
the shape of the triangle crossed at the step `k`, and it has the side through which the loop leaves
it in common with the next one.

See more: purcell-hyperbolic-knot-theory p.86
See more: purcell-hyperbolic-knot-theory p.89
Convention: the loop is run through again and again, so that `D (L.n + 1)` is the first triangle after one turn; meant for oriented triangulations, where neighbours lie on different sides of their common side. -/
structure IsDevelopment (z : T.Tet → ℂ) (L : T.CuspLoop) (D : ℕ → Fin 4 → ℂ) : Prop where
  /-- The triangles have the right shapes. -/
  isCuspTriangle (k : ℕ) :
    let s := L.step (Fin.ofNat (L.n + 1) k)
    IsCuspTriangle (z s.1) (s.2 0) (D k)
  /-- Each triangle is next to the previous one. -/
  glue (k : ℕ) (b : Fin 4) :
    let s := L.step (Fin.ofNat (L.n + 1) k)
    b ≠ s.2 0 → b ≠ s.2 3 → D (k + 1) (T.gluingPerm s.1 (s.2 3) b) = D k b

/-- In the developing image `D` of its triangles the holonomy of the peripheral loop `L` is the
**translation** by the complex number `w`: after one turn the first triangle comes back translated
by `w`.

See more: purcell-hyperbolic-knot-theory p.87
Convention: the scale and the direction of `w` are those of the triangle `D 0`; a loop whose holonomy turns or scales the triangle has no translation. -/
def IsTranslation (z : T.Tet → ℂ) (L : T.CuspLoop) (D : ℕ → Fin 4 → ℂ) (w : ℂ) : Prop :=
  IsDevelopment z L D ∧ ∀ b ≠ (L.step 0).2 0, D (L.n + 1) b = D 0 b + w

end Published2.CuspDevelopment
