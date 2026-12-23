import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Surfaces glued from ideal triangles

Ideal triangles that are glued along their sides form a surface, and these triangles triangulate it.

## Main definitions

* `Published2.IdealGluing.triangulation side`: the glued surface with the triangulation by its
  triangles.
-/

namespace Published2.IdealGluing

open Surface

variable {F E : Type*} [Finite F]

/-- **The triangulation of a surface glued from ideal triangles.** The sides of finitely many ideal
triangles are labelled by edges, `side f k` being the label of the side `k` of the triangle `f`.
Every edge is the label of one side or of two, and two sides with the same label are glued. The
resulting surface has an ideal triangulation with the given triangles as its faces.

See more: fkl-unicity p.16
Convention: the surface is the quotient space itself, so the homeomorphism that belongs to an ideal triangulation is the identity. Glued sides have opposite directions. In the source every side is glued to another one; here sides may stay free, and they form the boundary. -/
def triangulation (side : F → Fin 3 → E) (hsurj : ∀ e, ∃ f k, side f k = e)
    (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) : IdealTriangulation (IdealRealization side) F E :=
  .ofSide side hsurj hle

end Published2.IdealGluing
