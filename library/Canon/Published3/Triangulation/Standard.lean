import Canon.Triangulation.Basic

/-!
# The standard triangulation of a finite simplicial complex

The geometric realisation of a finite simplicial complex is triangulated by the complex itself.

## Main definition

* `Published3.standardTriangulation K`: the triangulation of the realisation of `K` by `K`.
-/

namespace Published3

variable {n : ℕ}

/-- The **standard triangulation** of the geometric realisation of a simplicial complex `K` on the
vertices `0, …, n - 1`: its complex is `K` and its homeomorphism is the identity.

See more: standard textbooks -/
def standardTriangulation (K : AbstractSimplicialComplex (Fin n)) :
    TriangulationB K.stdRealization :=
  .ofHomeomorph K (.refl _)

end Published3
