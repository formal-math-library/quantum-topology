import Canon.Triangulation.TwistedBoundary
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# The boundary matrices of a covering of a triangulated space

Let `X` be a space with a finite triangulation, and `β` a homomorphism from its fundamental group
to a group `G`.  The simplices of the covering of `X` with group `G` that belongs to `β` lie over
those of `X`, and `G` permutes the simplices over a given one simply transitively.  One lift of
every simplex of `X` is therefore a basis of the chains of the covering over the group ring
`ℤ[G]`, and the boundary operator becomes a matrix with entries in `ℤ[G]`.

## Main definitions

* `Published3.coveringBoundary T β γ n`: the matrix of the boundary operator from the
  `(n + 1)`-chains to the `n`-chains of the covering, for the lifts given by `γ`.
-/

namespace Published3

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {G : Type*} [Group G]

/-- The boundary matrix over the group ring `ℤ[G]` of a covering of the triangulated space `X`,
namely of the covering with group `G` that belongs to the homomorphism `β` from the fundamental
group to `G`: the matrix of the boundary operator from the `(n + 1)`-chains to the `n`-chains of
the covering, in the bases given by one lift of every simplex of `X`.

Rows are indexed by the `n`-simplices and columns by the `(n + 1)`-simplices of `X`.  With `q̃` for
the lift of the simplex `q`, and `f̃ i` for the lift of the face of `q` opposite its `i`-th vertex,
counted from `0` in increasing order,

`∂ q̃ = ∑ i, (-1) ^ i • f̃ i * β (g i)`,

where `g i` is the class `TriangulationB.edgeLoop` of the edge from the least vertex of `q` to the
least vertex of that face.  It is `1` for `i ≥ 1`, so that only the face opposite the least vertex
is moved by an element of `G`.

The family `γ` of classes of paths from the base point gives the lifts: a simplex is lifted through
the end of the lift of the path that `γ` gives to its least vertex.  The covering is connected when
`β` is onto.

See more: friedl-vidussi-survey-twisted-alexander p.4
See more: turaev-surgery-formula-torsions-sw p.15
Convention: cells are the simplices of a finite triangulation, oriented by the order of vertices; rows are targets, columns sources; Mathlib's π₁ product `p * q` runs `q` first: G acts from the right, the lift of a loop ℓ ends at the lifted base point moved by `β ℓ`, entries stand right of lifted simplices. -/
noncomputable def coveringBoundary (T : TriangulationB X) (β : FundamentalGroup X x₀ →* G)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Matrix (T.Simplex n) (T.Simplex (n + 1)) (MonoidAlgebra ℤ G) :=
  Matrix.of fun p q => ∑ i : Fin (n + 2),
    if q.face i = p then
      MonoidAlgebra.single (β (T.edgeLoop γ (q.vertex 0) (p.vertex 0))) ((-1) ^ (i : ℕ))
    else 0

end Published3
