import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie
import Mathlib.Algebra.DirectSum.Module

/-!
# The cobordism map of a closed surface

A cobordism from the empty link to itself is a closed oriented surface in `ℝ³ × [0, 1]`. Each of
its movies induces an endomorphism of the Khovanov homology of the empty diagram.
-/

noncomputable section

open scoped DirectSum

namespace Canon.LinkCobordism.Representation

open LinkHomology

variable (R : Type*) [CommRing R] {S : LinkCobordism (Link.unlink 0) (Link.unlink 0)}

/-- `f` is the map `Kh(S)` of the representation `J` of a closed surface `S`: the endomorphism of
the Khovanov homology of the empty diagram that a composite `φ` of the chain maps of the movie
induces. It takes the class of each cocycle `v` of bidegree `(i, j)` to that of `φ v`, in bidegree
`(i, j + d)`, `d` the degree of the movie.


-/
def IsEmptyLinkMap (J : S.Representation)
    (f : (⨁ p : ℤ × ℤ, khovanovHomology R (LinkDiagram.circles 0) p.1 p.2) →+
      (⨁ p : ℤ × ℤ, khovanovHomology R (LinkDiagram.circles 0) p.1 p.2)) : Prop :=
  ∃ (e₀ : (LinkDiagram.circles 0).Relabelling J.first)
    (e₁ : (LinkDiagram.circles 0).Relabelling J.last)
    (φ : (KhovanovGenerator J.first.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator J.last.toUnorientedDiagram → R)),
    J.movie.IsMovieMap R φ ∧
      ∀ (i j : ℤ) (v : khovanovCycles R (LinkDiagram.circles 0) i j),
        ∃ w : khovanovCycles R (LinkDiagram.circles 0) i (j + J.movie.degree),
          relabelChains R e₁ w.1 = φ (relabelChains R e₀ v.1) ∧
            f (DirectSum.of (fun p : ℤ × ℤ => khovanovHomology R (LinkDiagram.circles 0) p.1 p.2)
                (i, j) (Submodule.Quotient.mk v)) =
              DirectSum.of (fun p : ℤ × ℤ => khovanovHomology R (LinkDiagram.circles 0) p.1 p.2)
                (i, j + J.movie.degree) (Submodule.Quotient.mk w)

end Canon.LinkCobordism.Representation

end
