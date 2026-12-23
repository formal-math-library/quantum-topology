/-
The operators of diffeomorphisms of standard handlebodies on their state space.
-/
import Canon.Export.TQFT.StandardStateSpace

/-!
# The operator of a diffeomorphism of the handlebodies

An orientation-preserving diffeomorphism of the standard handlebodies carries framed links to framed
links.  The mapping class of the boundary surface that it gives acts on the state space of
Blanchet, Habegger, Masbaum and Vogel in the same way on the vectors of links.

## Main definitions

* `Published2.BHMV.IsHandlebodyOperator φ T`: the endomorphism `T` of the state space is induced by
  the diffeomorphism `φ` of the handlebodies.
-/

open scoped Manifold ContDiff

namespace Published2.BHMV

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- The endomorphism `T` of the Blanchet–Habegger–Masbaum–Vogel space of the surface that bounds the
standard handlebodies is **induced by the diffeomorphism** `φ` of the handlebodies: `φ` preserves
the orientation, and `T` sends the vector of every framed link `L` of the handlebodies to that of
its image `φ (L)`.  So `T` is the action on the state space of the mapping class of the boundary
surface that extends over the handlebodies by `φ`.

See more: gmw-integral-bases-tqft p.8
See more: standard textbooks
Convention: a relation between `φ` and `T`, which the vectors of framed links determine; the automorphism of the state space is the case of an invertible `T`, whose inverse is induced by the inverse of `φ`; `φ` is given on the open handlebodies; several handlebodies, any ring and unit `A`. -/
def IsHandlebodyOperator
    (φ : Export.standardHandlebodies genera ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Export.standardHandlebodies genera)
    (T : Module.End R (Export.StandardStateSpace genera R A)) : Prop :=
  (Export.standardHandlebodiesOrientation genera).Preserves
      (Export.standardHandlebodiesOrientation genera) φ ∧
    ∀ L L' : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies genera),
      (L' : Set (Export.standardHandlebodies genera)) =
        φ '' (L : Set (Export.standardHandlebodies genera)) →
      T (Export.StandardStateSpace.ofLink R A L) = Export.StandardStateSpace.ofLink R A L'

end Published2.BHMV
