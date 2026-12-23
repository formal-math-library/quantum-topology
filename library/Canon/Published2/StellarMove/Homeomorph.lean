/-
The realisation of a stellar subdivision.
-/
import Canon.Published2.SimplicialRealization
import Canon.SimplicialComplex.Stellar

/-!
# The homeomorphism of a stellar subdivision

The geometric realisation of a stellar subdivision of a simplicial complex is homeomorphic to the
realisation of the complex: the new vertex lies at the barycentre of the subdivided simplex.

## Main definitions

* `Published2.StellarMove.IsCanonicalHomeomorph h`: this describes the homeomorphism `h`.
-/

namespace Published2.StellarMove

/-- Let `h` be a homeomorphism from the geometric realisation of the stellar subdivision of the
complex `K` on the simplex `s`, with the new vertex `a`, onto the realisation of `K`.  It is the
**canonical** one if it is linear on every simplex, sends the vertex `a` to the barycentre of `s`
and fixes the other vertices.  So the weight of `a` is shared equally by the vertices of `s`, in
addition to the weights that they have.

See more: standard textbooks -/
def IsCanonicalHomeomorph {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    {s : Finset V} {a : V}
    (h : SimplicialRealization (K.stellarSubdivisionB s a) ≃ₜ SimplicialRealization K) : Prop :=
  ∀ y v, (h y).1.weights v =
    (if v = a then 0 else y.1.weights v) + if v ∈ s then y.1.weights a / s.card else 0

end Published2.StellarMove
