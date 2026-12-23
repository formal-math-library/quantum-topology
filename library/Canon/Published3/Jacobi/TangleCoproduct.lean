import Canon.Lemmas.Jacobi.SplitMap

/-!
# The coproduct of Jacobi diagrams on a skeleton

The graph of a Jacobi diagram on a skeleton `X`, without the skeleton, falls into connected
components. Every set of components gives two diagrams on `X`: one with these components and one
with the others. The sum of the tensor products of the two, over all sets of components, is the
coproduct of the diagram. It makes the space of diagrams on `X` a coalgebra for every skeleton.

## Main definitions

* `Published3.tangleCoproduct k κ hκ`: the coproduct of the space of diagrams on a skeleton whose
  components have the kinds `κ`.
-/

noncomputable section

namespace Published3

open Jacobi TensorProduct

/-- The **coproduct** `δ` of the space `C(X)` of Jacobi diagrams on a skeleton `X` over `k`: the
linear map to the tensor square of `C(X)` that sends the class of a diagram `D` to the sum, over all
sets `J` of connected components of the graph of `D` without the skeleton, of the class of `D_J`
tensor the class of `D_J'`. Here `D_J` is the diagram on `X` with the components in `J` only, and
`D_J'` the diagram with the other components; the legs that are left keep their order along every
component of `X`. The components of `X` are the sites `S`, of the kinds `κ`.

The sum is written over the colourings of the vertices of the graph with two colours that are
constant along the edges; such a colouring is the same as the set `J` of the components of the first
colour.

Convention: the components of `X` are intervals and circles; as a generalisation a site may also be a free colour without link relations, so that open diagrams are included.

See more: cdm-vassiliev-book p.158 -/
def tangleCoproduct (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ ⊗[k] TangleSpace k κ :=
  TangleSpace.splitMap hκ (TensorProduct.mk k (TangleSpace k κ) (TangleSpace k κ))

end Published3
