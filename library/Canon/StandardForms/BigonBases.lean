/-
The elements of parallel arcs of the bigon with the height order of the boundary orientation.
-/
import Canon.Skein.Bigon

/-!
# Positively ordered parallel arcs in the bigon

For sequences `η` and `μ` of `n` signs the element `β_{η, μ}` of the stated skein algebra of the
bigon is the class of `n` parallel arcs whose ends are ordered in height, on each edge, by the
boundary orientation `o₊`, and which carry the states `η` on the left edge and `μ` on the right
edge in the order of increasing height. Costantino and Lê's basis `B(o₊)` consists of these
elements for increasing `η` and `μ`.

## Main definitions

* `StandardForms.BigonBases.positiveArcs R r η μ`: the element `β_{η, μ}`.
-/

open scoped Manifold

noncomputable section

namespace StandardForms.BigonBases

/-- The element `β_{η, μ}` of the stated skein algebra of the bigon: the class of the diagram of
`n` parallel arcs from the left edge to the right edge in which the ends on each edge are ordered
in height by the orientation `o₊` of the boundary induced by that of the bigon, with the states
`η` on the left edge and `μ` on the right edge, both listed in the order of increasing height.
Since `o₊` runs down the left edge and up the right edge, the `j`-th lowest end on the right is
that of the `j`-th arc from below and the `j`-th lowest end on the left that of the `j`-th arc
from above. For `η` and `μ` arbitrary the element need not lie in the basis `B(o₊)`.

See more: costantino-le-stated-skein p.28
Convention: the bigon is the strip of `Skein.Bigon.orientation`; both sequences are indexed by height, from the lowest end, and the state `-` is `-1`; `R` is any commutative ring, `r` the square root of `q`. -/
def positiveArcs (R : Type*) [CommRing R] (r : Rˣ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    Skein.StatedSkein Skein.Bigon.orientation R r :=
  Skein.StatedSkein.mk Skein.Bigon.orientation R r
    (Skein.Bigon.arcs.tangle (-1) (fun j => η j.rev) μ)

end StandardForms.BigonBases

end
