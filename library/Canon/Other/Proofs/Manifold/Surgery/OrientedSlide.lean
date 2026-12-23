import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# Handle slides of ordered oriented links

When the components of a framed link carry labels and directions, a handle slide must say which
component slides over which, and the slid component keeps its direction outside the band.
-/

noncomputable section

namespace Canon.SpatialFramedLink

/-- The component `i` of `A` slides over the component `j` to give `B`, in which the component
`e k` comes from `k`: it is banded to a parallel copy of `j`, and outside the band it runs the
same way as component `i` did. The other components are unchanged, with their directions.


-/
def IsOrientedBandSlide (A B : SpatialFramedLink)
    (e : Fin A.numComponents ≃ Fin B.numComponents) (i j : Fin A.numComponents) : Prop :=
  ∃ ε φ, A.IsBandedAlong B e i j ε φ ∧
    KeepsFraming (φ '' bandCube) (A.curve i) (deriv (A.curve i))
      (B.curve (e i)) (deriv (B.curve (e i)))

end Canon.SpatialFramedLink
