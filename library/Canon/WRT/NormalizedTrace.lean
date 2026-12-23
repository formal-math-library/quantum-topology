/-
The normalised trace of a banded link as an element of a cyclotomic field.
-/
import Canon.WRT.LinkTrace
import Mathlib.RingTheory.AdjoinRoot

/-!
# The normalised trace in the field `K_p`

At the level `p = 2r` the invariants of Witten, Reshetikhin and Turaev of a closed oriented
3-manifold with a banded link lie in the cyclotomic field `K_p = ℚ[A]/(φ_{2p}(A))`, where
`φ_{2p}` is the cyclotomic polynomial of index `2p = 4r`.  The normalised trace of a banded link
`L` in `M` is the quotient `tr_p(L) = Z_p(M, L) / Z_p(M, ∅)` of the invariant of `M` with the
link by that of `M` with the empty link.  The source takes `M = Σ × S¹` for a closed surface `Σ`,
where the divisor is the dimension of a space of the theory and so is not zero.

The quotient is given, over any ring and for any root `A` of `φ_{2p}`, by the relation
`WRT.IsLinkTrace`.  Here it is read in the field `K_p` itself, at the class of the variable.

## Main definitions

* `WRT.IsNormalizedTrace r o TK t`: the element `t` of `K_p`, `p = 2r ≥ 6`, is a value of the
  normalised trace `tr_p` of the banded link `TK` in the oriented 3-manifold `(M, o)`.
-/

open scoped Manifold ContDiff
open Polynomial

namespace WRT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : ℕ} {K : Knot.Link (𝓡 3) M k}

/-- The element `t` of the cyclotomic field `K_p = ℚ[A]/(φ_{2p}(A))` is a value of the normalised
trace `tr_p(L) = Z_p(M, L) / Z_p(M, ∅)` of level `p = 2r ≥ 6` of the banded link `L` in the
oriented 3-manifold `(M, o)`, given by the tube `TK` of a link `K` of `M`.

Here `φ_{2p}` is the cyclotomic polynomial of index `2p = 2 (2r)` over the rational numbers, and
the field is `AdjoinRoot` of it.  The class `A` of the variable is invertible there, and `t` is
a trace `WRT.IsLinkTrace` of the banded link at this `A`: the quotient of the invariant of
Witten, Reshetikhin and Turaev of `M` with the link by that of `M` with the empty link, both
computed in `K_p` on a surgery presentation.

See more: marche-santharoubane-asymptotics p.2
See more: marche-santharoubane-asymptotics p.2
Convention: a relation, as `WRT.IsLinkTrace` is one; `p = 2r`, no value unless `r ≥ 3` (the source's `p ≥ 6`); `M` is any oriented 3-manifold (the source's `Σ × S¹` is one); a manifold without a surgery presentation, or in which the divisor is not invertible, has no value; a banded link is a link with a tube. -/
def IsNormalizedTrace (r : ℕ) (o : Manifold.Orientation (𝓡 3) M) (TK : Knot.Tube K)
    (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) : Prop :=
  3 ≤ r ∧
    ∃ A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ) ∧
        IsLinkTrace A r o TK t

end WRT
