import Canon.Other.Proofs.QuantumInvariant.CyclicExpansion
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# The Laurent polynomial of a coloured banded link

The normalised quantum traces of a coloured banded link, read at all roots of unity of the theory
from a diagram presenting it, form a sequence; the polynomial of the link is that of a cyclic
expansion of this sequence.

## Main definitions

* `Canon.ClosedOrientedManifold.IsTracePolynomial`: the polynomial of a banded link at a colour.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.LinkDiagram

/-- The normalised traces of the marked diagram `D`, every unmarked component having colour `n`,
at the primitive `2p`-th roots for even `p ≥ 6` have a cyclic expansion with polynomial `P`. -/
def IsTracePolynomial (D : LinkDiagram) (S : Finset D.Component) (n : ℕ) (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ t : ℕ → ℂˣ → ℂ,
    (∀ p ≥ 6, Even p → ∀ a : ℂˣ, IsPrimitiveRoot a (2 * p) →
      D.IsNormalisedTrace S n p a (t p a)) ∧ IsCyclicExpansion t P

end Canon.LinkDiagram

namespace Canon.ClosedOrientedManifold

/-- `P` is the polynomial `P_L` associated to the cyclic expansion of the sequence of normalised
traces `tr_p (L, n)` of the banded link `L` in `M`, all its components having colour `n`: the
Laurent polynomial of Definition 1.2, read from a diagram `D` with marked components `S` that
presents `L`.


-/
def IsTracePolynomial (M : ClosedOrientedManifold 3) (L : FramedLink (𝓡 3) M.carrier)
    (D : LinkDiagram) (S : Finset D.Component) (n : ℕ) (P : ℤ[T;T⁻¹]) : Prop :=
  M.IsLinkPresentedBy L D S ∧ D.IsTracePolynomial S n P

end Canon.ClosedOrientedManifold

end
