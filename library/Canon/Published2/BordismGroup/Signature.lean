/-
The signature as a homomorphism on the oriented bordism group.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom

/-!
# The signature homomorphism

Cobordant closed oriented 4-manifolds have the same signature, and the signature of a disjoint
union is the sum of the two signatures.  So the signature is a homomorphism from the oriented
bordism group `Ω₄` to the integers.

## Main definition

* `Published2.BordismGroup.signature`: the homomorphism `Ω₄ → ℤ`.
-/

open BordismPresentation.Signature

noncomputable section

namespace Published2.BordismGroup

/-- The **signature homomorphism** `Ω₄ → ℤ` on the oriented bordism group of 4-manifolds.  It takes
the class of a closed oriented 4-manifold `M` to the signature of `M`, that is the signature of the
intersection form of `M`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.239.
See more: Freed, Bordism: Old and New, Corollary 11.34; Ranicki, Algebraic and Geometric Surgery,
Definition 6.38; Miller, Lectures on Algebraic Topology -/
def signature : BordismB.BordismGroup 4 →+ ℤ :=
  BordismB.BordismGroup.lift (fun M => Manifold.signature 1 M.orientation)
    (fun _ _ h => h.elim signature_eq_of_bordism) signature_sum

end Published2.BordismGroup
