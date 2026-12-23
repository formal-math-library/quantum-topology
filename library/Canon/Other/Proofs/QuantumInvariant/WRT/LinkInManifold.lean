import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour
import Canon.Other.Proofs.Skein.FramedLink

/-!
# Quantum invariants of banded links in three-manifolds

A banded link in an oriented three-manifold is presented by one diagram in which some components
are marked for surgery and the others go to the link. Colouring the marked components by the Kirby
colour, and dividing by the same sum without the link, gives the normalised trace: the quotient of
the invariants of the manifold with and without the link, in which all framing and normalising
factors of the surgery cancel.

## Main definitions

* `Canon.ClosedOrientedManifold.IsLinkPresentedBy`: diagrams of banded links in a manifold;
* `Canon.LinkDiagram.IsNormalisedTrace`: the quotient `Z_p(M, L) / Z_p(M, ∅)` of a diagram of the
  pair `(M, L)`.
-/

noncomputable section

open scoped Manifold ContDiff
open LaurentPolynomial

namespace Canon

/-- The bracket of a diagram with the components in `S` coloured by the Kirby colour with `N`
colours and every other component `i` by `e_(c i)`, expanded multilinearly. -/
def LinkDiagram.partialKirbyBracket (D : LinkDiagram) (S : Finset D.Component) (N : ℕ)
    (c : D.Component → ℕ) : ℤ[T;T⁻¹] :=
  ∑ f : S → Fin N, (∏ i, unknotColourValue (f i)) *
    D.coloredBracket fun i => if h : i ∈ S then ((f ⟨i, h⟩ : ℕ) : ℤ) else (c i : ℤ)

namespace ClosedOrientedManifold

variable (M : ClosedOrientedManifold 3)

/-- The diagram `D`, with the set `S` of components marked for surgery, presents the banded link
`L` in the oriented manifold: `D` is the projection of a link in `ℝ³ ⊆ S³`, the manifold is the
surgery on its marked part with the blackboard framing, and the gluing map carries the other
components, each with its blackboard field, onto a banded link isotopic to `L`.

-/
def IsLinkPresentedBy (L : FramedLink (𝓡 3) M.carrier) (D : LinkDiagram)
    (S : Finset D.Component) : Prop :=
  ∃ (F : Link) (hF : F.IsGeneric) (strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ)
    (e : D.Component ≃ Fin F.numComponents),
    D.IsProjectionVia F strand ∧ (∀ v, e (D.componentAt v) = (strand v).1) ∧
      ∃ τ ψ σ,
        (F.sublink (S.map e.toEmbedding)).HasTubeFramings τ (fun j =>
          (F.blackboard hF.immersed).framingNumber ((S.map e.toEmbedding).orderEmbOfFin rfl j)) ∧
        (F.sublink (S.map e.toEmbedding)).IsSurgeryGluing M.orientation τ ψ σ ∧
        ∃ L' : FramedLink (𝓡 3) M.carrier, L.IsIsotopic L' ∧
          ∃ ι : Fin L'.numComponents ≃ {i : D.Component // i ∉ S}, ∀ j t,
            L'.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
              ⟨F.curve (e (ι j)) t, (F.blackboard hF.immersed).framing (e (ι j)) t⟩

end ClosedOrientedManifold

/-- `x` is the normalised trace of the marked diagram, its unmarked components coloured by `n ≥ 1`,
at the primitive `2p`-th root of unity `A = a`, for even `p ≥ 4`: the bracket with the marked
components coloured by `ω` and the others by `n`, divided by that with the others erased. For a
diagram presenting the banded link `L` in `M` it is `Z_p(M, L) / Z_p(M, ∅)`, as the normalising
factors of the surgery cancel; for `M = Σ × S¹` it is `tr_p(L, n)`, and `n = 2` gives `tr_p(L)`.

-/
def LinkDiagram.IsNormalisedTrace (D : LinkDiagram) (S : Finset D.Component) (n p : ℕ) (a : ℂˣ)
    (x : ℂ) : Prop :=
  (1 ≤ n ∧ 4 ≤ p ∧ Even p ∧ IsPrimitiveRoot (a : ℂ) (2 * p)) ∧
    bracketEval a (D.partialKirbyBracket S (p / 2 - 1) fun _ => 0) ≠ 0 ∧
    x = bracketEval a (D.partialKirbyBracket S (p / 2 - 1) fun _ => n - 1) /
      bracketEval a (D.partialKirbyBracket S (p / 2 - 1) fun _ => 0)

end Canon

end
