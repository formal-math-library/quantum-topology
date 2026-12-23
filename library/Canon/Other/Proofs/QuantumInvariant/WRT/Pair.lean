import Canon.Other.Proofs.QuantumInvariant.WRT.Basic
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# Kauffman bracket invariants of three-manifolds containing framed links

The invariant `⟨M, L⟩` of a closed oriented three-manifold with a framed link in it: the bracket
of a diagram of a surgery link of the manifold together with the link, the surgery components
coloured by the Kirby colour and the others left as they are, normalised by `η` and `κ`.

## Main definitions

* `Canon.LinkDiagram.bhmvKappa p a`, `Canon.LinkDiagram.pairBracket`, `Canon.LinkDiagram.pairValue`;
* `Canon.ClosedOrientedManifold.IsPairValue`: the value of a manifold containing a framed link.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The `i`-th colour of the Kirby colour at level `p`: all colours for even `p`, the even ones
for odd `p`. -/
def bhmvColour (p i : ℕ) : ℕ := if Even p then i else 2 * i

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The multi-bracket `⟨ω, …, ω, 1⟩` of a diagram: the components in `S` are coloured by the Kirby
colour at level `p`, that is `ω_r` for `p = 2r` and `ω'_r` for odd `p = r`, and the others are left
as they are.

-/
def pairBracket (p : ℕ) (S : Finset D.Component) : LaurentPolynomial ℤ :=
  ∑ c : S → Fin ((p - 1) / 2),
    (∏ x, unknotColourValue (bhmvColour p (c x))) *
      D.coloredBracket fun x => if h : x ∈ S then (bhmvColour p (c ⟨x, h⟩) : ℤ) else 1

/-- The constant `κ = η ⟨ω⟩_(U₊)` at level `p` and `A = a`, where `η = (A² - A⁻²) / √(-p)` and
`U₊` is the unknot with framing one.

-/
def bhmvKappa (p : ℕ) (a : ℂˣ) : ℂ :=
  so3Eta p a * bracketEval a (curl.pairBracket p Finset.univ)

/-- The signature of the linking matrix of the components in `S`, with their blackboard
framings. -/
def subSignature (S : Finset D.Component) : ℤ :=
  IntegralForm.signature (D.doubledLinkingMatrix.submatrix (fun x : S => x.1) fun x => x.1)

/-- The invariant `⟨M, L⟩` read from a diagram at level `p` and `A = a`, the components in `S`
being the surgery link and the others the link in the surgered manifold:
`η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω, 1⟩`, with `n` the number and `σ` the signature of the surgery
components.

-/
def pairValue (p : ℕ) (a : ℂˣ) (S : Finset D.Component) : ℂ :=
  so3Eta p a ^ (1 + S.card) * bhmvKappa p a ^ (-(D.subSignature S)) *
    bracketEval a (D.pairBracket p S)

end LinkDiagram

namespace ClosedOrientedManifold

variable (M : ClosedOrientedManifold 3)

/-- `x` is a value of the invariant `⟨M, L⟩` at level `p` and `A = a` of the oriented manifold
containing the framed link `L`: it is read from a diagram of the pair, the marked components
being a surgery presentation of the manifold and the others going to the link.

-/
def IsPairValue (p : ℕ) (a : ℂˣ) (L : FramedLink (𝓡 3) M.carrier) (x : ℂ) : Prop :=
  (3 ≤ p ∧ IsPrimitiveRoot (a : ℂ) (2 * p)) ∧
    ∃ (D : LinkDiagram) (S : Finset D.Component),
      M.IsLinkPresentedBy L D S ∧ x = D.pairValue p a S

end ClosedOrientedManifold

end Canon

end
