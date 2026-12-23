import Canon.Other.Proofs.QuantumInvariant.WRT.Pair
import Canon.Other.Proofs.TQFT.UniversalConstruction
import Canon.Other.Proofs.TQFT.Weighted.LinkedBordism

/-!
# The universal construction from the Kauffman bracket invariant

The invariant `θ_p` of a closed weighted manifold containing a framed link is the product of the
invariants of its components times `κ` to the power of the weight. The universal construction
turns an invariant of closed linked bordisms into a vector space for each surface with a
Lagrangian: the formal combinations of the bordisms it bounds, modulo those that pair to zero with
all bordisms back to the empty surface.

## Main definitions

* `Canon.LinkedBordism.IsThetaValue`: the value of `θ_p` on a closed linked bordism;
* `Canon.bhmvSpace θ S`, with `bhmvSpace.vector θ x`;
* `Canon.LinkedBordism.join`: two bordisms from the empty surface side by side.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

namespace LinkedBordism

/-- `x` is a value of `θ_p` at `A = a` on a closed linked bordism `W`: the manifold is decomposed
by orientation-preserving embeddings into closed connected manifolds containing the parts of the
link, and `x` is `κ` to the power of the weight times the product of their invariants.

-/
def IsThetaValue (p : ℕ) (a : ℂˣ) (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (x : ℂ) : Prop :=
  ∃ (n : ℕ) (M : Fin n → ClosedOrientedManifold 3) (f : ∀ i, (M i).carrier → W.bordism.carrier)
    (L : ∀ i, FramedLink (𝓡 3) (M i).carrier) (v : Fin n → ℂ),
    (∀ i, ConnectedSpace (M i).carrier ∧ Function.Injective (f i) ∧
      IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞ (f i) ∧
      IsOrientationPreserving (M i).orientation W.bordism.orientation (f i)) ∧
    Pairwise (Function.onFun Disjoint fun i => range (f i)) ∧
    (⋃ i, range (f i)) = univ ∧
    (⋃ i, tangentMap (𝓡 3) (collarModel 2) (f i) '' (L i).support) = W.link.support ∧
    (∀ i, (M i).IsPairValue p a (L i) (v i)) ∧
    x = LinkDiagram.bhmvKappa p a ^ W.weight * ∏ i, v i

variable {S S' : ExtendedSurface}

/-- The diffeomorphism from the empty surface to two copies of it. -/
def emptyDouble : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ExtendedSurface.empty.disjointUnion ExtendedSurface.empty).surface.carrier :=
  (Diffeomorph.sumEmpty (𝓡 2) (ClosedOrientedManifold.empty 2).carrier ∞).symm

/-- Two bordisms from the empty surface side by side, as a bordism from the empty surface to the
disjoint union of their targets.

-/
def join (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism ExtendedSurface.empty S') :
    LinkedBordism ExtendedSurface.empty (S.disjointUnion S') :=
  (cylinder emptyDouble fun z => isEmptyElim z).comp (x.sum y)

end LinkedBordism

/-- The vector space of a surface with a Lagrangian that the universal construction makes from an
invariant `θ` of closed linked bordisms: the formal combinations of the linked bordisms from the
empty surface to it, modulo those whose composites with every linked bordism back to the empty
surface have invariant zero.

-/
def bhmvSpace (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)
    (S : ExtendedSurface) : Type 1 :=
  universalSpace fun (y : LinkedBordism S ExtendedSurface.empty)
    (x : LinkedBordism ExtendedSurface.empty S) => θ (x.comp y)

instance bhmvSpace.instAddCommGroup
    (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ) (S : ExtendedSurface) :
    AddCommGroup (bhmvSpace θ S) :=
  Submodule.Quotient.addCommGroup _

instance bhmvSpace.instModule
    (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ) (S : ExtendedSurface) :
    Module ℂ (bhmvSpace θ S) :=
  Submodule.Quotient.module _

/-- The vector that a linked bordism from the empty surface gives, `Z(M, L)`.
-/
def bhmvSpace.vector (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)
    {S : ExtendedSurface} (x : LinkedBordism ExtendedSurface.empty S) : bhmvSpace θ S :=
  universalSpace.vector _ x

end Canon

end
