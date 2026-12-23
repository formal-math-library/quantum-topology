/-
The reflection of a decorated cobordism, after Blanchet, Costantino, Geer and Patureau-Mirand.
-/
import Canon.Bordism.Reverse
import Canon.CGP.DecoratedCobordism

/-!
# The reflection of a decorated cobordism

A decorated cobordism drawn in space can be reflected in a horizontal plane.  The image, with all
edges of its ribbon graph run backwards, goes in the other direction: a decorated cobordism from `S`
to `S'` becomes one from `S'` to `S`.  Up to diffeomorphism it is the old manifold with the opposite
orientation, the same parametrisation of the boundary and the same cohomology class.

The two bases of a coupon exchange their roles, so its colour has to be replaced by a morphism the
other way.  The coupons of the source are coloured by the canonical isomorphisms between products of
invertible modules, and the new colour is the inverse isomorphism.

The notion is a relation between representatives, like the diffeomorphism and the gluing of
decorated cobordisms, and speaks of the figure of a ribbon graph in its bordism and not of the
drawings that present it.

## Main definitions

* `Published5.DecoratedCobordism.reversedFigure F`: the figure `F` of a ribbon graph in a 3-manifold
  with all its edges run backwards.
* `Published5.DecoratedCobordism.IsReflection M M'`: the decorated cobordism `M'` is a reflection of
  `M`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace Published5.DecoratedCobordism

open CGP

variable {r : ℕ}

/-- The reflection of the unit square in its horizontal middle line.  It exchanges the bottom base
and the top base. -/
def exchangeBases (q : unitSquare) : unitSquare :=
  ⟨((q : ℝ × ℝ).1, 1 - (q : ℝ × ℝ).2), q.2.1, sub_nonneg.2 q.2.2.2, sub_le_self _ q.2.2.1⟩

/-- The figure `F` of a ribbon graph in a 3-manifold `X`, with all its edges run backwards.

The points of the ribbons keep their places, their framing vectors and their colours, and the
tangent vector at each of them is replaced by the opposite vector.  A coupon keeps its place, its
two bases are exchanged, and its colour, an isomorphism, is replaced by the inverse isomorphism.
Coupons with other colours are left out; a figure with such a coupon is not reversed below. -/
def reversedFigure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (F : ManifoldFigure r X) : ManifoldFigure r X :=
  ((fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' F.1,
    {w | ∃ (q : unitSquare → X) (V W : WeightModuleB r) (e : V ≅ W),
      (q, Arrow.mk e.hom) ∈ F.2 ∧ w = (q ∘ exchangeBases, Arrow.mk e.inv)})

variable [NeZero r] {S S' : DecoratedSurface r}

/-- The decorated cobordism `M'` from `S'` to `S` is a **reflection** of the decorated cobordism `M`
from `S` to `S'`: it is `M` with the opposite orientation, with all edges of the ribbon graph run
backwards, read in the other direction.

Every coupon of `M` is coloured by an isomorphism, and there is a diffeomorphism `ψ` from the
manifold of `M` to the manifold of `M'` which

* reverses the orientation and carries the collars of the ends `S` and `S'` of `M` to those of the
  ends `S` and `S'` of `M'` near the boundary;
* carries the ribbon graph of `M`, with all its edges run backwards and the inverse colours on its
  coupons, onto the ribbon graph of `M'`, as coloured ribbon graphs;
* pulls the cohomology class of `M'` back to the class of `M`;

and the weight of `M'` is minus the weight of `M`.

See more: bcgp-non-semisimple-tqft p.10
See more: bcgp-non-semisimple-tqft p.27
See more: bcgp-non-semisimple-tqft p.42
Convention: as on p.27, only for graphs whose coupons are isomorphisms, each replaced by its inverse and not by a dual morphism: there the identity `σ^k ⊗ σ^l → σ^{k+l}` by the identity the other way; a relation between representatives; the weight, a signature, changes its sign (on p.27 it is 0). -/
def IsReflection (M : DecoratedCobordism S S') (M' : DecoratedCobordism S' S) : Prop :=
  (∀ w ∈ M.graph.figure.2, IsIso w.2.hom) ∧
  ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
    IsBordismEquiv M.toBordismB.reverse M'.toBordismB ψ ∧
    ((reversedFigure M.graph.figure).map ψ).IsSame M'.graph.figure ∧
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass M'.cohomologyClass ∧
    M'.weight = -M.weight

end Published5.DecoratedCobordism
