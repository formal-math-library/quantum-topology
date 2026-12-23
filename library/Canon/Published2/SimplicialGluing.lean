/-
A simplicial complex that is glued from two complexes along a common subcomplex.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Gluing simplicial complexes

A simplicial complex that is the union of two subcomplexes is glued from them along their
intersection.  The two parts may be given as complexes of their own, with an embedding.

## Main definitions

* `Published2.SimplicialGluing.IsGluing j₁ j₂ K₁ K₂ A K`: the complex `K` is glued from `K₁` and
  `K₂` along `A`.
-/

namespace Published2.SimplicialGluing

/-- The simplicial complex `K` is **glued** from the simplicial complexes `K₁` and `K₂` along `A`,
by means of the embeddings given by the injective maps `j₁` and `j₂` of vertices: `K` is the union
of the subcomplexes that are the images of `K₁` and `K₂`, and `A` is the intersection of these
subcomplexes.

Original citation: Munkres, Elements of Algebraic Topology.
See more: Adamaszek, Adams, Gasparovic, Gommel, Purvine, Sazdanovic, Wang, Wang, Ziegelmeier, On
homotopy types of Vietoris–Rips complexes of metric gluings, arXiv:1712.06224 -/
def IsGluing {V₁ V₂ V : Type*} [DecidableEq V] (j₁ : V₁ ↪ V) (j₂ : V₂ ↪ V)
    (K₁ : PreAbstractSimplicialComplex V₁) (K₂ : PreAbstractSimplicialComplex V₂)
    (A K : PreAbstractSimplicialComplex V) : Prop :=
  K₁.map j₁ ⊔ K₂.map j₂ = K ∧ K₁.map j₁ ⊓ K₂.map j₂ = A

end Published2.SimplicialGluing
