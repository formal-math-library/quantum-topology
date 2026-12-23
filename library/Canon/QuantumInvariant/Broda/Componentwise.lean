/-
The generalized Broda invariant of an oriented 4-manifold with several components.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.QuantumInvariant.Broda

/-!
# The generalized Broda invariant of a manifold with several components

The generalized Broda invariant of Crane, Kauffman and Yetter is the value of a presentation of
a 4-manifold by a framed link with dotted components, and a manifold with such a presentation
is connected.  A closed oriented 4-manifold with several components has the product of the
invariants of its components; this is the invariant that Proposition 6.2 of the source
computes, for a category with trivial centre, from the signature, which is additive over the
components.

## Main definitions

* `Broda.IsComponentwiseInvariant k θ x W o z`: the scalar `z` is the product of the
  generalized Broda invariants of the connected components of the oriented manifold `(W, o)`.
-/

universe w v u

namespace Broda

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the generalized Broda invariant of the oriented 4-manifold `(W, o)`, which
may have any finite number of connected components: the product of the generalized Broda
invariants of the components.

This means: `C` with `θ` is 4-conformed; `x ^ 2 = b`; the subsets of `W` that are connected,
open and closed are finitely many; each of them, an open subset `U` of `W` with the
orientation that `o` induces on it, has a generalized Broda invariant `v U` in the sense of
`Broda.IsInvariant`, the value of a presentation of `U` by a framed link with dotted
components; and `z` is the product of the scalars `v U`.  The connected, open and closed
subsets of a manifold are its connected components.  The handlebody of a framed link with
dotted components has one 0-handle, so it is connected, and so is this handlebody closed up by
3-handles and a 4-handle: on a connected manifold the relation is `Broda.IsInvariant`, the
invariant of the source.  The empty manifold has the invariant `1`, the empty product.

See more: crane-kauffman-yetter-state-sum p.33
Convention: the source's manifolds are connected; on several components the invariant is taken multiplicative, the product over the components, each with the induced orientation, and `1` on the empty manifold; as in `Broda.IsInvariant`, no `z` unless `C` is 4-conformed and `x ^ 2 = b`.
-/
def IsComponentwiseInvariant (θ : 𝟭 C ≅ 𝟭 C) (x : k) (W : Type*) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I 1 W] (o : Manifold.Orientation I W) (z : k) : Prop :=
  TensorCat.IsFourConformed k θ ∧ x ^ 2 = TensorCat.hopfValue k θ ∧
    ∃ (s : Finset (TopologicalSpace.Opens W)) (v : TopologicalSpace.Opens W → k),
      (∀ U : TopologicalSpace.Opens W,
        U ∈ s ↔ IsConnected (U : Set W) ∧ IsClosed (U : Set W)) ∧
      (∀ U ∈ s, IsInvariant k θ x U (o.restrictOpens U) (v U)) ∧
      z = ∏ U ∈ s, v U

end Broda
