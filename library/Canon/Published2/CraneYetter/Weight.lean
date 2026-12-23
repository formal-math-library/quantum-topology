import Canon.CraneYetter.Invariant

/-!
# The weight of a colouring in the Crane–Yetter state sum

Crane, Kauffman and Yetter colour a triangulation of an oriented 4-manifold with ordered vertices:
the triangles and the tetrahedra carry simple objects of a ribbon category, and every tetrahedron
also carries two basis vectors of coupling spaces.  A colouring has a weight, a product over the
simplices, and the state sum adds up the weights of all colourings.

## Main definitions

* `Published2.CraneYetter.weight k θ S B oT c`: the weight of a colouring `c`.
-/

namespace Published2.CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u w'

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- The **weight** `≪c≫` of a colouring `c` of a triangulation `T` with the signs `oT` on its
4-simplices, its vertices ordered by their numbering, for a ribbon structure `θ`, objects `S a` on
the labels and bases `B` of the spaces of morphisms `S a ⊗ S b ⟶ S c`. It is the product

`N ^ (n₀ - n₁) * ∏_σ dim S(c σ) * ∏_τ (dim S(c τ))⁻¹ * ∏_ξ ‖c, ξ‖`

over the triangles `σ`, the tetrahedra `τ` and the 4-simplices `ξ`. Here `‖c, ξ‖` is the generalised
15j symbol `CraneYetter.fifteenJ`, the value of a closed network that pairs the basis vectors of the
five tetrahedra of `ξ`; `N` is the total dimension `∑_a (dim S a) ^ 2`, with `a` running over the
labels; and the triangulation has `n₀` vertices and `n₁` edges.

See more: crane-kauffman-yetter-state-sum p.20
Convention: the objects `S a` are any family, the source's one simple object in each isomorphism class; `N`, an inverse or a symbol that does not exist takes the default of its definition. -/
noncomputable def weight (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C) {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) (oT : T.Orientation 4)
    (c : CraneYetter.Colouring T.complex.toPreAbstractSimplicialComplex I ι) : k :=
  (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
      ((T.numVertices : ℤ) - (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
    (∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      ribbonScalarDim k θ (S (c.face σ))) *
    (∏ᶠ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      (ribbonScalarDim k θ (S (c.tet τ)))⁻¹) *
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      CraneYetter.fifteenJ k θ S B oT c ξ

end Published2.CraneYetter
