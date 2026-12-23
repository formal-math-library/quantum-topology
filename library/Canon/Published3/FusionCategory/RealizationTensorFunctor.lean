import Canon.Published3.FusionCategory.RealizationFunctor

/-!
# The tensor functor from coordinates to a fusion category

* `Published3.SplittingBases.realizeMonoidal`: the functor from coordinates to a fusion category
  with splitting bases is a tensor functor. -/

universe w v u uS

namespace Published3

open CategoryTheory MonoidalCategory Limits

/-- The **tensor structure of the functor from coordinates** to a fusion category with splitting
bases. The splitting bases fix an isomorphism of `X a ⊗ X b` with the sum of the objects `X c`, for
the labels `c` that occur in the product of `a` and `b`, and the category in coordinates has the
tensor product and the associator that are transported along these isomorphisms. They are the
isomorphisms from the product of the images of two objects to the image of their product. The
isomorphism from the unit object to the image of the unit object is that with the object of the
vacuum label.

See more: egno-tensor-categories p.94
See more: egno-tensor-categories p.56
See more: kitaev-anyons p.99
See more: kitaev-anyons p.101 -/
@[instance_reducible]
noncomputable def SplittingBases.realizeMonoidal {k : Type w} [CommRing k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [HasFiniteBiproducts C] {S : Type uS} [Fintype S] [DecidableEq S]
    {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)] {vacuum : S}
    (B : SplittingBases k C N vacuum) (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))) :
    (B.realize hB).Monoidal :=
  (FSymbol.chosenTransferFunctorCoreMonoidal (B.fSymbolSystem hB).memberChoice
    (fun Y => B.sumDecomp (FSymbolSystem.Members Y))
    (FusionMat.realization_fSymbol (B.fSymbolSystem hB).coherent)
    (B.fSymbolSystem hB).standardBases.isUnital B.isUnital).toMonoidal

end Published3
