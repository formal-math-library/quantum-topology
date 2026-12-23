import Canon.Lemmas.Links3.FusionCategory.Members
import Canon.Published3.FusionCategory.FSymbolsOfBases

/-!
# The functor from coordinates to a fusion category

The F-symbols of a fusion category `C` in some splitting bases give a fusion category in
coordinates, whose objects are finite families of labels and whose morphisms are matrices. It is the
category `C` again, up to equivalence.

* `Published3.SplittingBases.realize`: the functor from the category in coordinates to `C`.
-/

universe w v u uS

namespace Published3

open CategoryTheory MonoidalCategory Limits

/-- The **functor from coordinates** to a fusion category `C` with splitting bases. It sends a
finite family of labels to the direct sum of the objects `X a` of its members, and a matrix of
scalars to the morphism of the direct sums with these coefficients. If every object of `C` is such a
direct sum, the functor is an equivalence, and it identifies `C` with the category in coordinates.

See more: kitaev-anyons p.97
Convention: the source sends an object of `C` to its coordinates, the spaces of the morphisms from the objects `X a`; this functor goes back. -/
noncomputable def SplittingBases.realize {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [HasFiniteBiproducts C] {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
    [∀ a b c, Decidable (N a b c)] {vacuum : S} (B : SplittingBases k C N vacuum)
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))) :
    (B.fSymbolSystem hB).MatrixCat ⥤ C :=
  FSymbol.chosenTransferFunctor (B.fSymbolSystem hB).memberChoice
    fun Y => B.sumDecomp (FSymbolSystem.Members Y)

end Published3
