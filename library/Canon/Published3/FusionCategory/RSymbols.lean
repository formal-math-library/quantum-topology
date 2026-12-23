import Canon.Published3.FusionCategory.SplittingBases
import Canon.TensorCat.RSymbol

/-!
# The R-symbols of a braided fusion category in splitting bases

In a braided fusion category without fusion multiplicities the exchange of two particles carries
the basis vector of a splitting space to a multiple of a basis vector. The scalars are the
R-symbols.

* `Published3.SplittingBases.HasRSymbols`: given scalars are the R-symbols of the braiding.
-/

universe w v u uS

namespace Published3

open CategoryTheory MonoidalCategory

/-- The scalars `R` are the **R-symbols** of a braided fusion category in the splitting bases `B`:
the exchange of the particles `a` and `b` carries the basis vector of the splitting space
`V_c^{ab}` to the basis vector of `V_c^{ba}` multiplied by `R a b c`.

See more: koenig-kuperberg-reichardt-tv-codes p.27
Convention: the category need not be unitary; where `c` does not occur in the product of `a` and `b` both vectors are zero, and `R a b c` is any scalar. -/
def SplittingBases.HasRSymbols {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop} {vacuum : S}
    (B : SplittingBases k C N vacuum) (R : S → S → S → k) : Prop :=
  ∀ a b c, TensorCat.rSymbol k (B.X a) (B.X b) (B.X c) (B.v a b c) = R a b c • B.v b a c

end Published3
