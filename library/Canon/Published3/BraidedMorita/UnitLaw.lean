import Canon.BraidedDualizability.CentralAdjunction

/-!
# The unit laws of the composition of central algebras

The 1-morphisms of the Morita 4-category of braided tensor categories are the central algebras. The
identity of a braided tensor category `A` is `A` itself, as the regular central algebra, and the
composite of `C` with an identity is `C` again. As composites are given by presentations, the two
unit constraints are presentations of `C` as such a composite.

## Main definitions

* `Published3.CentralAlgebra.IsLeftUnitor l`: `l` presents `C` as `A ⊠_A C` by the left action.
* `Published3.CentralAlgebra.IsRightUnitor r`: `r` presents `C` as `C ⊠_B B` by the right action.
-/

namespace Published3.CentralAlgebra

open PrTensor

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C : CentralAlg A B}

/-- **The left unit law** of the composition of central algebras. A presentation `l` of the
`A`–`B`-central algebra `C` as the composite `A ⊠_A C` of the identity of `A` with `C` is the left
unit constraint: there are isomorphisms `𝟙 ⊠ c ≅ c`, natural in `c` and monoidal, under which the
central functor of the composite becomes the central functor `F` of `C` by
`a ⊠ F (𝟙 ⊠ b) ≅ 𝟙 ⊠ (F (a ⊠ 𝟙) ⊗ F (𝟙 ⊠ b)) ≅ F (a ⊠ b)`, where `a` is moved by the balancing.

See more: standard notion (unit constraint of the Morita category of braided tensor categories) -/
def IsLeftUnitor (l : CentralAlg.Composite (CentralAlg.regular A) C C) : Prop :=
  BraidedDualizability.IsLeftUnitComposite l

/-- **The right unit law** of the composition of central algebras. A presentation `r` of the
`A`–`B`-central algebra `C` as the composite `C ⊠_B B` of `C` with the identity of `B` is the right
unit constraint: there are isomorphisms `c ⊠ 𝟙 ≅ c`, natural in `c` and monoidal, under which the
central functor of the composite becomes the central functor `F` of `C` by
`F (a ⊠ 𝟙) ⊠ b ≅ (F (a ⊠ 𝟙) ⊗ F (𝟙 ⊠ b)) ⊠ 𝟙 ≅ F (a ⊠ b)`, where `b` is moved by the balancing.

See more: standard notion (unit constraint of the Morita category of braided tensor categories) -/
def IsRightUnitor (r : CentralAlg.Composite C (CentralAlg.regular B) C) : Prop :=
  BraidedDualizability.IsRightUnitComposite r

end Published3.CentralAlgebra
