import Canon.Lemmas.PrTensor.Bimodule
import Canon.PrTensor.InducedFunctor
import Canon.TensorCat.BimoduleAssociator

/-!
# The constraints of the composition of bimodule categories

Bimodule categories over tensor categories are composed by the relative Deligne–Kelly tensor
product. The composition is associative and has the tensor categories as units, up to equivalences
that are known on pure tensors. The composites are given by presentations, so the equivalences are
described by relations.

## Main definitions

* `Published2.BimoduleProduct.IsAssociator`: the associativity equivalence.
* `Published2.BimoduleProduct.IsLeftUnitor`, `Published2.BimoduleProduct.IsRightUnitor`: the unit
  equivalences.
-/

namespace Published2.BimoduleProduct

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {A B C D : TensCat k}

/-- Let `M`, `N` and `K` be bimodule categories that can be composed, let `X` be presented as
`(M ⊠ N) ⊠ K`, by way of `P = M ⊠ N`, and `Y` as `M ⊠ (N ⊠ K)`, by way of `Q = N ⊠ K`. The bimodule
functor `a` from `X` to `Y` is the **associator** if it takes `(m ⊠ n) ⊠ x` to `m ⊠ (n ⊠ x)`, up to
isomorphisms that are natural and compatible with the balancings and with the outer actions.

See more: standard notion (associativity equivalence of the relative tensor product of bimodule categories)
Convention: tensor categories are locally presentable, as in the work of Brochier, Jordan and Snyder; the universal functors of the composites are given, and the associator is unique up to isomorphism. -/
def IsAssociator {M : BimodCatB A B} {N : BimodCatB B C} {K : BimodCatB C D} {P : BimodCatB A C} {Q : BimodCatB B D}
    {X Y : BimodCatB A D} (cP : BimodCatB.Composite M N P) (cX : BimodCatB.Composite P K X)
    (cQ : BimodCatB.Composite N K Q) (cY : BimodCatB.Composite M Q Y) (a : X ⟶ Y) : Prop :=
  TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor

/-- Let the bimodule category `X` be presented as the composite `A ⊠ M` of a bimodule category `M`
with the tensor category `A` that acts on its left. The bimodule functor `l` from `X` to `M` is the
**left unitor** if it takes `a ⊠ m` to the action of `a` on `m`, up to isomorphisms that are natural
and compatible with the balancing and with the outer actions: it is the functor between composites
that the identities of `A` and `M` induce, where `M` is presented as `A ⊠ M` by the action.

See more: standard notion (unit equivalence of the relative tensor product of bimodule categories)
Convention: tensor categories are locally presentable, as in the work of Brochier, Jordan and Snyder; the universal functor of the composite is given, and the unitor is unique up to isomorphism. -/
def IsLeftUnitor {M X : BimodCatB A B} (c : BimodCatB.Composite (BimodCatB.regular A) M X) (l : X ⟶ M) : Prop :=
  BimodCatB.IsInducedFunctor c (BimodCatB.Composite.ofLeftAction M) (𝟙 (BimodCatB.regular A)) (𝟙 M) l

/-- Let the bimodule category `X` be presented as the composite `M ⊠ B` of a bimodule category `M`
with the tensor category `B` that acts on its right. The bimodule functor `r` from `X` to `M` is the
**right unitor** if it takes `m ⊠ b` to the action of `b` on `m`, up to isomorphisms that are
natural and compatible with the balancing and with the outer actions: it is the functor between
composites that the identities of `M` and `B` induce, where `M` is presented as `M ⊠ B` by the
action.

See more: standard notion (unit equivalence of the relative tensor product of bimodule categories)
Convention: tensor categories are locally presentable, as in the work of Brochier, Jordan and Snyder; the universal functor of the composite is given, and the unitor is unique up to isomorphism. -/
def IsRightUnitor {M X : BimodCatB A B} (c : BimodCatB.Composite M (BimodCatB.regular B) X) (r : X ⟶ M) : Prop :=
  BimodCatB.IsInducedFunctor c (BimodCatB.Composite.ofRightAction M) (𝟙 M) (𝟙 (BimodCatB.regular B)) r

end Published2.BimoduleProduct
