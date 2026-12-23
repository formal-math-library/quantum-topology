/-
The associativity and unit constraints of the composition of bimodule categories, and of centered
bimodule categories.
-/
import Canon.Lemmas.Links5.RelativeTensorConstraints
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.PrTensor.InducedFunctor
import Canon.TensorCat.BimoduleAssociator

/-!
# Constraints of the composition of bimodule categories

Bimodule categories between tensor categories are composed by the relative Deligne–Kelly tensor
product, and so are the centered bimodule categories between the central algebras over two braided
tensor categories. This file has the associativity and unit constraints of these compositions.

The relative tensor product is presented by its universal property, so the constraints are
isomorphisms between any presentations of the composites. They are isomorphisms in
`StatementNotions.HomotopyOneCategory`, whose morphisms are isomorphism classes of bimodule functors.

* `Published5.bimodAssociator`, `Published5.bimodLeftUnitor`, `Published5.bimodRightUnitor`: the
  constraints for bimodule categories.
* `Published5.centeredAssociator`, `Published5.centeredLeftUnitor`,
  `Published5.centeredRightUnitor`: the constraints for centered bimodule categories.
-/

namespace Published5

open CategoryTheory PrTensor

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk)

universe u

variable {k : Type u} [Field k]

section bimod

variable {A B C D : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C} {K : BimodCatB C D}
  {P : BimodCatB A C} {Q : BimodCatB B D} {X Y : BimodCatB A D} {Z : BimodCatB A B}

/-- The associativity constraint of the composition of bimodule categories. Let `M`, `N` and `K`
be composable bimodule categories, and let `cP`, `cX`, `cQ` and `cY` present `P` as `M ⊠ N`, `X`
as `P ⊠ K`, `Q` as `N ⊠ K` and `Y` as `M ⊠ Q`. The constraint is the isomorphism from
`X = (M ⊠ N) ⊠ K` to `Y = M ⊠ (N ⊠ K)` that is the class of the bimodule functors `a` with
isomorphisms `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)`, natural in `m`, `n` and `x` and compatible with the
two balancings and the two outer actions. Such functors exist, they are equivalences, and any two
of them are isomorphic.

Convention: 2-morphisms are isomorphism classes of bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (associativity constraint of the relative tensor product of bimodule categories) -/
noncomputable def bimodAssociator (cP : BimodCatB.Composite M N P)
    (cX : BimodCatB.Composite P K X) (cQ : BimodCatB.Composite N K Q)
    (cY : BimodCatB.Composite M Q Y) : (⟨X⟩ : HomotopyOneCategory (BimodCatB A D)) ≅ ⟨Y⟩ :=
  Classical.choose (show ∃! i : (⟨X⟩ : HomotopyOneCategory (BimodCatB A D)) ≅ ⟨Y⟩, ∃ a : X ⟶ Y,
      TensorCat.IsAssociator cP.functor cX.functor cQ.functor cY.functor a.toBimoduleFunctor ∧
        i.hom = homMk a from
    Published5Lemmas.existsUnique_bimodAssociator cP cX cQ cY)

/-- The left unit constraint of the composition of bimodule categories. Let `c` present the
bimodule category `Z` as the composite `A ⊠ M` of the regular bimodule category of `A` and `M`.
The constraint is the isomorphism from `Z` to `M` that is the class of the bimodule functors `f`
with isomorphisms `f (a ⊠ m) ≅ a ⊙ₗ m`, natural in `a` and `m` and compatible with the balancing
and the two outer actions. In other words, `f` is induced by the identity functors if the left
action presents `M` as `A ⊠ M`. Such functors exist, they are equivalences, and any two of them are
isomorphic.

Convention: 2-morphisms are isomorphism classes of bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (unit constraints of the relative tensor product of bimodule categories) -/
noncomputable def bimodLeftUnitor (c : BimodCatB.Composite (BimodCatB.regular A) M Z) :
    (⟨Z⟩ : HomotopyOneCategory (BimodCatB A B)) ≅ ⟨M⟩ :=
  Classical.choose (show ∃! i : (⟨Z⟩ : HomotopyOneCategory (BimodCatB A B)) ≅ ⟨M⟩, ∃ f : Z ⟶ M,
      BimodCatB.IsInducedFunctor c (BimodCatB.Composite.ofLeftAction M) (𝟙 (BimodCatB.regular A))
          (𝟙 M) f ∧ i.hom = homMk f from
    Published5Lemmas.existsUnique_bimodComparison c (BimodCatB.Composite.ofLeftAction M))

/-- The right unit constraint of the composition of bimodule categories. Let `c` present the
bimodule category `Z` as the composite `M ⊠ B` of `M` and the regular bimodule category of `B`.
The constraint is the isomorphism from `Z` to `M` that is the class of the bimodule functors `f`
with isomorphisms `f (m ⊠ b) ≅ m ⊙ᵣ b`, natural in `m` and `b` and compatible with the balancing
and the two outer actions. In other words, `f` is induced by the identity functors if the right
action presents `M` as `M ⊠ B`. Such functors exist, they are equivalences, and any two of them are
isomorphic.

Convention: 2-morphisms are isomorphism classes of bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (unit constraints of the relative tensor product of bimodule categories) -/
noncomputable def bimodRightUnitor (c : BimodCatB.Composite M (BimodCatB.regular B) Z) :
    (⟨Z⟩ : HomotopyOneCategory (BimodCatB A B)) ≅ ⟨M⟩ :=
  Classical.choose (show ∃! i : (⟨Z⟩ : HomotopyOneCategory (BimodCatB A B)) ≅ ⟨M⟩, ∃ f : Z ⟶ M,
      BimodCatB.IsInducedFunctor c (BimodCatB.Composite.ofRightAction M) (𝟙 M)
          (𝟙 (BimodCatB.regular B)) f ∧ i.hom = homMk f from
    Published5Lemmas.existsUnique_bimodComparison c (BimodCatB.Composite.ofRightAction M))

end bimod

section centered

variable {A B : BrTensCat k} {C D E F : CentralAlg A B} {M : CenteredBimod C D}
  {N : CenteredBimod D E} {K : CenteredBimod E F} {P : CenteredBimod C E} {Q : CenteredBimod D F}
  {X Y : CenteredBimod C F} {Z : CenteredBimod C D}

/-- The associativity constraint of the composition of centered bimodule categories between
central algebras. Let `M`, `N` and `K` be composable centered bimodule categories, and let `cP`,
`cX`, `cQ` and `cY` present `P` as `M ⊠ N`, `X` as `P ⊠ K`, `Q` as `N ⊠ K` and `Y` as `M ⊠ Q`. The
constraint is the isomorphism from `X = (M ⊠ N) ⊠ K` to `Y = M ⊠ (N ⊠ K)` that is the class of the
centered bimodule functors `a` with isomorphisms `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)`, natural in `m`,
`n` and `x` and compatible with the two balancings and the two outer actions. Such functors exist,
they are equivalences, and any two of them are isomorphic.

Convention: 2-morphisms are isomorphism classes of centered bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (associativity constraint of the relative tensor product of centered bimodule categories) -/
noncomputable def centeredAssociator (cP : CenteredBimod.Composite M N P)
    (cX : CenteredBimod.Composite P K X) (cQ : CenteredBimod.Composite N K Q)
    (cY : CenteredBimod.Composite M Q Y) :
    (⟨X⟩ : HomotopyOneCategory (CenteredBimod C F)) ≅ ⟨Y⟩ :=
  Classical.choose (show ∃! i : (⟨X⟩ : HomotopyOneCategory (CenteredBimod C F)) ≅ ⟨Y⟩, ∃ a : X ⟶ Y,
      TensorCat.IsAssociator cP.toComposite.functor cX.toComposite.functor
          cQ.toComposite.functor cY.toComposite.functor a.toHom.toBimoduleFunctor ∧
        i.hom = homMk a from
    Published5Lemmas.existsUnique_centeredAssociator cP cX cQ cY)

/-- The left unit constraint of the composition of centered bimodule categories. Let `c` present
the centered bimodule category `Z` as the composite `C ⊠ M` of the regular centered bimodule
category of the central algebra `C` and `M`. The constraint is the isomorphism from `Z` to `M` that
is the class of the centered bimodule functors `f` with isomorphisms `f (x ⊠ m) ≅ x ⊙ₗ m`, natural
in `x` and `m` and compatible with the balancing and the two outer actions. In other words, `f` is
induced by the identity functors if the left action presents `M` as `C ⊠ M`. Such functors exist,
they are equivalences, and any two of them are isomorphic.

Convention: 2-morphisms are isomorphism classes of centered bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (unit constraints of the relative tensor product of centered bimodule categories) -/
noncomputable def centeredLeftUnitor (c : CenteredBimod.Composite (CenteredBimod.regular C) M Z) :
    (⟨Z⟩ : HomotopyOneCategory (CenteredBimod C D)) ≅ ⟨M⟩ :=
  Classical.choose (show ∃! i : (⟨Z⟩ : HomotopyOneCategory (CenteredBimod C D)) ≅ ⟨M⟩, ∃ f : Z ⟶ M,
      CenteredBimod.IsInducedFunctor c (CenteredBimod.Composite.ofLeftAction M)
          (𝟙 (CenteredBimod.regular C)) (𝟙 M) f ∧ i.hom = homMk f from
    Published5Lemmas.existsUnique_centeredComparison c (CenteredBimod.Composite.ofLeftAction M))

/-- The right unit constraint of the composition of centered bimodule categories. Let `c` present
the centered bimodule category `Z` as the composite `M ⊠ D` of `M` and the regular centered
bimodule category of the central algebra `D`. The constraint is the isomorphism from `Z` to `M`
that is the class of the centered bimodule functors `f` with isomorphisms `f (m ⊠ x) ≅ m ⊙ᵣ x`,
natural in `m` and `x` and compatible with the balancing and the two outer actions. In other words,
`f` is induced by the identity functors if the right action presents `M` as `M ⊠ D`. Such functors
exist, they are equivalences, and any two of them are isomorphic.

Convention: 2-morphisms are isomorphism classes of centered bimodule functors, and relative tensor products are taken through presentations.

See more: standard notion (unit constraints of the relative tensor product of centered bimodule categories) -/
noncomputable def centeredRightUnitor (c : CenteredBimod.Composite M (CenteredBimod.regular D) Z) :
    (⟨Z⟩ : HomotopyOneCategory (CenteredBimod C D)) ≅ ⟨M⟩ :=
  Classical.choose (show ∃! i : (⟨Z⟩ : HomotopyOneCategory (CenteredBimod C D)) ≅ ⟨M⟩, ∃ f : Z ⟶ M,
      CenteredBimod.IsInducedFunctor c (CenteredBimod.Composite.ofRightAction M) (𝟙 M)
          (𝟙 (CenteredBimod.regular D)) f ∧ i.hom = homMk f from
    Published5Lemmas.existsUnique_centeredComparison c (CenteredBimod.Composite.ofRightAction M))

end centered

end Published5
