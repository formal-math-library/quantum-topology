import Canon.Published3.HigherCat.GammaTensor
import Mathlib.CategoryTheory.Products.Associator

/-!
# The associator of a special Γ-category

Let `P` be a special Γ-category. An object `W` over `⟨3⟩` has three components in the underlying
category `P⟨1⟩`. Folding the first two elements of `⟨3⟩` and then the third, or the last two and
then the first, leads to the same object of `P⟨1⟩`, and so compares the two tensor products of the
three components. Every triple of objects arises in this way, and the comparison is the associator
of the tensor product.

## Main definitions

* `Published3.GammaCategory.IsAssociator`: a natural isomorphism between the two threefold tensor
  products is the associator.
-/

universe v u

namespace Published3.GammaCategory

open CategoryTheory HigherCat SegalDiagram SegalGamma
open scoped CategoryTheory.Prod

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : IsSpecial P)

/-- The isomorphism from the tensor product of `P(a)(W)` and `P(b)(W)` to `P(c)(W)`, for an object
`W` over `⟨m⟩` and a map `g : ⟨m⟩ ⟶ ⟨2⟩` with the components `a` and `b`, where `c` is `g` followed
by the fold map `⟨2⟩ ⟶ ⟨1⟩`. -/
noncomputable def tensorFold {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (g : @Quiver.Hom SegalGamma _ m (2 : ℕ)) (W : gammaLevel P m)
    (ha : g ≫ segalMorphism 2 0 = a := by exact hom_ext (by decide))
    (hb : g ≫ segalMorphism 2 1 = b := by exact hom_ext (by decide))
    (hc : g ≫ gammaFold = c := by exact hom_ext (by decide)) :
    (tensor hP).obj ((P.map a).toFunctor.obj W, (P.map b).toFunctor.obj W) ≅
      (P.map c).toFunctor.obj W :=
  (tensor hP).mapIso (((SegalDiagram.cmp g _ ha).app W).prod ((SegalDiagram.cmp g _ hb).app W)) ≪≫
    (pairIso hP).app ((P.map g).toFunctor.obj W) ≪≫ ((SegalDiagram.cmp g _ hc).app W).symm

/-- A natural isomorphism `(x ⊗ y) ⊗ z ≅ x ⊗ (y ⊗ z)` on the underlying category of a special
Γ-category `P` is the associator of `P` when, at the three components of every object `W` over
`⟨3⟩`, it is compatible with the isomorphisms from the two threefold tensor products to the value at
`W` of the fold map `⟨3⟩ ⟶ ⟨1⟩`. A map between finite pointed sets is written as the list of its
values at `1, 2, …`.

See more: lurie-ha p.168
Convention: the isomorphism of the source is described by its property; exactly one natural isomorphism has it. -/
def IsAssociator (α : (tensor hP).prod (𝟭 (gammaLevel P 1)) ⋙ tensor hP ≅
    prod.associator _ _ _ ⋙ (𝟭 (gammaLevel P 1)).prod (tensor hP) ⋙ tensor hP) : Prop :=
  ∀ W : gammaLevel P 3,
    α.hom.app (((segalFunctor P 3).obj W 0, (segalFunctor P 3).obj W 1),
          (segalFunctor P 3).obj W 2) ≫
        (tensor hP).map (𝟙 _ ×ₘ (tensorFold hP (c := ofFun ![0, 1, 1]) (ofFun ![0, 1, 2]) W).hom) ≫
          (tensorFold hP (c := ofFun ![1, 1, 1]) (ofFun ![1, 2, 2]) W).hom =
      (tensor hP).map ((tensorFold hP (c := ofFun ![1, 1, 0]) (ofFun ![1, 2, 0]) W).hom ×ₘ 𝟙 _) ≫
        (tensorFold hP (c := ofFun ![1, 1, 1]) (ofFun ![1, 1, 2]) W).hom

end Published3.GammaCategory
