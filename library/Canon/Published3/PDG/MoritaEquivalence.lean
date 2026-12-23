/-
Morita equivalences between the derived categories of the ground field and of a p-DG algebra.
-/
import Canon.Algebra.PDG.Triangle
import Canon.Published3.PDG.DerivedTensor
import Canon.Published3.PDG.Ground

/-!
# Derived Morita equivalences with the ground field

A p-DG module `M` over `A` takes a p-complex `V` to the p-DG module `M ⊗ V`.  On the derived
categories this may be an equivalence, as for the column module of a matrix algebra.

## Main definitions

* `Published3.PDG.IsMoritaEquivalence M`: tensoring with `M` is an equivalence of triangulated
  categories from the derived category of the ground field to that of `A`.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- The p-DG module `M` over `A` gives a **derived Morita equivalence** between the ground field `k`
and `A`: the functor `M ⊗ -` from the derived category of `k` to that of `A` is an equivalence of
triangulated categories.  It is an equivalence of categories and, for some natural isomorphism `φ`
of `M ⊗ (X[1])` with `(M ⊗ X)[1]`, it takes the exact triangles over `k` to exact triangles over
`A`.

Convention: for any p-DG algebra `A` and module `M`, the source's being a matrix algebra and its column module.

See more: khovanov-qi-approach-categorification-some p.25 -/
def IsMoritaEquivalence (M : PDG.Mod A) : Prop :=
  (derivedTensor (B := ground k p δ) M).IsEquivalence ∧
    ∃ φ : PDG.DerivedCategory.suspension (ground k p δ) ⋙ derivedTensor M ≅
        derivedTensor M ⋙ PDG.DerivedCategory.suspension A,
      ∀ (X Y Z : PDG.DerivedCategory (ground k p δ)) (f : X ⟶ Y) (g : Y ⟶ Z)
        (w : Z ⟶ (PDG.DerivedCategory.suspension (ground k p δ)).obj X),
        PDG.IsExactTriple f g w →
          PDG.IsExactTriple ((derivedTensor M).map f) ((derivedTensor M).map g)
            ((derivedTensor M).map w ≫ φ.hom.app X)

end Published3.PDG
