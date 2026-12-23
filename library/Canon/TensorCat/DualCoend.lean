import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The coend of `X ⊗ X∨`

For a monoidal category `C` with duals and a functor `ι` from `C` to a category `Ĉ` (in the
applications a cocompletion of `C`), the coend `F = ∫^{X ∈ C} X ⊗ X∨` is an object of `Ĉ` with
morphisms `i_L : L ⊗ L∨ ⟶ F`, universal among the families that do not see whether a morphism
`f : A ⟶ B` of `C` acts on the first factor or, transposed, on the second.

Mathlib's left dual `ᘁX` comes with `ε_ (ᘁX) X : X ⊗ ᘁX ⟶ 𝟙_ C`, and the transpose of
`f : A ⟶ B` for these duals is `ᘁf : ᘁB ⟶ ᘁA`.

## Main definitions

* `TensorCat.IsDinaturalDual ι g`: the family `g_L : ι (L ⊗ ᘁL) ⟶ Z` is dinatural.
* `TensorCat.IsDualCoend ι F i`: the object `F` with the morphisms `i_L : ι (L ⊗ ᘁL) ⟶ F` is
  the coend `∫^{X ∈ C} X ⊗ X∨`.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D]

/-- A family of morphisms `g_L : L ⊗ L∨ ⟶ Z`, one for each object `L` of `C`, is dinatural:
`g_B ∘ (f ⊗ B∨) = g_A ∘ (A ⊗ f^t)` for every morphism `f : A ⟶ B` of `C`, where
`f^t : B∨ ⟶ A∨` is the transpose of `f`.  The objects `L ⊗ L∨` are carried to the category of
`Z` by the functor `ι`. -/
def IsDinaturalDual (ι : C ⥤ D) {Z : D} (g : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z) : Prop :=
  ∀ ⦃A B : C⦄ (f : A ⟶ B), ι.map (f ▷ (ᘁB : C)) ≫ g B = ι.map (A ◁ (ᘁf)) ≫ g A

/-- The object `F` of `Ĉ`, with the morphisms `i_L : L ⊗ L∨ ⟶ F` for the objects `L` of `C`,
is the coend `F = ∫^{X ∈ C} X ⊗ X∨`: the family `i` is dinatural,
`i_B ∘ (f ⊗ B∨) = i_A ∘ (A ⊗ f^t)` for every morphism `f : A ⟶ B` of `C`, and every dinatural
family `g_L : L ⊗ L∨ ⟶ Z` to an object `Z` of `Ĉ` is `h ∘ i_L` for exactly one morphism
`h : F ⟶ Z`.

When `Ĉ` is preadditive and has the two direct sums, this says that the sequence
`⊕_{f : A ⟶ B} A ⊗ B∨ ⟶ ⊕_L L ⊗ L∨ ⟶ F ⟶ 0` is exact, the first map being
`f ⊗ B∨ - A ⊗ f^t` on the summand of `f` and the second having the components `i_L`: `F` is
the cokernel of the first map.

Convention: the dual `X∨` with `ev_X : X ⊗ X∨ ⟶ 𝟙` is Mathlib's left dual `ᘁX`; `Ĉ` is any category with a functor `ι` from `C`, in the source a cocompletion of `C` containing it as a full subcategory; no linear structure, braiding, twist or finiteness of `C` is used, and the coend is not asserted to exist.

See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.6 -/
def IsDualCoend (ι : C ⥤ D) (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) : Prop :=
  IsDinaturalDual ι i ∧
    ∀ ⦃Z : D⦄ (g : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ Z), IsDinaturalDual ι g →
      ∃! h : F ⟶ Z, ∀ L : C, i L ≫ h = g L

end TensorCat
