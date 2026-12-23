import Canon.HigherCat.SegalSpace.Sanity
import Canon.Published2.SegalSpace.Isomorphisms

/-!
# Tests for the space of isomorphisms

* `contractedTetraSpace_eq`: the link with the tests of Segal spaces.
* `isInvertible_iff`: an arrow of a Segal space is invertible exactly when its path component
  contains the arrow of an isomorphism.
* `exists_arrow_eq_iff_isIso`, `exists_arrow_eq_codiscrete`, `not_exists_arrow_eq_fin_two`: for the
  nerve of a category, with discrete levels, the isomorphisms are those of the category.
-/

namespace Published2.IsoSpaceSanity

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

/-- The isomorphisms are the tetrahedra with two contracted edges by which the tests of Segal spaces
find the invertible arrows. -/
theorem contractedTetraSpace_eq (X : SimplicialObject SSet.{u}) :
    contractedTetraSpace X = isoSpace X :=
  rfl

/-- An arrow of a Segal space is invertible exactly when its path component contains the arrow of
an isomorphism. -/
theorem isInvertible_iff (X : SimplicialObject SSet.{u}) (h : IsSegalSpace X)
    (e : (X _⦋1⦌) _⦋0⦌) :
    IsInvertible X e ↔ SSet.π₀.mk e ∈ Set.range (SSet.mapπ₀ (isoSpace.arrow X)) :=
  isInvertible_iff_π₀_mk_mem_range_mapπ₀_edge X h e

/-- For the nerve of a category, with discrete levels, the arrows of isomorphisms are the
isomorphisms of the category. -/
theorem exists_arrow_eq_iff_isIso (C : Type u) [Category.{v} C] {x y : C} (f : x ⟶ y) :
    (∃ t : (isoSpace (nerve C ⋙ SimplicialObject.const (Type (max u v)))) _⦋0⦌,
      (isoSpace.arrow _).app (op ⦋0⦌) t = ComposableArrows.mk₁ f) ↔ IsIso f := by
  refine Iff.trans ?_ ((isInvertible_iff _ (isSegalSpace_nerve_comp_discrete C) _).symm.trans
    (isInvertible_nerve_iff C f))
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨SSet.π₀.mk t, (SSet.mapπ₀_mk _ t).trans (congrArg SSet.π₀.mk ht)⟩
  · rintro ⟨c, hc⟩
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨t, (π₀DiscreteEquiv _).symm.injective ((SSet.mapπ₀_mk _ t).symm.trans hc)⟩

/-- In the category with two objects and one arrow between any two of them, the arrow from one
object to the other is the arrow of an isomorphism. -/
theorem exists_arrow_eq_codiscrete :
    ∃ t : (isoSpace (nerve (Codiscrete Bool) ⋙ SimplicialObject.const Type)) _⦋0⦌,
      (isoSpace.arrow _).app (op ⦋0⦌) t =
        ComposableArrows.mk₁ (default : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩) :=
  (exists_arrow_eq_iff_isIso _ _).2 ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The arrow from `0` to `1` of the ordered set `0 < 1` is the arrow of no isomorphism. -/
theorem not_exists_arrow_eq_fin_two :
    ¬ ∃ t : (isoSpace (nerve (Fin 2) ⋙ SimplicialObject.const Type)) _⦋0⦌,
      (isoSpace.arrow _).app (op ⦋0⦌) t =
        ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2))) := fun h ↦ by
  have := (exists_arrow_eq_iff_isIso (Fin 2) _).1 h
  exact absurd (leOfHom (inv (homOfLE (Fin.zero_le (1 : Fin 2))))) (by decide)

end Published2.IsoSpaceSanity
