/-
Tests for the Segal maps.
-/
import Canon.HigherCat.SegalSpace.Sanity
import Canon.Published3.SegalSpace.SegalMap

/-!
# Tests for `Published3.SegalSpace.segalMap`

* For a simplicial set, viewed as a simplicial space with discrete levels, all Segal maps are
  isomorphisms exactly if it is strict Segal: this holds for the nerve of a category, and fails for
  the inner horn, two arrows without a composite.
* For a Reedy fibrant simplicial space the Segal maps are weak equivalences exactly if it is a Segal
  space.
* The Segal maps of a constant simplicial space are isomorphisms.
-/

namespace Published3.SegalSpace.SegalMapSanity

universe v u

open CategoryTheory Limits Opposite Simplicial HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen

/-- The Segal map is an isomorphism exactly if the square of the two faces and their common vertex
is a pullback square. -/
theorem isIso_segalMap_iff (X : SimplicialObject SSet.{u}) (a b : ℕ) :
    IsIso (segalMap X a b) ↔ IsPullback
      (X.map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op) := by
  constructor
  · intro h
    exact .of_iso_pullback ⟨map_subinterval_comp_map_const X a b⟩ (asIso (segalMap X a b))
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · intro h
    have : segalMap X a b = h.isoPullback.hom := pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
    rw [this]
    infer_instance

/-- For a simplicial set with discrete levels the Segal maps are isomorphisms exactly if it is
strict Segal. -/
theorem isIso_segalMap_discrete_iff (X : SSet.{u}) :
    (∀ a b, IsIso (segalMap (X ⋙ SimplicialObject.const (Type u)) a b)) ↔ X.IsStrictSegal := by
  rw [isStrictSegal_iff_forall_isPullback]
  refine forall₂_congr fun a b => (isIso_segalMap_iff _ a b).trans ?_
  exact IsPullback.iff_app.trans ⟨fun h => h (op ⦋0⦌), fun h _ => h⟩

/-- Example: the Segal maps of the nerve of a category are isomorphisms. -/
theorem isIso_segalMap_nerve (C : Type u) [Category.{v} C] (a b : ℕ) :
    IsIso (segalMap (nerve C ⋙ SimplicialObject.const (Type (max u v))) a b) :=
  (isIso_segalMap_discrete_iff (nerve C)).2 inferInstance a b

/-- Non-example: the Segal maps of the inner horn, two arrows without a composite, are not all
isomorphisms. -/
theorem exists_not_isIso_segalMap_horn :
    ∃ a b, ¬ IsIso (segalMap ((Λ[2, 1] : SSet.{u}) ⋙ SimplicialObject.const (Type u)) a b) := by
  by_contra! h
  exact not_isStrictSegal_horn_two_one ((isIso_segalMap_discrete_iff _).1 h)

/-- Property: if the maps to the first vertex are fibrations, as for a Reedy fibrant simplicial
space, then the Segal maps are weak equivalences exactly if it is a Segal space. -/
theorem isSegalSpace_iff (X : SimplicialObject SSet.{u}) (h₀ : SSet.KanComplex (X _⦋0⦌))
    (hX : ∀ n : ℕ, Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) :
    IsSegalSpace X ↔ ∀ a b, IsWeakEquivalence (segalMap X a b) :=
  isSegalSpace_iff_isWeakEquivalence_pullback_lift X h₀ hX

/-- Example: the Segal maps of a constant simplicial space are isomorphisms. -/
theorem isIso_segalMap_const (K : SSet.{u}) (a b : ℕ) :
    IsIso (segalMap ((Functor.const SimplexCategoryᵒᵖ).obj K) a b) :=
  (isIso_segalMap_iff _ a b).2 (IsPullback.of_id_fst (f := 𝟙 K))

end Published3.SegalSpace.SegalMapSanity
