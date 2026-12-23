/-
Tests for compact objects of a linear category.
-/
import Canon.PrTensor.CompactObject
import Canon.PrTensor.CompactProjective.Sanity
import Canon.PrTensor.IndCompletion.Sanity

/-!
# Tests for compact objects of a linear category

* Link with Mathlib: an object is compact exactly when it is finitely presentable, that is when
  its set-valued functor `Hom(c, -)` preserves filtered colimits.
* The definition in the words of the source: `c` is compact exactly when `Hom(c, -)` carries
  every colimit cocone of a small filtered diagram to a colimit cocone; a morphism from a compact
  object to a filtered colimit factors through one of the objects of the diagram.
* Compactness is invariant under isomorphism; a compact projective object is compact.
* Vector spaces: the compact objects are the finite-dimensional spaces; the ground field and
  the plane are compact, the space of finitely supported sequences is not.
* Compact and not projective: over the polynomial ring `k[X]`, the module `k[X] ⧸ (X)` is
  compact, and its functor `Hom(c, -)` does not preserve all small colimits.
-/

namespace PrTensor.CompactObjectSanity

open CategoryTheory CategoryTheory.Limits Opposite

universe u

section General

variable (k : Type u) [Field k] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]

/-- **Link with Mathlib.**  An object of a `k`-linear category is compact exactly when it is
finitely presentable: the set-valued functor `Hom(c, -)` is the linear one followed by the
forgetful functor of vector spaces, which preserves and reflects filtered colimits. -/
theorem isCompactObject_iff_isFinitelyPresentable (c : C) :
    IsCompactObject k c ↔ IsFinitelyPresentable.{u} c := by
  constructor
  · intro h
    rw [isFinitelyPresentable_iff_preservesFilteredColimits]
    have e : coyoneda.obj (op c) = (linearCoyoneda k C).obj (op c) ⋙ forget (ModuleCat.{u} k) :=
      rfl
    rw [e]
    refine ⟨fun J _ _ => ?_⟩
    have : PreservesColimitsOfShape J ((linearCoyoneda k C).obj (op c)) :=
      h.preserves_filtered_colimits J
    have : PreservesColimitsOfShape J (forget (ModuleCat.{u} k)) :=
      ModuleCat.FilteredColimits.forget_preservesFilteredColimits.preserves_filtered_colimits J
    infer_instance
  · intro h
    exact ⟨fun J _ _ =>
      PrTensorLemmas.preservesColimitsOfShape_linearCoyoneda_of_isFinitelyPresentable k c h J⟩

/-- **In the words of the source.**  An object `c` is compact exactly when, for every small
filtered diagram `F` and every colimit cocone `t` of `F`, the cocone of vector spaces
`Hom(c, t)` is a colimit cocone of the diagram `Hom(c, F -)`. -/
theorem isCompactObject_iff_isColimit_mapCocone (c : C) :
    IsCompactObject k c ↔ ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (F : J ⥤ C)
      (t : Cocone F), IsColimit t →
        Nonempty (IsColimit (((linearCoyoneda k C).obj (op c)).mapCocone t)) := by
  constructor
  · intro h J _ _ F t ht
    have : PreservesColimitsOfShape J ((linearCoyoneda k C).obj (op c)) :=
      h.preserves_filtered_colimits J
    exact ⟨isColimitOfPreserves _ ht⟩
  · intro h
    exact ⟨fun J _ _ => ⟨fun {F} => ⟨fun {t} ht => h J F t ht⟩⟩⟩

/-- A morphism from a compact object to the colimit of a small filtered diagram factors through
one of the objects of the diagram. -/
theorem exists_hom_of_isCompactObject {c : C} (h : IsCompactObject k c) {J : Type u}
    [SmallCategory J] [IsFiltered J] {F : J ⥤ C} {t : Cocone F} (ht : IsColimit t)
    (f : c ⟶ t.pt) : ∃ (j : J) (g : c ⟶ F.obj j), g ≫ t.ι.app j = f :=
  have := (isCompactObject_iff_isFinitelyPresentable k c).1 h
  IsFinitelyPresentable.exists_hom_of_isColimit ht f

/-- Compactness is invariant under isomorphism. -/
theorem isCompactObject_of_iso {c c' : C} (e : c ≅ c') (h : IsCompactObject k c) :
    IsCompactObject k c' := by
  refine ⟨fun J _ _ => ?_⟩
  have : PreservesColimitsOfShape J ((linearCoyoneda k C).obj (op c)) :=
    h.preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso ((linearCoyoneda k C).mapIso e.op).symm

/-- A compact projective object, whose functor `Hom(c, -)` preserves all small colimits, is
compact. -/
theorem isCompactObject_of_isCompactProjective (c : C) (h : IsCompactProjective k c) :
    IsCompactObject k c :=
  (isCompactObject_iff_isFinitelyPresentable k c).2
    (isFinitelyPresentable_of_isCompactProjective k c h)

end General

section Vect

variable (k : Type u) [Field k]

/-- **Vector spaces.**  The compact objects of the category of vector spaces are exactly the
finite-dimensional spaces. -/
theorem isCompactObject_moduleCat_iff (V : ModuleCat.{u} k) :
    IsCompactObject k V ↔ Module.Finite k V := by
  rw [isCompactObject_iff_isFinitelyPresentable, isFinitelyPresentable_moduleCat_iff]

/-- **Example.**  The ground field is a compact vector space. -/
theorem isCompactObject_moduleCat_unit : IsCompactObject k (ModuleCat.of k k) :=
  (isCompactObject_moduleCat_iff k _).2 (Module.Finite.self k)

/-- **Example.**  The plane `k²` is a compact vector space. -/
theorem isCompactObject_moduleCat_plane : IsCompactObject k (ModuleCat.of k (Fin 2 → k)) :=
  (isCompactObject_moduleCat_iff k _).2 (inferInstanceAs (Module.Finite k (Fin 2 → k)))

/-- **Non-example.**  The space of finitely supported sequences, which has infinite dimension,
is not compact. -/
theorem not_isCompactObject_moduleCat_finsupp :
    ¬ IsCompactObject k (ModuleCat.of k (ℕ →₀ k)) := fun h =>
  PrTensorLemmas.not_finite_finsupp_nat k ((isCompactObject_moduleCat_iff k _).1 h)

end Vect

section Polynomial

open Polynomial

variable (k : Type u) [Field k]

/-- **Compact and not projective.**  Over the polynomial ring `k[X]`, the module `k[X] ⧸ (X)`,
on which `X` acts by zero, is compact, and its functor `Hom(c, -)` does not preserve all small
colimits: compact objects need not be compact projective. -/
theorem isCompactObject_polynomial_quotient :
    IsCompactObject k (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) ∧
      ¬ IsCompactProjective k (ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})) :=
  ⟨(isCompactObject_iff_isFinitelyPresentable k _).2
      (isFinitelyPresentable_and_not_isCompactProjective_polynomial_quotient k).1,
    (isFinitelyPresentable_and_not_isCompactProjective_polynomial_quotient k).2⟩

end Polynomial

end PrTensor.CompactObjectSanity
