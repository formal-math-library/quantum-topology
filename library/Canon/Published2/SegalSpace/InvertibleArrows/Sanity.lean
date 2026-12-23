import Canon.HigherCat.SegalSpace.Sanity
import Canon.Published2.SegalSpace.InvertibleArrows

/-!
# Tests for the functor of invertible arrows

* `map_ι`, `identityArrows_ι`: maps act as on level `1`, and the identity arrows are degenerate.
* `isCompleteSegalSpace_iff`: completeness.
* `exists_vertex_iff`, `exists_vertex_nerve_iff`: the vertices are the invertible arrows; for the
  nerve of a category, with discrete levels, they are the isomorphisms of the category.
* `surjective_identityArrows_nerve_iff`: they all come from objects exactly when the isomorphisms of
  the category are identities.
-/

namespace Published2.InvSpaceFunctorSanity

universe u v

open CategoryTheory Simplicial Opposite HigherCat

/-- A map of simplicial spaces acts on invertible arrows as it does on all arrows. -/
theorem map_ι {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) :
    invSpaceFunctor.map f ≫ (invSpace Y).ι = (invSpace X).ι ≫ f.app (op ⦋1⦌) :=
  rfl

/-- The identity arrows are the degenerate ones. -/
theorem identityArrows_ι (X : SimplicialObject SSet.{u}) :
    identityArrows.app X ≫ (invSpace X).ι = X.σ 0 :=
  rfl

/-- A Segal space is complete exactly when the map to its identity arrows is a weak equivalence. -/
theorem isCompleteSegalSpace_iff (X : SimplicialObject SSet.{u}) (h : IsSegalSpace X) :
    IsCompleteSegalSpace X ↔ IsWeakEquivalence (identityArrows.app X) :=
  ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩

/-- The vertices of the space of invertible arrows are the invertible arrows. -/
theorem exists_vertex_iff (X : SimplicialObject SSet.{u}) (e : (X _⦋1⦌) _⦋0⦌) :
    (∃ a : (invSpaceFunctor.obj X) _⦋0⦌, (invSpace X).ι.app (op ⦋0⦌) a = e) ↔
      IsInvertible X e := by
  constructor
  · rintro ⟨a, rfl⟩
    exact isInvertible_of_mem_invSpace a.2
  · intro h
    refine ⟨⟨e, fun i ↦ ?_⟩, rfl⟩
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using h

/-- For the nerve of a category, with discrete levels, the vertices of the space of invertible
arrows are the isomorphisms of the category. -/
theorem exists_vertex_nerve_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    (∃ e : (invSpaceFunctor.obj (nerve C ⋙ SimplicialObject.const (Type (max u v)))) _⦋0⦌,
      (invSpace _).ι.app (op ⦋0⦌) e = ComposableArrows.mk₁ f) ↔ IsIso f :=
  (exists_vertex_iff _ _).trans (isInvertible_nerve_iff C f)

/-- The identity arrow of an object of a category is its identity morphism. -/
theorem identityArrows_nerve (C : Type u) [Category.{v} C] (a : C) :
    (invSpace _).ι.app (op ⦋0⦌) ((identityArrows.app
      (nerve C ⋙ SimplicialObject.const (Type (max u v)))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ a)) = ComposableArrows.mk₁ (𝟙 a) :=
  nerve.σ₀_mk₀_eq a

/-- The discrete nerve of a category is complete at the level of points if and only if the
isomorphisms of the category are identities. -/
theorem surjective_identityArrows_nerve_iff (C : Type u) [Category.{v} C] :
    Function.Surjective ((identityArrows.app
        (nerve C ⋙ SimplicialObject.const (Type (max u v)))).app (op ⦋0⦌)) ↔
      ∀ (x y : C) (f : x ⟶ y), IsIso f → Arrow.mk f = Arrow.mk (𝟙 x) := by
  constructor
  · intro h x y f hf
    obtain ⟨z, hz⟩ := h ⟨ComposableArrows.mk₁ f, fun _ => (isInvertible_nerve_iff C f).2 hf⟩
    obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective z
    have e : ComposableArrows.mk₁ (𝟙 z) = ComposableArrows.mk₁ f :=
      (nerve.σ₀_mk₀_eq z).symm.trans (congrArg Subtype.val hz)
    have e' : Arrow.mk (𝟙 z) = Arrow.mk f := congrArg ComposableArrows.arrowEquiv e
    obtain rfl : z = x := congrArg Comma.left e'
    exact e'.symm
  · rintro h ⟨s, hs⟩
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
    have e := h x y f ((isInvertible_nerve_iff C f).1 (isInvertible_of_mem_invSpace hs))
    exact ⟨ComposableArrows.mk₀ x, Subtype.ext ((nerve.σ₀_mk₀_eq x).trans
      (congrArg ComposableArrows.arrowEquiv.symm e.symm))⟩

end Published2.InvSpaceFunctorSanity
