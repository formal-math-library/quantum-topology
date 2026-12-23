/-
The coevaluation, the functoriality and the adjunction of internal co-Homs.
-/
import Canon.Published2.ModuleCategory.InternalCoHom
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The functor of internal co-Homs

Let a monoidal category `B` act from the right on a category `M`. An internal co-Hom `⟨X, Y⟩` of
two objects of `M` has a coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩`, the morphism matched with the identity.
Internal co-Homs are functorial in both variables, and `Y ↦ ⟨X, Y⟩` is left adjoint to
`Z ↦ X ⊙ᵣ Z`.

* `Published2.InternalCoHom.coev`: the coevaluation.
* `Published2.InternalCoHom.map`: the morphism `⟨X', Y⟩ ⟶ ⟨X, Y'⟩` induced by `X ⟶ X'` and
  `Y ⟶ Y'`.
* `Published2.InternalCoHom.bifunctor`: the internal co-Hom as a functor of two variables.
* `Published2.InternalCoHom.adjunction`: `Y ↦ ⟨X, Y⟩` is left adjoint to `Z ↦ X ⊙ᵣ Z`.
* `Published2.InternalCoHom.ofAdjunction`: a left adjoint of `Z ↦ X ⊙ᵣ Z` gives internal co-Homs.
-/

namespace Published2.InternalCoHom

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite

universe v₁ u₁ v₂ u₂

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

/-- The coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩` of an internal co-Hom: the morphism that the corepresenting
bijection matches with the identity of `⟨X, Y⟩`.

See more: standard notion (the dual of the evaluation of an internal Hom: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.28)) -/
def coev {X Y : M} (h : InternalCoHom B X Y) : Y ⟶ X ⊙ᵣ h.obj :=
  h.homEquiv h.obj (𝟙 h.obj)

/-- A morphism out of an internal co-Hom is matched with the coevaluation followed by it. -/
theorem homEquiv_eq {X Y : M} (h : InternalCoHom B X Y) {Z : B} (f : h.obj ⟶ Z) :
    h.homEquiv Z f = h.coev ≫ X ⊴ᵣ f := by
  rw [coev, ← h.homEquiv_naturality, Category.id_comp]

/-- A morphism `Y ⟶ X ⊙ᵣ Z` is the coevaluation followed by the morphism `⟨X, Y⟩ ⟶ Z` matched
with it. -/
@[reassoc (attr := simp)]
theorem coev_comp_homEquiv_symm {X Y : M} (h : InternalCoHom B X Y) {Z : B} (f : Y ⟶ X ⊙ᵣ Z) :
    h.coev ≫ X ⊴ᵣ (h.homEquiv Z).symm f = f := by
  rw [← homEquiv_eq, Equiv.apply_symm_apply]

/-- Two morphisms out of an internal co-Hom agree if they agree after the coevaluation. -/
theorem hom_ext {X Y : M} (h : InternalCoHom B X Y) {Z : B} {f g : h.obj ⟶ Z}
    (w : h.coev ≫ X ⊴ᵣ f = h.coev ≫ X ⊴ᵣ g) : f = g :=
  (h.homEquiv Z).injective (by rwa [homEquiv_eq, homEquiv_eq])

/-- The morphism `⟨X', Y⟩ ⟶ ⟨X, Y'⟩` of internal co-Homs induced by `g : X ⟶ X'` and `f : Y ⟶ Y'`:
the morphism matched with `f`, followed by the coevaluation `Y' ⟶ X ⊙ᵣ ⟨X, Y'⟩` and by the action
of `g` on `⟨X, Y'⟩`.

See more: standard notion (the dual of the functoriality of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.22)) -/
def map {X X' Y Y' : M} (h : InternalCoHom B X' Y) (h' : InternalCoHom B X Y') (g : X ⟶ X')
    (f : Y ⟶ Y') : h.obj ⟶ h'.obj :=
  (h.homEquiv h'.obj).symm (f ≫ h'.coev ≫ g ⊵ᵣ h'.obj)

/-- The induced morphism is compatible with the coevaluations, which determines it. -/
@[reassoc (attr := simp)]
theorem coev_map {X X' Y Y' : M} (h : InternalCoHom B X' Y) (h' : InternalCoHom B X Y')
    (g : X ⟶ X') (f : Y ⟶ Y') : h.coev ≫ X' ⊴ᵣ map h h' g f = f ≫ h'.coev ≫ g ⊵ᵣ h'.obj :=
  h.coev_comp_homEquiv_symm _

/-- Identities induce the identity. -/
@[simp]
theorem map_id {X Y : M} (h : InternalCoHom B X Y) : map h h (𝟙 X) (𝟙 Y) = 𝟙 h.obj :=
  h.hom_ext (by simp)

/-- Induced morphisms compose. -/
@[reassoc (attr := simp)]
theorem map_comp_map {X X' X'' Y Y' Y'' : M} (h : InternalCoHom B X'' Y)
    (h' : InternalCoHom B X' Y') (h'' : InternalCoHom B X Y'') (g : X ⟶ X') (g' : X' ⟶ X'')
    (f : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    map h h' g' f ≫ map h' h'' g f' = map h h'' (g ≫ g') (f ≫ f') :=
  h.hom_ext (by simp [← action_exchange])

/-- The internal co-Hom as a functor of two variables, `(X, Y) ↦ ⟨X, Y⟩`, contravariant in `X` and
covariant in `Y`, for a choice of an internal co-Hom `⟨X, Y⟩` for all objects `X`, `Y` of `M`. The
morphisms `g : X ⟶ X'` and `f : Y ⟶ Y'` act by the morphisms `⟨X', Y⟩ ⟶ ⟨X, Y⟩` and
`⟨X, Y⟩ ⟶ ⟨X, Y'⟩` that they induce.

See more: standard notion (the dual of the bifunctor of internal Homs: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.22)) -/
def bifunctor (h : ∀ X Y : M, InternalCoHom B X Y) : Mᵒᵖ ⥤ M ⥤ B where
  obj X :=
    { obj := fun Y => (h X.unop Y).obj
      map := fun {Y Y'} f => map (h X.unop Y) (h X.unop Y') (𝟙 X.unop) f }
  map {X' X} g := { app := fun Y => map (h X'.unop Y) (h X.unop Y) g.unop (𝟙 Y) }

/-- The functor `Y ↦ ⟨X, Y⟩` carries `f : Y ⟶ Y'` to the morphism under which the coevaluation of
`⟨X, Y⟩` becomes `f` followed by that of `⟨X, Y'⟩`. -/
theorem coev_comp_bifunctor_map (h : ∀ X Y : M, InternalCoHom B X Y) {X Y Y' : M} (f : Y ⟶ Y')
    {Z : B} (k : (h X Y').obj ⟶ Z) :
    (h X Y).coev ≫ X ⊴ᵣ (((bifunctor h).obj (op X)).map f ≫ k) = f ≫ (h X Y').coev ≫ X ⊴ᵣ k := by
  simp [bifunctor]

/-- The adjunction of the internal co-Hom: for a choice of internal co-Homs, the functor
`Y ↦ ⟨X, Y⟩` from `M` to `B` is left adjoint to the functor `Z ↦ X ⊙ᵣ Z` from `B` to `M`, by the
corepresenting bijections. Its unit is the coevaluation `Y ⟶ X ⊙ᵣ ⟨X, Y⟩`.

See more: standard notion (the dual of the defining adjunction of an internal Hom: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, (7.21)) -/
def adjunction (h : ∀ X Y : M, InternalCoHom B X Y) (X : M) :
    (bifunctor h).obj (op X) ⊣ actionLeft B X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y Z => (h X Y).homEquiv Z
      homEquiv_naturality_left_symm := fun {Y Y' _} f g =>
        (h X Y).hom_ext (((h X Y).coev_comp_homEquiv_symm (f ≫ g)).trans
          ((coev_comp_bifunctor_map h f _).trans
            (congrArg (f ≫ ·) ((h X Y').coev_comp_homEquiv_symm g))).symm)
      homEquiv_naturality_right := fun {Y _ _} f g => (h X Y).homEquiv_naturality f g }

/-- A left adjoint `L` of the functor `Z ↦ X ⊙ᵣ Z` from `B` to `M` gives internal co-Homs out of
`X`: the object `L Y` is an internal co-Hom `⟨X, Y⟩`, with the bijections of the adjunction.

See more: standard notion (the dual of an internal Hom as a value of a right adjoint: Etingof, Gelaki, Nikshych and Ostrik, Tensor Categories, Example 7.9.10) -/
def ofAdjunction {X : M} {L : M ⥤ B} (adj : L ⊣ actionLeft B X) (Y : M) : InternalCoHom B X Y where
  obj := L.obj Y
  homEquiv Z := adj.homEquiv Y Z
  homEquiv_naturality f g := adj.homEquiv_naturality_right f g

end Published2.InternalCoHom
