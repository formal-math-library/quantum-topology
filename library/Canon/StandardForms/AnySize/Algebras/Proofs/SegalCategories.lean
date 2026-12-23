import Canon.CobordismGeneral.Algebras.Proofs.Pulls
import Canon.HigherCat.Gamma
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Segal `Γ`-objects in simplicial categories

The hypotheses under which the nerves of the isomorphisms in a functor from `Γ` to simplicial
categories form a symmetric monoidal 2-fold Segal space.  The first direction is the simplicial
one, the second is that of composable arrows in the categories.

## Main definitions

* `StandardForms.AnySize.Algebras.IsSegalCategories G`: the hypotheses.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable (G : SegalGamma ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u})

/-- Restriction to the first `a` of `a + b` steps. -/
abbrev headFunctor (m : SegalGamma) (a b : ℕ) :
    (G.obj m).obj (op ⦋a + b⦌) ⥤ (G.obj m).obj (op ⦋a⦌) :=
  ((G.obj m).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op).toFunctor

/-- Restriction to the last `b` of `a + b` steps. -/
abbrev tailFunctor (m : SegalGamma) (a b : ℕ) :
    (G.obj m).obj (op ⦋a + b⦌) ⥤ (G.obj m).obj (op ⦋b⦌) :=
  ((G.obj m).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op).toFunctor

/-- The conditions on `G`: objects at `[0]` have only isomorphisms between them, isomorphisms at
the vertices lift, two strings glue uniquely up to isomorphism, and the value at `⟨m⟩` is the
power of the value at `⟨1⟩`. -/
structure IsSegalCategories : Prop where
  /-- All arrows between objects at `[0]` are invertible. -/
  isGroupoid : ∀ m, IsGroupoid ((G.obj m).obj (op ⦋0⦌))
  /-- Isomorphisms out of all the vertices of a string lift to the string. -/
  exists_lift : ∀ p : ℕ, LiftsVertices (G.obj (1 : ℕ)) p
  /-- A map of strings is determined by the maps of its two parts. -/
  glue_faithful : ∀ (a b : ℕ) {x y : (G.obj (1 : ℕ)).obj (op ⦋a + b⦌)} (f g : x ⟶ y),
    (headFunctor G (1 : ℕ) a b).map f = (headFunctor G (1 : ℕ) a b).map g →
      (tailFunctor G (1 : ℕ) a b).map f = (tailFunctor G (1 : ℕ) a b).map g → f = g
  /-- Maps of the two parts that agree at the junction glue. -/
  glue_full : ∀ (a b : ℕ) {x y : (G.obj (1 : ℕ)).obj (op ⦋a + b⦌)}
    (f : (headFunctor G (1 : ℕ) a b).obj x ⟶ (headFunctor G (1 : ℕ) a b).obj y)
    (g : (tailFunctor G (1 : ℕ) a b).obj x ⟶ (tailFunctor G (1 : ℕ) a b).obj y),
    HEq ((vertexPull (G.obj (1 : ℕ)) a (Fin.last a)).map f)
        ((vertexPull (G.obj (1 : ℕ)) b 0).map g) →
      ∃ h : x ⟶ y, (headFunctor G (1 : ℕ) a b).map h = f ∧
        (tailFunctor G (1 : ℕ) a b).map h = g
  /-- Two strings with an isomorphism at the junction glue. -/
  glue_essSurj : ∀ (a b : ℕ) (x : (G.obj (1 : ℕ)).obj (op ⦋a⦌))
    (y : (G.obj (1 : ℕ)).obj (op ⦋b⦌))
    (φ : (vertexPull (G.obj (1 : ℕ)) a (Fin.last a)).obj x ≅
      (vertexPull (G.obj (1 : ℕ)) b 0).obj y),
    ∃ (z : (G.obj (1 : ℕ)).obj (op ⦋a + b⦌)) (e₁ : (headFunctor G (1 : ℕ) a b).obj z ≅ x)
      (e₂ : (tailFunctor G (1 : ℕ) a b).obj z ≅ y),
      HEq ((vertexPull (G.obj (1 : ℕ)) a (Fin.last a)).map e₁.hom ≫ φ.hom)
        ((vertexPull (G.obj (1 : ℕ)) b 0).map e₂.hom)
  /-- The value at `⟨m⟩` is the power of the value at `⟨1⟩` along the Segal morphisms. -/
  singletons : ∀ (m : ℕ) (p : SimplexCategoryᵒᵖ),
    (Functor.pi' fun β : Fin m =>
      ((G.map (SegalGamma.segalMorphism m β)).app p).toFunctor).IsEquivalence

end StandardForms.AnySize.Algebras
