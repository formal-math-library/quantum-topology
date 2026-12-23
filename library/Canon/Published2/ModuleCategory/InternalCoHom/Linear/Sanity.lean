/-
Tests for the notion of `Canon.Published2.ModuleCategory.InternalCoHom.Linear`.
-/
import Canon.Published2.ModuleCategory.InternalCoHom.Comparison.Sanity
import Canon.Published2.ModuleCategory.InternalCoHom.Linear

/-!
# Tests for internal co-Homs as module functors

* The module structure is given by the canonical morphisms `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b`.
* In a monoidal category with right duals acting on itself it is given by the associators of
  `Y ↦ Xᘁ ⊗ Y`.
* For the ordered monoid `ℕ`, where the objects have no duals, there is no module structure on
  `y ↦ ⟨1, y⟩`.
-/

namespace Published2.InternalCoHomLinearSanity

open CategoryTheory MonoidalCategory MonoidalRightAction Opposite InternalCoHom
  InternalCoHomFunctorSanity InternalCoHomComparisonSanity Functor.LaxRightLinear
  Functor.OplaxRightLinear

/-- The structure morphism `⟨X, Y ⊙ᵣ b⟩ ⟶ ⟨X, Y⟩ ⊗ b` is the canonical one. -/
theorem δᵣ_rightLinear {B M : Type} [Category.{0} B] [MonoidalCategory B] [RightRigidCategory B]
    [Category.{0} M] [MonoidalRightAction B M] (h : ∀ X Y : M, InternalCoHom B X Y) (X Y : M)
    (b : B) :
    letI := rightLinear h X
    δᵣ ((bifunctor h).obj (op X)) Y b = actComparison (h X Y) (h X (Y ⊙ᵣ b)) :=
  rfl

universe v u

/-- Value. If every object of `B` has a right dual, the module structure on `Y ↦ Xᘁ ⊗ Y` is given by
the associators. -/
theorem μᵣ_dualTensor {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
    (X Y b : B) :
    letI := rightLinear (fun X Y : B => dualTensor X Xᘁ Y) X
    μᵣ ((bifunctor fun X Y : B => dualTensor X Xᘁ Y).obj (op X)) Y b = (α_ Xᘁ Y b).hom := by
  have : IsIso (actComparison (dualTensor X Xᘁ Y) (dualTensor X Xᘁ (Y ⊗ b))) :=
    isIso_actComparison (dualTensor X Xᘁ Y) (dualTensor X Xᘁ (Y ⊗ b))
  change inv (actComparison (dualTensor X Xᘁ Y) (dualTensor X Xᘁ (Y ⊗ b))) = _
  exact IsIso.inv_eq_of_hom_inv_id
    ((congrArg (· ≫ (α_ Xᘁ Y b).hom) (dualTensor_actComparison X Xᘁ Y b)).trans
      (Iso.inv_hom_id _))

attribute [local instance] natMonoidal in
/-- Non-example. The functor `y ↦ ⟨1, y⟩` on the ordered monoid `ℕ` has no structure of a right
module functor: the objects `⟨1, 0 + 1⟩ = 0` and `⟨1, 0⟩ + 1 = 1` are not isomorphic. -/
theorem isEmpty_rightLinear_natCoHom :
    IsEmpty (((bifunctor natCoHom).obj (op 1)).RightLinear ℕ) :=
  ⟨fun s => absurd (leOfHom (s.μᵣ 0 1)) (by decide)⟩

end Published2.InternalCoHomLinearSanity
