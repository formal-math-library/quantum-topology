import Canon.Published2.LaxModuleFunctor
import Canon.Published2.TambaraStructure.HomProfunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for lax module functors over a category with duals

* The structure morphisms stay the given ones, and there is only one way to invert them.
* Example: if `Hom(-, F -)` is a Tambara module, then `F` is a module functor.
* Non-example: the sets have no duals for their product, and a constant functor of sets is a lax
  module functor but no module functor for it.
-/

namespace Published2.LaxModuleFunctor.Test

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

universe v₁ u₁ v₂ u₂ v₃ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- The structure morphisms are the given ones. -/
theorem toLaxLeftLinear_leftLinear [RightRigidCategory C] (F : M ⥤ N) [h : F.LaxLeftLinear C] :
    (leftLinear (C := C) F).toLaxLeftLinear = h :=
  rfl

/-- A module functor is determined by its structure as a lax module functor. -/
theorem eq_leftLinear [RightRigidCategory C] (F : M ⥤ N) [h : F.LeftLinear C] :
    leftLinear (C := C) F = h := by
  have e (x : C) (m : M) : (leftLinear (C := C) F).δₗ x m = h.δₗ x m := by
    rw [← cancel_epi (μₗ F x m)]
    exact ((leftLinear (C := C) F).μₗ_comp_δₗ x m).trans (h.μₗ_comp_δₗ x m).symm
  obtain @⟨_, ⟨δ, _, _, _, _⟩, _, _⟩ := h
  unfold leftLinear
  congr 2
  exact funext fun x => funext (e x)

/-- Example: if `Hom(-, F -)` is a Tambara module, then `F` is a module functor, and the structure
morphisms of `F` are the images of the identities. -/
theorem exists_leftLinear [RightRigidCategory C] {F : N ⥤ M}
    (T : TambaraStructure C (TambaraStructure.homProfunctor F)) :
    ∃ _ : F.LeftLinear C, ∀ (x : C) (b : N), μₗ F x b = T.act x (𝟙 (F.obj b)) :=
  ⟨@leftLinear C _ _ _ N _ _ M _ _ F T.toLaxLeftLinear, fun _ _ => rfl⟩

/-- The constant functor of sets at a point is a lax module functor for the product of sets. -/
theorem nonempty_const_laxLeftLinear :
    Nonempty (((Functor.const Type).obj Unit : Type ⥤ Type).LaxLeftLinear Type) :=
  ⟨{ μₗ x _ := CartesianMonoidalCategory.snd x Unit }⟩

/-- The constant functor of sets at a point is no module functor for the product of sets: the sets
`Bool × Unit` and `Unit` are not isomorphic. -/
theorem isEmpty_const_leftLinear :
    IsEmpty (((Functor.const Type).obj Unit : Type ⥤ Type).LeftLinear Type) := by
  refine ⟨fun h => ?_⟩
  let i : Bool × Unit ≃ Unit := (h.μₗIso _ Bool Unit).toEquiv
  exact absurd (i.injective (Subsingleton.elim (i (true, ())) (i (false, ())))) (by simp)

end Published2.LaxModuleFunctor.Test
