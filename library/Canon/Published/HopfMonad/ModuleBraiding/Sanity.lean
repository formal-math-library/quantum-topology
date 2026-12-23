/-
Tests for the braided category of modules of a quasitriangular Hopf monad.
-/
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.Links.HopfMonad.IdentityMonad
import Canon.Published.HopfMonad.ModuleBraiding

/-!
# Tests for the braiding of modules

* On free modules the braiding gives the R-matrix back.
* The identity monad of a braided category with duals has the braiding for an R-matrix, and its
  modules are the objects with their own braiding.
* For graded lines this gives a braiding that is not symmetric.
-/

noncomputable section

namespace Published.HopfMonad.ModuleBraidingSanity

universe v u

open CategoryTheory MonoidalCategory Monad HopfMonadSanity

attribute [local instance] Monad.Algebra.monoidalCategory

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : Monad C} [T.toFunctor.OplaxMonoidal] [T.IsHopfMonad]
  {R : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}

/-- Property. On free modules the braiding gives the R-matrix back. -/
theorem moduleBraiding_free (hR : T.IsRMatrix R) (X Y : C) :
    (T.η.app X ⊗ₘ T.η.app Y) ≫ (moduleBraiding hR (T.free.obj X) (T.free.obj Y)).hom.f =
      R X Y := by
  change (T.η.app X ⊗ₘ T.η.app Y) ≫ R _ _ ≫ (T.μ.app Y ⊗ₘ T.μ.app X) = R X Y
  rw [reassoc_of% (hR.natural (T.η.app X) (T.η.app Y)), tensorHom_comp_tensorHom, T.right_unit,
    T.right_unit]
  exact (congrArg (R X Y ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)

/-- Property. The braided category of modules determines the R-matrix. -/
theorem modulesBraidedCategory_injective {R' : ∀ X Y : C, X ⊗ Y ⟶ T.obj Y ⊗ T.obj X}
    (hR : T.IsRMatrix R) (hR' : T.IsRMatrix R')
    (h : modulesBraidedCategory hR = modulesBraidedCategory hR') : R = R' := by
  funext X Y
  have e := congrArg (fun b => (b.braiding (T.free.obj X) (T.free.obj Y)).hom.f) h
  change (moduleBraiding hR _ _).hom.f = (moduleBraiding hR' _ _).hom.f at e
  rw [← moduleBraiding_free hR, ← moduleBraiding_free hR', e]

end General

section Identity

attribute [local instance] isHopfMonad_identity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Example. The modules of the identity monad have the braiding of the category. -/
theorem modulesBraidedCategory_identity [BraidedCategory C] [RightRigidCategory C] (X Y : C) :
    ((modulesBraidedCategory (isRMatrix_braiding C)).braiding (identityModule X)
      (identityModule Y)).hom.f = (β_ X Y).hom := by
  change (β_ X Y).hom ≫ (𝟙 Y ⊗ₘ 𝟙 X) = _
  simp

end Identity

section Lines

open RibbonBalancedSanity

attribute [local instance] isHopfMonad_identity

/-- Value. For graded lines with the braiding `2 ^ (a c)` the modules of the identity monad in the
degrees `1` and `3` are braided by the scalar `8`, where the mirror braiding has `1 / 8`. -/
theorem modulesBraidedCategory_lines :
    v ((modulesBraidedCategory (isRMatrix_braiding (Ln ℤ))).braiding
      (identityModule ⟨1⟩) (identityModule ⟨3⟩)).hom.f = 8 := by
  refine (congrArg v (modulesBraidedCategory_identity (⟨1⟩ : Ln ℤ) ⟨3⟩)).trans
    ((v_braidingZ ⟨1⟩ ⟨3⟩).trans ?_)
  norm_num

end Lines

end Published.HopfMonad.ModuleBraidingSanity

end
