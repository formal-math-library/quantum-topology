import Canon.PrTensor.Presentation.Proofs.Duals.CentreFunctor

/-!
# Translating objects of centred bimodules

A centred structure on a bimodule gives translating objects of the values of the first central
functor. As translating objects along an invertible bimodule are unique, isomorphic values of
first central functors have isomorphic second values.

* `BraidedDualizability.BrTensModel.Duals.centredTranslation`
* `BraidedDualizability.BrTensModel.Duals.nonempty_iso_of_centred`
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel.Duals

open Canon BraidedDualizability.Objects

universe w v u v₀ u₀ v₁ u₁

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {T₁ : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier}
  {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier D.carrier}
  {A : Type u₀} [Category.{v₀} A] [MonoidalCategory A]
  {F : A ⥤ DrinfeldCenter C.carrier} {_ : F.Monoidal} {G : A ⥤ DrinfeldCenter D.carrier}
  {_ : G.Monoidal}
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {F' : B ⥤ DrinfeldCenter C.carrier} {_ : F'.Monoidal} {G' : B ⥤ DrinfeldCenter D.carrier}
  {_ : G'.Monoidal}

/-- The translating object given by a centred structure. -/
noncomputable def centredTranslation (η : CenteredStructure k F G M.carrier) (a : A) :
    Translation M (F.obj a) where
  obj := (G.obj a).1
  iso := η.iso a
  naturality g := η.naturality_right a g
  iso_left_action c m := by
    simp [η.iso_left_action a c m, centreCross_hom]

/-- Centred structures with isomorphic first values have isomorphic second values. -/
theorem nonempty_iso_of_centred
    (hT₁ : T₁.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (η : CenteredStructure k F G M.carrier) (η' : CenteredStructure k F' G' M.carrier) {a : A}
    {b : B} (f : F.obj a ≅ F'.obj b) : Nonempty ((G.obj a).1 ≅ (G'.obj b).1) := by
  obtain ⟨g, -⟩ := exists_carriesIso hT₁ hT₂ (centredTranslation η a) (centredTranslation η' b) f
  exact ⟨g⟩

end BraidedDualizability.BrTensModel.Duals
