import Canon.Lemmas.Links3.ModuleCategory.ProdAction
import Canon.PrTensor.Central
import Canon.TensorCat.BimoduleStructure

/-!
# The bimodule category of a monoidal functor to endofunctors

A left module category over `C` is a monoidal functor from `C` to the category of endofunctors.
In the same way a monoidal functor `F` from `C × Dᵐᵒᵖ`, where the tensor product of `D` is reversed,
to the endofunctors of `M` makes `M` a `C`–`D`-bimodule category: it multiplies by `C` on the left
and by `D` on the right.

## Main definition

* `Published3.bimoduleOfEndofunctors F`: the bimodule category structure on `M`.
-/

universe v₁ v₂ u₁ u₂

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal

variable {C D : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M] (F : C × Dᴹᵒᵖ ⥤ (M ⥤ M)ᴹᵒᵖ) [F.Monoidal]

/-- The isomorphism of `F (𝟙, d) ∘ F (c, 𝟙)` with `F (c, 𝟙) ∘ F (𝟙, d)`, both of which are
`F (c, d)`. -/
def exchangeIso (c : C) (d : D) :
    F.obj (𝟙_ C, mop d) ⊗ F.obj (c, 𝟙_ Dᴹᵒᵖ) ≅ F.obj (c, 𝟙_ Dᴹᵒᵖ) ⊗ F.obj (𝟙_ C, mop d) :=
  Functor.Monoidal.μIso F (𝟙_ C, mop d) (c, 𝟙_ Dᴹᵒᵖ) ≪≫
    F.mapIso (Iso.prod (λ_ c ≪≫ (ρ_ c).symm) (ρ_ (mop d) ≪≫ (λ_ (mop d)).symm)) ≪≫
      (Functor.Monoidal.μIso F (c, 𝟙_ Dᴹᵒᵖ) (𝟙_ C, mop d)).symm

theorem exchangeIso_unmop_app (c : C) (m : M) (d : D) :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop F
    (exchangeIso F c d).unmop.app m = ModuleFold.exchange c m d := by
  ext
  have e : (F.mapIso (Iso.prod (λ_ c ≪≫ (ρ_ c).symm) (ρ_ (mop d) ≪≫ (λ_ (mop d)).symm))).hom =
      F.map (ModuleFold.boxRL c d).hom ≫ F.map (ModuleFold.boxLR c d).inv :=
    F.map_comp (ModuleFold.boxRL c d).hom (ModuleFold.boxLR c d).inv
  have e' : (exchangeIso F c d).hom = (Functor.LaxMonoidal.μ F _ _ ≫
      F.map (ModuleFold.boxRL c d).hom) ≫ F.map (ModuleFold.boxLR c d).inv ≫
        Functor.OplaxMonoidal.δ F _ _ := by
    rw [Category.assoc, ← Category.assoc (F.map _) (F.map _), ← e]
    rfl
  exact congrArg (fun t => t.unmop.app m) e'

/-- The **bimodule category of a monoidal functor** `F` from `C × Dᵐᵒᵖ` to the endofunctors
of `M`: the actions are `c ⊙ m = F (c, 𝟙) m` and `m ⊙ d = F (𝟙, d) m`, and the monoidal structure
of `F` identifies both `(c ⊙ m) ⊙ d` and `c ⊙ (m ⊙ d)` with `F (c, d) m`.

Convention: `F` is a functor of pairs, not of objects of the Deligne product of `C` and `Dᵐᵒᵖ`; endofunctors are multiplied by `F ⊗ G = F ∘ G`, which in Mathlib is the reversed tensor product `(M ⥤ M)ᴹᵒᵖ`.
See more: egno-tensor-categories p.149 ; egno-tensor-categories p.153 -/
def bimoduleOfEndofunctors : TensorCat.BimoduleStructure C D M where
  leftAction :=
    MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ F)
  rightAction :=
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
      (Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ F)
    MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
  middle c m d := (exchangeIso F c d).unmop.app m
  middle_hom_naturality {X X' m m' Z Z'} f g h := by
    rw [exchangeIso_unmop_app, exchangeIso_unmop_app]
    let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop F
    have e := ModuleFold.exchange_naturality f g h
    simp only [MonoidalLeftAction.actionHom_def] at e
    exact e
  pentagon_left X Y m Z := by
    rw [exchangeIso_unmop_app, exchangeIso_unmop_app, exchangeIso_unmop_app]
    let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop F
    exact ModuleFold.exchange_left X Y m Z
  pentagon_right X m W Z := by
    rw [exchangeIso_unmop_app, exchangeIso_unmop_app, exchangeIso_unmop_app]
    let _ := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop F
    exact ModuleFold.exchange_right X m W Z

end Published3
