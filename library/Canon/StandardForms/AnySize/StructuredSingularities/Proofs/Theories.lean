import Canon.StandardForms.AnySize.LoopTheories
import Canon.StandardForms.AnySize.Proofs.EquivariantMaps
import Canon.StandardForms.AnySize.Proofs.PairsReduction

/-!
# Theories on lifted diagrams with an action, from small targets

The theories on the lift of a small diagram with an action of a simplicial group form a
construction on targets with small support.  With values in a lifted target they are the lifted
theories, with the lifted action.  So evaluation at a lifted cell is a weak equivalence for every
symmetric monoidal complete target as soon as it is one for the small ones.

## Main definitions

* `StandardForms.AnySize.liftedTheoriesFrom F`: the theories, as a construction on targets.
* `StandardForms.AnySize.theoriesLift F Z`: those with values in a lifted target.

## Main results

* `StandardForms.AnySize.isWeakEquivalence_precomp_liftCell`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse CobordismSingularities

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ} {G : SSet.{0}} [GrpObj G]
  {F F' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G}

section Construction

variable (F)

/-- Composition with a map of targets commutes with the action on lifted theories. -/
theorem isModHom_postcomp_liftDiagram {C D : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (i : C ⟶ D) :
    IsModHom (liftSSet.{w} G) (M := (liftedTheories F C).X) (N := (liftedTheories F D).X)
      (coherentNat.postcomp (liftDiagram.{w} F) (Functor.uncurry.map i)) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- The theories on a lifted diagram with an action, as a construction on targets. -/
def liftedTheoriesFrom :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ Mod SSet.{w} (liftSSet.{w} G) where
  obj C := liftedTheories F C
  map i := @Mod.Hom.mk _ _ _ _ _ _ (liftSSet.{w} G) _ _ _
    (coherentNat.postcomp (liftDiagram.{w} F) (Functor.uncurry.map i))
    (isModHom_postcomp_liftDiagram F i)
  map_id C := Mod.hom_ext _ _ ((coherentFrom (liftDiagram.{w} F)).map_id C)
  map_comp i j := Mod.hom_ext _ _ ((coherentFrom (liftDiagram.{w} F)).map_comp i j)

/-- The values of a lifted diagram are small. -/
theorem isSmallDiagram_liftDiagram : IsSmallDiagram (liftDiagram.{w} F) := fun d m =>
  inferInstanceAs (Small.{0} (ULift.{w} ((F.obj d).X.obj m)))

/-- The theories on a lifted diagram have small support. -/
theorem hasSmallSupport_liftedTheoriesFrom :
    HasSmallSupport (liftedTheoriesFrom.{w} F ⋙ Mod.forget _) :=
  HasSmallSupport.coherentFrom (isSmallDiagram_liftDiagram F)

/-- The theories on a lifted diagram with values in Kan levels form a Kan complex. -/
theorem keepsKan_liftedTheoriesFrom : KeepsKan (liftedTheoriesFrom.{w} F ⋙ Mod.forget _) :=
  KeepsKan.coherentFrom (liftDiagram.{w} F)

variable {F}

/-- Restriction of lifted theories along an equivariant map of diagrams is equivariant. -/
theorem isModHom_precomp_liftDiagram (t : F ⟶ F') (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    IsModHom (liftSSet.{w} G) (M := (liftedTheories F' C).X) (N := (liftedTheories F C).X)
      (coherentNat.precomp (Functor.whiskerRight t (Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0}))
        (Functor.uncurry.obj C)) := by
  refine (isModHom_iff_smulApp (liftSSet.{w} G) _ _ _).2 fun c g φ => Subtype.ext ?_
  let t' : liftDiagram.{w} F ⟶ liftDiagram.{w} F' :=
    Functor.whiskerRight t (Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0})
  have : ∀ x, IsModHom (liftSSet.{w} G) (t'.app x) := fun x => liftSSet.isModHom_map (Mod.Hom.hom _)
  exact CoherentFamily.translate_precomp (liftSSet.{w} G) t' (SSet.yonedaEquiv.symm g) φ.1

/-- Restriction of lifted theories along an equivariant map of diagrams, natural in the target. -/
def liftedTheoriesPrecomp (t : F ⟶ F') : liftedTheoriesFrom.{w} F' ⟶ liftedTheoriesFrom.{w} F where
  app C := @Mod.Hom.mk _ _ _ _ _ _ (liftSSet.{w} G) _ _ _
    (coherentNat.precomp (Functor.whiskerRight t (Mod.forget _ ⋙ SSet.uliftFunctor.{w, 0}))
      (Functor.uncurry.obj C)) (isModHom_precomp_liftDiagram t C)
  naturality _ _ i := Mod.hom_ext _ _ (coherentNat.precomp_postcomp _ (Functor.uncurry.map i))

end Construction

section Lift

/-- The group acts on the values of the underlying diagram. -/
abbrev valuesModObj (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) : ModObj G ((F ⋙ Mod.forget _).obj x) :=
  (F.obj x).mod

attribute [local instance] valuesModObj

/-- The maps of the underlying diagram are equivariant. -/
theorem isModHom_values (F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{0} G)
    (x y : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : x ⟶ y) :
    IsModHom G ((F ⋙ Mod.forget _).map f) :=
  (F.map f).isModHom

attribute [local instance] isModHom_values

variable (F) (Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The group acts on the theories with values in a small target. -/
abbrev theoriesModObj : ModObj G (coherentNat (F ⋙ Mod.forget _) (Functor.uncurry.obj Z)) :=
  coherentNat.modObj G (F ⋙ Mod.forget _) (Functor.uncurry.obj Z)

attribute [local instance] theoriesModObj

/-- The theories with values in a lifted target are the lifted theories. -/
def theoriesLift :
    SSet.uliftFunctor.{w, 0}.obj (coherentNat (F ⋙ Mod.forget _) (Functor.uncurry.obj Z)) ≅
      (liftedTheories F (liftGamma.{w} Z)).X :=
  coherentLift (P := F ⋙ Mod.forget _) (P' := liftDiagram.{w} F) (Iso.refl _) Z

/-- The lift of theories respects the actions. -/
theorem carriesAction_theoriesLift : CarriesAction.{w} G (theoriesLift F Z) :=
  fun _ _ _ => rfl

variable {F}

/-- Restriction of theories with values in a lifted target is the lifted restriction. -/
theorem theoriesLift_precomp (t : F ⟶ F') :
    (theoriesLift.{w} F' Z).hom ≫ ((liftedTheoriesPrecomp t).app (liftGamma.{w} Z)).hom =
      SSet.uliftFunctor.{w, 0}.map (coherentNat.precomp (Functor.whiskerRight t (Mod.forget _))
        (Functor.uncurry.obj Z)) ≫ (theoriesLift F Z).hom :=
  coherentLift_precomp _ _ _ _ rfl Z

end Lift

/-- **Evaluation at a lifted cell, from small targets.** -/
theorem isWeakEquivalence_precomp_liftCell {c : Fin n → SimplexCategory} {B : UnitPart c}
    (β : pointedCellDiagram.{0} B ⟶ F ⋙ Mod.forget _)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) →
        IsWeakEquivalence (coherentNat.precomp β (Functor.uncurry.obj Z))) :
    IsWeakEquivalence (coherentNat.precomp (liftCell.{w} β) (Functor.uncurry.obj C)) := by
  refine HasSmallSupport.isWeakEquivalence_app (.coherentFrom (isSmallDiagram_liftDiagram F))
    (.coherentFrom (isSmallDiagram_pointedCellDiagram B)) (coherentFromPrecomp (liftCell.{w} β)) hC
    fun Z hZ hd => ?_
  have hK := hasKanLevels_liftGamma.{w} (hasKanLevels_of_complete hZ)
  refine ⟨KeepsKan.coherentFrom _ _ hK, KeepsKan.coherentFrom _ _ hK,
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (theoriesLift F Z).hom) ?_⟩
  refine (congrArg IsWeakEquivalence (coherentLift_precomp (pointedCellLift B) (Iso.refl _) β
    (liftCell.{w} β) rfl Z)).mpr ?_
  exact (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (h Z hZ hd)).comp
    (isWeakEquivalence_of_isIso _)

end StandardForms.AnySize

end
