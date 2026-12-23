import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.Lemmas.StandardForms.AnySize.TangleTowerLift
import Canon.StandardForms.AnySize.TangleTower.Proofs.Support

/-!
# The limit of the tower depends on small pieces of the target

At each multi-index, field theories and the homotopy limit of the tower of monoidal functors out of
tangles are constructions on the target, and the map between them is natural.  Both constructions
have small support.

## Main definitions

* `StandardForms.AnySize.theoriesAt K`: field theories at the multi-index `K`.
* `StandardForms.AnySize.limitAt K`: the homotopy limit of the tower at `K`.
* `StandardForms.AnySize.toLimitAt K`: the natural map between them.

## Main results

* `StandardForms.AnySize.hasSmallSupport_theoriesAt`,
  `StandardForms.AnySize.hasSmallSupport_limitAt`: both have small support.
* `StandardForms.AnySize.keepsKan_limitAt`: the limit is a Kan complex for targets with Kan levels.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord HigherTangle
open CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

/-- A restriction along an equality of functors is natural in the restricted diagram. -/
theorem eqToHom_comp_whiskerLeft {A B E : Type*} [Category A] [Category B] [Category E]
    {Ψ Ψ' : A ⥤ B} (e : Ψ = Ψ') {X X' : B ⥤ E} (i : X ⟶ X') :
    eqToHom (congrArg (· ⋙ X) e) ≫ Functor.whiskerLeft Ψ' i =
      Functor.whiskerLeft Ψ i ≫ eqToHom (congrArg (· ⋙ X') e) := by
  subst e
  simp

/-- The maps of coherent transformations along functors of shapes are natural in the target. -/
theorem coherentHom_map_comp_postcomp {n : ℕ} {D D' : Type} [SmallCategory D] [SmallCategory D']
    {P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ} {P' : D' ⥤ (Fin n → SimplexCategory)ᵒᵖ}
    {F G G₁ : D ⥤ SSet.{w}} {F' G' G₁' : D' ⥤ SSet.{w}} (Φ : D' ⥤ D) (h : Φ ⋙ P = P')
    (α : F' ⟶ Φ ⋙ F) {β : Φ ⋙ G ⟶ G'} {β₁ : Φ ⋙ G₁ ⟶ G₁'} {γ : G ⟶ G₁} {γ' : G' ⟶ G₁'}
    (e : β ≫ γ' = Functor.whiskerLeft Φ γ ≫ β₁) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (coherentHom.map Φ h α β).app K ≫ coherentNat.postcomp _ γ' =
      coherentNat.postcomp _ γ ≫ (coherentHom.map Φ h α β₁).app K := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext (funext fun l =>
    funext fun σ => ?_)
  exact congrArg (((coherentNat.precomp _ _).app q ((coherentNat.reindex Φ _ _).app q φ)).1 l σ ≫ ·)
    (congr_app e σ.right)

variable {k : ℕ} (K : (Fin k → SimplexCategory)ᵒᵖ)

/-- A map of targets, on the underlying structures with their units. -/
def pointedMap (m : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} k} (i : C ⟶ C') :
    underlyingEm.pointed m C ⟶ underlyingEm.pointed m C' :=
  Functor.whiskerLeft (arrowFunctor (deloopIndexUnit m k)) (Functor.uncurry.map i)

/-- The identification of the structure for `m` inside the one for `m + 1` is natural. -/
theorem eqToHom_comp_pointedMap (m : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} k}
    (i : C ⟶ C') :
    eqToHom (prod_insertIndex_comp_pointed m C) ≫ pointedMap m i =
      Functor.whiskerLeft ((𝟭 (Fin 2)).prod (insertIndex m k).op) (pointedMap (m + 1) i) ≫
        eqToHom (prod_insertIndex_comp_pointed m C') :=
  eqToHom_comp_whiskerLeft (prod_insertIndex_comp_arrowFunctor_deloopIndexUnit m k)
    (Functor.uncurry.map i)

/-- Monoidal functors out of the lifted tangles of codimension `m`, at a multi-index, as a
construction on the target. -/
def stageAt (m : ℕ) : (SegalGamma ⥤ NUpleSimplicialSpace.{w} k) ⥤ SSet.{w} :=
  coherentInto (liftTang.{w} m k ⊗ ((CategoryTheory.Prod.snd (Fin 2)
      (Fin (m + k) → SimplexCategory)ᵒᵖ ⋙ (tailIndex m k).op) ⋙
        (NUpleSimplicialSpace.cell.{w} k).obj K.unop))
    (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (arrowFunctor (deloopIndexUnit m k)))

/-- Restriction along stabilisation is natural in the target. -/
theorem liftedFunctorTransition_stageAt_map (m : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} k}
    (i : C ⟶ C') :
    (liftedFunctorTransition m C).app K ≫ (stageAt K m).map i =
      (stageAt K (m + 1)).map i ≫ (liftedFunctorTransition m C').app K :=
  coherentHom_map_comp_postcomp (F := liftTang.{w} (m + 1) k) (F' := liftTang.{w} m k)
    ((𝟭 (Fin 2)).prod (insertIndex m k).op) (prod_insertIndex_comp_snd m k)
    (Functor.whiskerRight (Tang.stabilisationPointed m k) SSet.uliftFunctor.{w, 0})
    (eqToHom_comp_pointedMap m i) K

/-- The tower of monoidal functors out of lifted tangles, at a multi-index, as a construction on
the target. -/
def towerAt : (SegalGamma ⥤ NUpleSimplicialSpace.{w} k) ⥤ (ℕᵒᵖ ⥤ SSet.{w}) where
  obj C := liftedFunctorTower k C ⋙ (evaluation _ _).obj K
  map {C C'} i := NatTrans.ofOpSequence (fun m => (stageAt K m).map i) fun m => by
    have e := liftedFunctorTransition_stageAt_map K m i
    rw [← liftedFunctorTower_map, ← liftedFunctorTower_map] at e
    exact e
  map_id C := NatTrans.ext (funext fun m => (stageAt K m.unop).map_id C)
  map_comp i j := NatTrans.ext (funext fun m => (stageAt K m.unop).map_comp i j)

/-- Field theories on the lifted framed bordisms, at a multi-index, as a construction on the
target. -/
def theoriesAt : (SegalGamma ⥤ NUpleSimplicialSpace.{w} k) ⥤ SSet.{w} :=
  coherentFrom (Functor.uncurry.obj (liftGamma.{w} (PBordFrGamma k k)) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin k → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{w} k).obj K.unop))

/-- Restriction from framed bordisms to tangles is natural in the target. -/
theorem liftedRestriction_stageAt_map (m : ℕ) {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} k}
    (i : C ⟶ C') :
    (liftedRestriction m C).app K ≫ (stageAt K m).map i =
      (theoriesAt K).map i ≫ (liftedRestriction m C').app K :=
  coherentHom_map_comp_postcomp (F := Functor.uncurry.obj (liftGamma.{w} (PBordFrGamma k k)))
    (F' := liftTang.{w} m k) (arrowFunctor (deloopIndexUnit m k))
    (arrowFunctor_deloopIndexUnit_comp_snd m k) (liftTang.toBord m k) (γ := Functor.uncurry.map i)
    (γ' := pointedMap m i) ((Category.id_comp _).trans (Category.comp_id _).symm) K

/-- The map into a homotopy limit given by a strict cone is natural, at each multi-index. -/
theorem levelwiseHolim_lift_comp_postcomp {n : ℕ} {J : Type} [SmallCategory J]
    {X X' : J ⥤ NUpleSimplicialSpace.{w} n} {Y Y' : NUpleSimplicialSpace.{w} n}
    {c : (Functor.const J).obj Y ⟶ X} {c' : (Functor.const J).obj Y' ⟶ X'}
    (K : (Fin n → SimplexCategory)ᵒᵖ) {f : Y.obj K ⟶ Y'.obj K}
    {t : X ⋙ (evaluation _ _).obj K ⟶ X' ⋙ (evaluation _ _).obj K}
    (h : ∀ j, (c.app j).app K ≫ t.app j = f ≫ (c'.app j).app K) :
    (levelwiseHolim.lift X c).app K ≫ coherentNat.postcomp _ t =
      f ≫ (levelwiseHolim.lift X' c').app K := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun m =>
    funext fun σ => ?_)
  ext r a
  exact (ConcreteCategory.congr_hom (congr_app (h σ.right) r)
    ((Y.obj K).map (SSet.stdSimplex.objEquiv a.2.2).op z)).trans
    (congrArg (((c'.app σ.right).app K).app r)
      (NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv a.2.2).op z))

/-- The homotopy limit of the tower, at a multi-index, as a construction on the target. -/
def limitAt : (SegalGamma ⥤ NUpleSimplicialSpace.{w} k) ⥤ SSet.{w} :=
  coherentInto (𝟙_ (ℕᵒᵖ ⥤ SSet.{w})) (towerAt K)

/-- The map from field theories to the limit of the tower is natural in the target. -/
theorem liftedToTowerLimit_comp_limitAt_map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} k}
    (i : C ⟶ C') :
    (liftedToTowerLimit k C).app K ≫ (limitAt K).map i =
      (theoriesAt K).map i ≫ (liftedToTowerLimit k C').app K :=
  levelwiseHolim_lift_comp_postcomp (X := liftedFunctorTower k C)
    (X' := liftedFunctorTower k C') (Y := symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C)
    (Y' := symmMonoidalFun (liftGamma.{w} (PBordFrGamma k k)) C') K (f := (theoriesAt K).map i)
    (t := (towerAt K).map i) fun j => liftedRestriction_stageAt_map K j.unop i

/-- The map from field theories to the limit of the tower, at a multi-index, as a map of
constructions on the target. -/
def toLimitAt : theoriesAt.{w} K ⟶ limitAt K where
  app C := (liftedToTowerLimit k C).app K
  naturality _ _ i := (liftedToTowerLimit_comp_limitAt_map K i).symm

/-- Field theories at a multi-index have small support. -/
theorem hasSmallSupport_theoriesAt : HasSmallSupport (theoriesAt.{w} K) :=
  .coherentFrom (isSmallDiagram_tensor_cell (isSmallDiagram_liftGamma _) K.unop)

/-- Monoidal functors out of lifted tangles, at a multi-index, have small support. -/
theorem hasSmallSupport_stageAt (m : ℕ) : HasSmallSupport (stageAt.{w} K m) :=
  .coherentInto (fun d q => inferInstanceAs (Small.{0}
    (ULift.{w} (((arrowFunctor (Tang.empty 0 m k)).obj d).obj q) × ULift.{w} (Quot _))))
    fun d => .levelOf ((arrowFunctor (deloopIndexUnit m k)).obj d).1 _

/-- The homotopy limit of the tower at a multi-index has small support. -/
theorem hasSmallSupport_limitAt : HasSmallSupport (limitAt.{w} K) :=
  .coherentInto (fun _ _ => inferInstanceAs (Small.{0} PUnit)) fun m =>
    hasSmallSupport_stageAt K m.unop

/-- Monoidal functors out of lifted tangles into Kan levels form a Kan complex at each
multi-index. -/
theorem keepsKan_stageAt (m : ℕ) : KeepsKan (stageAt.{w} K m) :=
  .coherentInto _ fun d => .levelOf ((arrowFunctor (deloopIndexUnit m k)).obj d).1 _

/-- The homotopy limit of the tower is a Kan complex at each multi-index when the target has Kan
levels. -/
theorem keepsKan_limitAt : KeepsKan (limitAt.{w} K) :=
  .coherentInto _ fun m => keepsKan_stageAt K m.unop

end StandardForms.AnySize
