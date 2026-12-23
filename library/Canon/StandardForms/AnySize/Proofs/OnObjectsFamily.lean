import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseDuals
import Canon.Lemmas.StandardForms.AnySize.OnObjectsMap

/-!
# Full sub-(∞,2)-categories along maps of different universes

A natural family of maps between 2-fold Segal spaces of two universes and a map of indices act on
the full sub-(∞,2)-categories on two families of objects, and take arrows with labelled ends to
their images.

## Main definitions

* `StandardForms.AnySize.onObjectsFamily T φ h`

## Main results

* `StandardForms.AnySize.onObjectsFamily_labelledArrow`
-/

universe a b

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMapOfEq)
open CobordismProgram (levelRelabel)

noncomputable section

namespace StandardForms.AnySize

variable {X : NUpleSimplicialSpace.{a} 2} {Y : NUpleSimplicialSpace.{b} 2} (T : UTrans X Y)
  {ι : Type a} {κ : Type b} {x : ι → X.Obj} {y : κ → Y.Obj} (φ : ι → κ)
  (h : ∀ i, T.obj (x i) = y (φ i))

/-- The family on the levels. -/
def levelFamily : UTrans (Functor.uncurry.obj ((splitFirst 1).obj X))
    (Functor.uncurry.obj ((splitFirst 1).obj Y)) where
  app p := T.app (op ((consFunctor 1).obj (p.1.unop, p.2.unop)))
  natural _ := (T.natural _).comp (T.natural _)

/-- The family on the powers of the discrete diagrams of indices. -/
def indexFamily : UTrans
    (Functor.uncurry.obj ((vertexPowers 1).obj
      (NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type a)).obj ι))))
    (Functor.uncurry.obj ((vertexPowers 1).obj
      (NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type b)).obj κ)))) where
  app _ := { app := fun _ s v => φ (s v), naturality := fun _ _ => rfl }
  natural _ := fun _ _ => rfl

/-- The family on the powers of the levels with first index `0`. -/
def powerFamily : UTrans
    (Functor.uncurry.obj ((vertexPowers 1).obj (((splitFirst 1).obj X).obj (op ⦋0⦌))))
    (Functor.uncurry.obj ((vertexPowers 1).obj (((splitFirst 1).obj Y).obj (op ⦋0⦌)))) where
  app p :=
    { app := fun m s v => (T.app (op ((consFunctor 1).obj (⦋0⦌, p.2.unop)))).app m (s v)
      naturality := fun g s => funext fun v => (T.app _).naturality g (s v) }
  natural _ := fun m _ => funext fun _ => T.natural _ m _

/-- The families commute with the maps to the vertices. -/
theorem commutes_vertexMaps : (levelFamily T).Commutes (powerFamily T)
    (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X)))
    (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj Y))) :=
  fun _ m s => funext fun _ => T.natural _ m s

include h in
/-- The families commute with the powers of the points of the families of objects. -/
theorem commutes_labelPowers : (indexFamily φ).Commutes (powerFamily T)
    (Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x)))
    (Functor.uncurry.map ((vertexPowers 1).map (labelPoints Y y))) :=
  fun _ _ s => funext fun v => ((T.app _).naturality _ _).trans
    (congrArg _ ((T.natural _ _ (x (s v))).trans (congrArg _ (h (s v)))))

/-- The family on the full sub-(∞,2)-categories on two families of objects. -/
def onObjectsFamily (i : SimplexCategoryᵒᵖ) :
    UTrans ((onObjects X x).obj i) ((onObjects Y y).obj i) where
  app j := (UTrans.fibreProduct (commutes_vertexMaps T) (commutes_labelPowers T φ h)).app
    (i, op fun _ => j.unop)
  natural θ := (UTrans.fibreProduct (commutes_vertexMaps T) (commutes_labelPowers T φ h)).natural
    (Prod.mkHom (𝟙 i) ((Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op.map θ))

/-- The families commute with the maps of the first direction. -/
theorem commutes_onObjectsFamily {i i' : SimplexCategoryᵒᵖ} (θ : i ⟶ i') :
    (onObjectsFamily T φ h i).Commutes (onObjectsFamily T φ h i') ((onObjects X x).map θ)
      ((onObjects Y y).map θ) := fun j =>
  (UTrans.fibreProduct (commutes_vertexMaps T) (commutes_labelPowers T φ h)).natural
    (Prod.mkHom θ (𝟙 (op fun _ : Fin 1 => j.unop)))

/-- The family on the truncations. -/
def truncFamily : UTrans ((truncation 1 1).obj X) ((truncation 1 1).obj Y) where
  app k := T.app ((appendZeroFunctor 1 1).op.obj k)
  natural _ := T.natural _

/-- The families commute with taking the object of an object of the truncation. -/
theorem obj_ofTruncObj {z : ((truncation 1 1).obj X).Obj} {z' : ((truncation 1 1).obj Y).Obj}
    (h : (truncFamily T).obj z = z') : T.obj (ofTruncObj X z) = ofTruncObj Y z' :=
  (T.natural _ _ z).trans (congrArg _ h)

/-- **Labelled arrows along families**: an arrow with labelled ends goes to its image, with the
images of the labels. -/
theorem onObjectsFamily_labelledArrow {x : ι → ((truncation 1 1).obj X).Obj}
    {y : κ → ((truncation 1 1).obj Y).Obj} (h : ∀ i, (truncFamily T).obj (x i) = y (φ i)) (i j : ι)
    (u : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    pt (onObjectsFamily T φ (fun i => obj_ofTruncObj T (h i)) (op ⦋1⦌)) (labelledArrow X x i j u) =
      labelledArrow Y y (φ i) (φ j) (((truncFamily T).homSpace (h i) (h j)).obj u) := by
  refine UHom.commutes_map _ _ _ _
    (UTrans.Commutes.lift ((truncFamily T).commutes_curry_map _)
      ((truncFamily T).commutes_curry_map _) (op (zeroIndex 0)))
    (UTrans.Commutes.lift ((truncFamily T).commutes_objPoint (h i))
      ((truncFamily T).commutes_objPoint (h j)) (op (zeroIndex 0)))
    (commutes_vertexMaps T (op ⦋1⦌, op fun _ => ⦋0⦌))
    (commutes_labelPowers T φ (fun i => obj_ofTruncObj T (h i)) (op ⦋1⦌, op fun _ => ⦋0⦌))
    ?_ ?_ ?_ (op ⦋0⦌) u
  · exact T.natural (levelRelabel ⦋1⦌).op
  · intro m s
    refine funext fun v => ?_
    revert v
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · intro m s
    refine funext fun v => ?_
    revert v
    exact Fin.forall_fin_two.2 ⟨T.natural (levelRelabel ⦋0⦌).op m s.1,
      T.natural (levelRelabel ⦋0⦌).op m s.2⟩

end StandardForms.AnySize
