import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedValues
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TwoColours
import Canon.TangleGeneral.Glued.Proofs.FamilyMembers

/-!
# The values of the prescribed sections at the ends

Configurations in two colours without points are read as configurations without points, so the
readings along turns keep the empty configurations.  At each colour the section of configurations
that a theory prescribes has as value the family of values of the theory at the points whose
labels are those of that end of the turns.

## Main definitions

* `TangleGeneral.DimensionOne.endParams k b`: the labels of an end over the families of turns.

## Main results

* `TangleGeneral.DimensionOne.keepsBase_timedEmpty`: readings keep the empty configurations.
* `TangleGeneral.DimensionOne.pointedConfigSection_values`: the square of values.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HigherBord HigherTangle
open HigherCat (representable representableBoundaryι cellIndex)
open Canon (mapSpace)
open TangleGeneral.Generation (Turn smoothTurnSet)
open TangleGeneral.Glued
open TangleGeneral.Local (Diagram graph graphApp singMap)
open TangleGeneral.Slices (SlicedLabel labelPlane)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {R : Diagram (k + (0 + 1))} (g : timedLabelled (labelPlane 0 k 0) ⟶ R)

/-- **Readings keep the empty configurations.** -/
theorem keepsBase_timedEmpty :
    KeepsBase g (timedEmpty (basePlanes k Bool)) (timedEmpty (labelPlane 0 k 0) ≫ g) := by
  intro m s
  have e : (prismMap (timedEmpty (basePlanes k Bool))).app m ≫ (graph (configBase k)).app m ≫
      (turnReading k).app m s = (prismMap (timedEmpty (labelPlane 0 k 0))).app m := by
    refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q hq _ ↦ hq.elim) rfl) rfl
    rfl
  exact (by simpa only [Category.assoc] using congrArg (· ≫ (prismMap g).app m) e :)

variable (k) in
/-- The labels of an end over the families of turns. -/
def endParams (b : Bool) :
    turns k ⟶ ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (SlicedLabel 0 k 0) where
  app L := ↾fun s ↦ endLabel.comp
    ((show C(ExtSimplex L.unop.len, Turn 0 k) from s.1).prodMk (ContinuousMap.const _ b))
  naturality _ _ _ := rfl

/-- The value of a section at a colour is the value at the labels of that end. -/
theorem pull_configBase_point (b : Bool) (Z : Diagram (k + (0 + 1))) :
    (turnReading k).pull Z ≫ singMap (graph (configBase k)) Z ≫
        mapSpace.precomp
          (Local.insertAt _ (boolVertex b) ≫ timedPointFamily (basePlanes k Bool)) Z =
      (endParams k b ▷ _ ≫ _ ◁ mapSpace.precomp (timedPointFamily (labelPlane 0 k 0)) Z ≫
        Local.member _ Z _) := by
  let c := prismMap (Local.insertAt (representable.{0} (cellIndex (k + (0 + 1)) k)) (boolVertex b) ≫
    timedPointFamily (basePlanes k Bool))
  have h := SimplexFamily.pull_eq_member (Z := Z)
    ((SimplexFamily.ofNatTrans (turns k) (c ≫ graph (configBase k))).comp (turnReading k))
    (timedPointFamily (labelPlane 0 k 0)) (endParams k b) fun m s ↦ by
      refine diagram_hom_ext fun K L z ↦ ?_
      refine Prod.ext (Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) ?_) ?_
      all_goals rfl
  refine Eq.trans ?_ h
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change c.app l.unop ≫ (graph (configBase k)).app l.unop ≫ (turnReading k).app l.unop x.1 ≫
      (x.2 : timedLabelled (labelPlane 0 k 0) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z) =
    ((c.app l.unop ≫ (graph (configBase k)).app l.unop) ≫ (turnReading k).app l.unop x.1) ≫
      (x.2 : timedLabelled (labelPlane 0 k 0) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z)
  exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

/-- Families of families, evaluated along a map of parameters, are natural. -/
theorem whiskerLeft_comp_params {T L X M M' W : SSet.{0}} (e : T ⟶ L) (u : X ⟶ M) (a : M ⟶ M')
    (m : L ⊗ M' ⟶ W) : T ◁ u ≫ e ▷ M ≫ L ◁ a ≫ m = e ▷ X ≫ L ◁ (u ≫ a) ≫ m := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- A family read along a map of parameters is the restricted family. -/
theorem curry_params {T L X E : SSet.{0}} (e : T ⟶ L) (v : X ⟶ (ihom L).obj E) :
    curry (e ▷ X ≫ uncurry v) = v ≫ (pre e).app E := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]

variable {g} {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))} (x : C.Obj)
  {ε' : IntN (k + (0 + 1)) ⟶ R}

/-- **The value at a colour of the configurations which a theory gives along the turns** is its
family of values at the labels of that end. -/
theorem pointedReading_colourValue (hε : KeepsBase g (timedEmpty (basePlanes k Bool)) ε')
    (hg : timedEmpty (labelPlane 0 k 0) ≫ g = 𝟙 _ ≫ ε') (b : Bool) :
    pointedReading x hε ≫ configToColours (timedEmpty (basePlanes k Bool)) x ≫
        colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b =
      endParams k b ▷ _ ≫
        uncurry (constFibreMap (𝟙 _) g hg x ≫ timedValues (labelPlane 0 k 0) C x) := by
  let Z := Canon.InjectiveReplacement.obj C
  let L := ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (SlicedLabel 0 k 0)
  let εB := timedEmpty (basePlanes k Bool)
  let ι' := constFibreι (representableBoundaryι.{0} (cellIndex (k + (0 + 1)) k)) x
  let ev := constFibreMap (𝟙 _) g hg x ≫ timedValues (labelPlane 0 k 0) C x
  let p := colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x b
  have h₁ : p ≫ ι' = constFibreι εB x ≫ mapSpace.precomp
      (Local.insertAt _ (boolVertex b) ≫ timedPointFamily (basePlanes k Bool)) Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (boundaryFamilies _ _ (timedBoundary_timedEmpty (basePlanes k Bool)) x ≫ ·)
      (Local.map_evVertex ι' (boolVertex b)).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Local.evVertex (boolVertex b) _) (boundaryFamilies_ι _ _ _ x)).trans ?_
    rw [Category.assoc, Category.assoc, Local.tensorMapIso_hom_evVertex,
      Canon.mapSpace.precomp_comp]
  have h₂ : configToColours εB x ≫ constFibreι εB x =
      pullback.fst _ _ ≫ singMap (graph (configBase k)) Z :=
    pullback.lift_fst _ _ _
  have h₃ : pointedReading x hε ≫ pullback.fst _ _ =
      turns k ◁ constFibreι ε' x ≫ readConfigurations g Z :=
    fibreFamily_fst _ _ _
  let u := constFibreι ε' x ≫ mapSpace.precomp g Z
  have h₄ : ev ≫ (ihom L).map ι' = u ≫ mapSpace.precomp (timedPointFamily (labelPlane 0 k 0)) Z ≫
      (Local.tensorMapIso _ Z L).hom := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (constFibreMap _ _ hg x ≫ ·) (boundaryFamilies_ι _ _ _ x)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (constFibreMap_ι _ _ hg x)
  have h₅ : uncurry ev ≫ ι' =
      L ◁ (u ≫ mapSpace.precomp (timedPointFamily (labelPlane 0 k 0)) Z) ≫
        Local.member _ Z L := by
    rw [← uncurry_natural_right, h₄, ← Category.assoc u]
    exact (uncurry_natural_left _ _).trans (congrArg (_ ≫ ·) (uncurry_curry _))
  refine (cancel_mono ι').1 ?_
  refine Eq.trans (b := turns k ◁ u ≫ (turnReading k).pull Z ≫ singMap (graph (configBase k)) Z ≫
    mapSpace.precomp (Local.insertAt _ (boolVertex b) ≫ timedPointFamily (basePlanes k Bool)) Z)
    ?_ ?_
  · rw [Category.assoc, Category.assoc]
    refine (congrArg (fun t ↦ pointedReading x hε ≫ configToColours εB x ≫ t) h₁).trans ?_
    refine (congrArg (pointedReading x hε ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_))
    simp only [u, readConfigurations, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  · refine (congrArg (turns k ◁ u ≫ ·) (pull_configBase_point b Z)).trans ?_
    refine (whiskerLeft_comp_params (endParams k b) u _ _).trans ?_
    exact ((congrArg (endParams k b ▷ _ ≫ ·) h₅).symm).trans (Category.assoc _ _ _).symm

/-- **The square of values**: the values at the two ends of the sections which theories prescribe
are the values of the theories at the labels of the ends. -/
theorem pointedConfigSection_values (hε : KeepsBase g (timedEmpty (basePlanes k Bool)) ε')
    (hg : timedEmpty (labelPlane 0 k 0) ≫ g = 𝟙 _ ≫ ε') :
    pointedConfigSection x hε ≫
        sectionValues (fst (turns k) (pointedConfigurations (timedEmpty (basePlanes k Bool)) x))
          (snd _ _ ≫ configToColours _ x ≫
            colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x true)
          (snd _ _ ≫ configToColours _ x ≫
            colourValue (timedBoundary_timedEmpty (basePlanes k Bool)) x false) =
      (constFibreMap (𝟙 _) g hg x ≫ timedValues (labelPlane 0 k 0) C x) ≫
        lift ((pre (endParams k true)).app _) ((pre (endParams k false)).app _) := by
  refine (pointedConfigSection_sectionValues x hε _ _).trans ?_
  refine Eq.trans ?_ (comp_lift _ _ _).symm
  exact congrArg₂ lift
    ((congrArg curry (pointedReading_colourValue x hε hg true)).trans (curry_params _ _))
    ((congrArg curry (pointedReading_colourValue x hε hg false)).trans (curry_params _ _))

end TangleGeneral.DimensionOne
