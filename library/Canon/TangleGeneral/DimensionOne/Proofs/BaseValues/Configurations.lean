import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.EndLabels
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Families
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.PairsFibre
import Canon.TangleGeneral.Generation.Proofs.SmoothParameters
import Canon.TangleGeneral.Glued.Proofs.Evaluation
import Canon.TangleGeneral.Glued.Proofs.FibreFamilies

/-!
# Configurations at the ends of extrema, and the sections that theories prescribe

Over a family of turns the configurations in two colours are read as labelled slices by the
labels of the two ends.  So a map out of a diagram into which the labelled slices go gives, over
each family of turns, a map out of the configurations over that simplex: a section of
configurations over the turns.  Over an object, the configurations which are constant on the empty
tangles form a fibre, whose values in two colours are a trivial fibration.

## Main definitions

* `TangleGeneral.DimensionOne.turnReading k`: the configurations read along families of turns.
* `TangleGeneral.DimensionOne.configurations k Z`, `pointedConfigurations ε x`: maps out of the
  configurations, and those over an object.
* `TangleGeneral.DimensionOne.configSection g Z`, `pointedConfigSection`: the sections.

## Main results

* `TangleGeneral.DimensionOne.rlp_configToColours`: the values in two colours are a trivial
  fibration.
* `TangleGeneral.DimensionOne.pointedConfigSection_map`: the sections over an object are those of
  their maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SimplexCategory HigherBord HigherTangle
open Canon (mapSpace)
open TangleGeneral.Generation (Turn smoothTurnSet)
open TangleGeneral.Glued
open TangleGeneral.Local (Diagram prism prismed graph sing singMap)
open TangleGeneral.Pointed (constPoint)
open TangleGeneral.Slices (SlicedLabel labelPlane)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The families of turns with smooth starting directions, as a simplicial set. -/
abbrev turns : SSet.{0} := (smoothTurnSet 0 k : SSet.{0})

variable {k}

/-- The labels of two colours over a family of turns. -/
abbrev turnLabels {m : SimplexCategory} (s : (turns k).obj (op m)) :
    C(ExtSimplex m.len × Bool, SlicedLabel 0 k 0) :=
  endLabel.comp ((show C(ExtSimplex m.len, Turn 0 k) from s.1).prodMap (ContinuousMap.id Bool))

variable (k) in
/-- **Configurations in two colours read along families of turns** by the labels of the ends. -/
def turnReading : SimplexFamily (turns k) (prismed (configFamily k))
    (prism (timedLabelled (labelPlane 0 k 0))) :=
  SimplexFamily.read (fun _ s ↦ timedMap (turnLabels s) fun _ ↦ rfl) fun g s ↦ by
    refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Labels.LabelledSimplex.ext_label ?_ fun q _ _ ↦ ?_) rfl <;> rfl

variable (k) in
/-- The maps out of the configurations over the simplices. -/
abbrev configurations (Z : Diagram (k + (0 + 1))) : SSet.{0} :=
  sing (prismed (configFamily k)) Z

variable {R : Diagram (k + (0 + 1))} (g : timedLabelled (labelPlane 0 k 0) ⟶ R)

/-- The map out of the configurations that a map out of `R` gives at a family of turns. -/
def readConfigurations (Z : Diagram (k + (0 + 1))) :
    turns k ⊗ mapSpace R Z ⟶ configurations k Z :=
  turns k ◁ mapSpace.precomp g Z ≫ (turnReading k).pull Z

/-- **The section of configurations that a map out of `R` prescribes.** -/
def configSection (Z : Diagram (k + (0 + 1))) :
    mapSpace R Z ⟶ sectionSpace (fst (turns k) (configurations k Z)) :=
  familySection (readConfigurations g Z)

variable {A₀ : Diagram (k + (0 + 1))} (ε : A₀ ⟶ timedLabelled (basePlanes k Bool))

/-- The restriction of maps out of configurations to a base of those with two colours. -/
abbrev configRestrict (Z : Diagram (k + (0 + 1))) : configurations k Z ⟶ mapSpace A₀ Z :=
  singMap (graph (configBase k)) Z ≫ mapSpace.precomp ε Z

/-- The readings keep the base. -/
abbrev KeepsBase (ε' : A₀ ⟶ R) : Prop :=
  ∀ m (s : (turns k).obj (op m)),
    (prismMap ε).app m ≫ (graph (configBase k)).app m ≫ (turnReading k).app m s ≫
      (prismMap g).app m = (prismMap ε').app m

variable {g ε}

/-- Readings which keep the base commute with restriction to it. -/
theorem readConfigurations_restrict {ε' : A₀ ⟶ R} (hε : KeepsBase g ε ε')
    (Z : Diagram (k + (0 + 1))) :
    readConfigurations g Z ≫ configRestrict ε Z = snd _ _ ≫ mapSpace.precomp ε' Z := by
  refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have h := congrArg (· ≫ (x.2 : R ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Z))
    (hε l.unop x.1)
  exact (by simpa only [Category.assoc] using h :)

variable {C : HigherCat.NUpleSimplicialSpace.{0} (k + (0 + 1))} (x : C.Obj)

variable (ε) in
/-- The maps out of configurations constant at `x` on the base. -/
abbrev pointedConfigurations : SSet.{0} :=
  pullback (configRestrict ε (Canon.InjectiveReplacement.obj C)) (constPoint A₀ C x)

variable (ε) in
/-- The values in two colours of configurations over `x`. -/
abbrev configToColours : pointedConfigurations ε x ⟶ constFibre ε x :=
  pullback.map _ _ (mapSpace.precomp ε (Canon.InjectiveReplacement.obj C)) _
    (singMap (graph (configBase k)) (Canon.InjectiveReplacement.obj C)) (𝟙 _) (𝟙 _)
    (Category.comp_id _) (by simp)

variable (ε) in
/-- **The values in two colours are a trivial fibration.** -/
theorem rlp_configToColours (hT : Local.IsTarget (Canon.InjectiveReplacement.obj C)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (configToColours ε x) :=
  rlp_fibre (q' := mapSpace.precomp ε (Canon.InjectiveReplacement.obj C)) rfl
    (rlp_singMap_configBase hT) _

variable {ε' : A₀ ⟶ R}

/-- The map out of the configurations over `x` that a map over `x` gives at a family of turns. -/
def pointedReading (hε : KeepsBase g ε ε') :
    turns k ⊗ constFibre ε' x ⟶ pointedConfigurations ε x :=
  fibreFamily (readConfigurations g _) (readConfigurations_restrict hε _) (constPoint A₀ C x)

/-- **The section over `x` that a map over `x` prescribes.** -/
def pointedConfigSection (hε : KeepsBase g ε ε') :
    constFibre ε' x ⟶ sectionSpace (fst (turns k) (pointedConfigurations ε x)) :=
  familySection (pointedReading x hε)

/-- **The sections over `x` are those of their maps.** -/
theorem pointedConfigSection_map (hε : KeepsBase g ε ε') :
    pointedConfigSection x hε ≫ sectionSpaceMap (turns k ◁ pullback.fst _ _) (whiskerLeft_fst _ _) =
      constFibreι ε' x ≫ configSection g (Canon.InjectiveReplacement.obj C) := by
  refine pullback.hom_ext ?_ (toUnit_unique _ _)
  rw [Category.assoc, Category.assoc]
  refine (congrArg (pointedConfigSection x hε ≫ ·) (sectionSpaceMap_ι _ _)).trans ?_
  rw [pointedConfigSection, familySection_ι_map, configSection, familySection,
    pullback.lift_fst, ← curry_natural_left, lift_whiskerLeft, comp_lift, whiskerLeft_fst,
    pointedReading, fibreFamily_fst]

/-- **Values at two ends are a trivial fibration over turns and values**, when the values in two
colours are. -/
theorem rlp_configurations_values (hT : Local.IsTarget (Canon.InjectiveReplacement.obj C))
    {E : SSet.{0}} {p q : constFibre ε x ⟶ E}
    (h : (MorphismProperty.monomorphisms SSet.{0}).rlp (lift p q)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (lift (fst (turns k) (pointedConfigurations ε x))
        (lift (snd _ _ ≫ configToColours ε x ≫ p) (snd _ _ ≫ configToColours ε x ≫ q))) := by
  rw [← comp_lift, ← comp_lift]
  exact rlp_lift_fst_snd _ (MorphismProperty.comp_mem _ _ _ (rlp_configToColours ε x hT) h)

/-- The values at the ends of the sections over `x`. -/
theorem pointedConfigSection_sectionValues (hε : KeepsBase g ε ε') {E : SSet.{0}}
    (p q : constFibre ε x ⟶ E) :
    pointedConfigSection x hε ≫ sectionValues (fst (turns k) (pointedConfigurations ε x))
        (snd _ _ ≫ configToColours ε x ≫ p) (snd _ _ ≫ configToColours ε x ≫ q) =
      lift (curry (pointedReading x hε ≫ configToColours ε x ≫ p))
        (curry (pointedReading x hε ≫ configToColours ε x ≫ q)) := by
  simp only [sectionValues, comp_lift]
  simp only [pointedConfigSection, familySection_ι_map, lift_snd_assoc]

end TangleGeneral.DimensionOne
