import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Configurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeValues
import Canon.TangleGeneral.Glued.Proofs.FamilyMembers

/-!
# Shapes read from configurations over the turns

Configurations over the turns restrict to maps out of the configurations in two colours.  For
those which a theory prescribes this restriction is the member of the theory along the labels of
the turns.  So a shape moving in the configurations with two colours is read from configurations,
and on those of a theory this reading is the value of the theory on the shape with those labels.

## Main definitions

* `TangleGeneral.DimensionOne.endsLabelled k`: two colours labelled by the ends at a turn.
* `TangleGeneral.DimensionOne.twoColoured k Z`: configurations in two colours.

## Main results

* `TangleGeneral.DimensionOne.readConfigurations_twoColoured`: those of a theory.
* `TangleGeneral.DimensionOne.lift_readConfigurations_valueAt`: their values on shapes.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open Canon (mapSpace)
open TangleGeneral.Glued
open TangleGeneral.Local (Diagram singMap graph prism)
open TangleGeneral.Slices (SlicedLabel labelPlane)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

/-- A configuration in two colours, labelled by the ends at moving turns. -/
def labelEnds {J : Fin (k + 0) → ℕ} {l : ℕ} (B : C(HigherBord.ExtSimplex l, Generation.Turn 0 k))
    (σ : Labels.LabelledSimplex (basePlanes k Bool) J l) :
    Labels.LabelledSimplex (labelPlane 0 k 0) J l where
  toPBordSimplex := σ.toPBordSimplex
  isSubmanifold := σ.isSubmanifold
  label := endLabel.comp ((B.comp
    ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩).prodMk σ.label)
  toSubmodule_label := σ.toSubmodule_label

variable (k) in
/-- **Two colours labelled by the ends at a turn.** -/
def endsLabelled : timedLabelled (basePlanes k Bool) ⋙ tensorRight (turns k) ⟶
    timedLabelled (labelPlane 0 k 0) where
  app K :=
    { app := fun L ↦ ↾fun z ↦ (labelEnds z.2.1 z.1.1, z.1.2)
      naturality := fun L L' f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        exact Prod.ext (Labels.LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl }
  naturality K K' g := by
    refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    exact Prod.ext (Labels.LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl) rfl

variable (k) in
/-- **The values of configurations in two colours.** -/
abbrev twoColoured (Z : Diagram (k + (0 + 1))) :
    configurations k Z ⟶ mapSpace (timedLabelled (basePlanes k Bool)) Z :=
  singMap (graph (configBase k)) Z

/-- Reading along the turns in two colours is labelling by the ends. -/
theorem turnReading_twoColoured (Z : Diagram (k + (0 + 1))) :
    (turnReading k).pull Z ≫ twoColoured k Z = valueAt (Z := Z) (endsLabelled k) := by
  refine ((turnReading k).pull_singMap (graph (configBase k))).trans ?_
  refine (SimplexFamily.pull_eq_member _ (endsLabelled k) (𝟙 _) fun m s ↦ ?_).trans ?_
  · refine diagram_hom_ext fun K L z ↦ ?_
    refine Prod.ext (Prod.ext (Labels.LabelledSimplex.ext_label rfl fun q _ _ ↦ ?_) rfl) rfl
    rfl
  · rw [id_whiskerRight, Category.id_comp, valueAt, Local.tensorEquiv_eq_member]

variable {R : Diagram (k + (0 + 1))} (g : timedLabelled (labelPlane 0 k 0) ⟶ R)

/-- **The two-coloured values of the configurations that a theory gives.** -/
theorem readConfigurations_twoColoured (Z : Diagram (k + (0 + 1))) :
    readConfigurations g Z ≫ twoColoured k Z = valueAt (endsLabelled k ≫ g) := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (turnReading_twoColoured Z)).trans (valueAt_comp _ g).symm)

variable {X : Diagram (k + (0 + 1))} {S : SSet.{0}}

/-- Values at the parameters sent by a map are values on the family changed along it. -/
theorem whiskerRight_valueAt {T : SSet.{0}} (f : S ⟶ T) (Z : Diagram (k + (0 + 1)))
    {G W : Diagram (k + (0 + 1))} (w : G ⋙ tensorRight T ⟶ W) :
    f ▷ mapSpace W Z ≫ valueAt w =
      valueAt (Z := Z) (Functor.whiskerLeft G ((tensoringRight SSet.{0}).map f) ≫ w) := by
  rw [valueAt, valueAt, Canon.mapSpace.precomp_comp, ← tensorHom_id,
    ← mapSpace.tensorEquiv_comp f (𝟙 _), Category.id_comp]

/-- **The values on a shape of the configurations of a theory** are those of the theory on the
shape next to its parameters, labelled by the ends at their turns. -/
theorem lift_readConfigurations_valueAt (f : S ⟶ turns k)
    (y : X ⋙ tensorRight S ⟶ timedLabelled (basePlanes k Bool)) (Z : Diagram (k + (0 + 1))) :
    lift (fst S (mapSpace R Z)) (f ▷ _ ≫ readConfigurations g Z ≫ twoColoured k Z) ≫
        valueAt y =
      valueAt (overParameter y ≫ Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
        ((tensoringRight SSet.{0}).map f) ≫ endsLabelled k ≫ g) := by
  rw [readConfigurations_twoColoured, whiskerRight_valueAt]
  exact lift_fst_valueAt y _

end TangleGeneral.DimensionOne
