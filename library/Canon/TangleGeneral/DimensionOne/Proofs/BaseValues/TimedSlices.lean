import Canon.TangleGeneral.Slices.Proofs.RegularBase
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Labelled slices with intervals of time

Labelled configurations in `k + n` directions, with intervals in one more, are considered in every
`n`.  The product of a labelled configuration with intervals in the last time, framed by the paths
of its labels, is a family of framed curves without horizontal points.  With the intervals free this
is a map out of the product of the labelled configurations and the intervals of the last time; the
boundary of a cell needs it, as its faces have different intervals in that time.

## Main definitions

* `TangleGeneral.DimensionOne.timedLabelled a`: labelled configurations with intervals of time.
* `TangleGeneral.DimensionOne.suspTimed`: their products, as curves without horizontal points.
* `TangleGeneral.DimensionOne.timedMap`: the action of maps of labels.
* `TangleGeneral.DimensionOne.timedEmpty a`: the empty configurations with intervals of time.
* `TangleGeneral.DimensionOne.withPointTime a`: configurations with those of the framed point.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_withPointTime`: a levelwise weak equivalence.
* `TangleGeneral.DimensionOne.withPointTime_suspTimed`: the products with that interval.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherBord HigherTangle
open HigherCat (IsWeakEquivalence isWeakEquivalence_id isWeakEquivalence_of_isIso)
open TangleGeneral.Labels (LabelledSimplex emptyLabelled)
open TangleGeneral.Local (Diagram)
open TangleGeneral.Slices (SlicedLabel forgetTime pointTime timeIntervals labelPlane regularSub
  suspLabelledSimplex labelPath inclTime labelPath_start labelPath_end
  isRegular_suspLabelledSimplex suspLabelledSimplex_spatial
  suspLabelledSimplex_reindex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k n : ℕ}

/-- A multi-index at its last place. -/
abbrev lastTime (k n : ℕ) : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  (Pi.eval (fun _ : Fin (k + (n + 1)) ↦ SimplexCategory) (Fin.last (k + n))).op

/-- **Labelled configurations with intervals in the last time.** -/
abbrev timedLabelled {P : Type} [TopologicalSpace P]
    (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))) :
    Local.Diagram (k + (n + 1)) :=
  (forgetTime k n ⋙ Labels.Labelled a) ⊗ (lastTime k n ⋙ HigherBord.Int)

/-- **Products of labelled configurations with the given intervals of time, as curves without
horizontal points.** -/
def suspTimed (k n : ℕ) :
    timedLabelled (labelPlane 0 k n) ⟶ (regularSub 0 k n).toDiagram where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        ⟨suspLabelledSimplex (K := fun i ↦ (K.unop i).len) (labelPath (inclTime 0 (k + n))
            (basePoint 0 k (n + 1))) labelPath_start labelPath_end z.1 z.2,
          isRegular_suspLabelledSimplex (K := fun i ↦ (K.unop i).len) z.1 z.2⟩
      naturality := fun L L' f ↦ by
        ext z : 3
        exact Subtype.ext (suspLabelledSimplex_spatial (K := fun i ↦ (K.unop i).len)
          (labelPath (inclTime 0 (k + n)) (basePoint 0 k (n + 1)))
          labelPath_start labelPath_end z.1 z.2 f.unop.toOrderHom).symm }
  naturality K K' g := by
    ext L z : 4
    exact Subtype.ext (suspLabelledSimplex_reindex (K := fun i ↦ (K.unop i).len)
      (labelPath (inclTime 0 (k + n)) (basePoint 0 k (n + 1)))
          labelPath_start labelPath_end z.1 z.2
      fun i ↦ (g.unop i).toOrderHom).symm

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))}
  {a' : C(P', RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))}

/-- A map of labels over the planes acts on labelled configurations with intervals of time. -/
abbrev timedMap (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) :
    timedLabelled a ⟶ timedLabelled a' :=
  Functor.whiskerLeft (forgetTime k n) (Labels.Labelled.map f hf) ▷ (lastTime k n ⋙ HigherBord.Int)

variable (a)

/-- Intervals without those of the last time. -/
def timeInit (k n : ℕ) : IntN (k + (n + 1)) ⟶ forgetTime k n ⋙ IntN (k + n) where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun I i => I i.castSucc
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The intervals of the last time. -/
def timeLast (k n : ℕ) : IntN (k + (n + 1)) ⟶ lastTime k n ⋙ HigherBord.Int where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun I => I (Fin.last (k + n))
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Configurations and intervals of the last time together. -/
def timedLift {X : Diagram (k + (n + 1))} (u : X ⟶ forgetTime k n ⋙ Labels.Labelled a)
    (v : X ⟶ lastTime k n ⋙ HigherBord.Int) : X ⟶ timedLabelled a where
  app K := lift (u.app K) (v.app K)
  naturality K K' g := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine Prod.ext ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality g) L) z :)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality g) L) z :)

/-- **The empty configurations with intervals of time.** -/
def timedEmpty : IntN (k + (n + 1)) ⟶ timedLabelled a :=
  timedLift a (timeInit k n ≫ Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)) (timeLast k n)

/-- Empty configurations with intervals determine the intervals. -/
instance mono_timedEmpty : Mono (timedEmpty a) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 fun _ _ e => funext fun i => Fin.lastCases (n := k + n)
      (congrArg Prod.snd e :)
      (fun j => congrFun (congrArg PBordSimplex.I
        (congrArg LabelledSimplex.toPBordSimplex (congrArg Prod.fst e :))) j) i

/-- The intervals of the framed point in the last time, at every configuration. -/
def pointTimes : forgetTime k n ⋙ Labels.Labelled a ⟶ lastTime k n ⋙ HigherBord.Int where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun _ => pointTime _ _
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- Configurations with the intervals of the framed point in the last time. -/
def withPointTime : forgetTime k n ⋙ Labels.Labelled a ⟶ timedLabelled a :=
  timedLift a (𝟙 _) (pointTimes a)

/-- Empty configurations with the intervals of the framed point. -/
theorem emptyLabelled_withPointTime :
    Functor.whiskerLeft (forgetTime k n) (emptyLabelled a) ≫ withPointTime a =
      timeIntervals k n ≫ timedEmpty a := by
  refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    ConcreteCategory.hom_ext _ _ fun I => ?_))
  refine Prod.ext ?_ ?_
  · exact (congrArg (((Functor.whiskerLeft (forgetTime k n) (emptyLabelled a)).app K).app L)
      (funext fun i => IntSimplex.snocFamily_castSucc
        (K := fun i : Fin (k + n + 1) => (K.unop i).len) I (pointTime _ _) i)).symm
  · exact (IntSimplex.snocFamily_last
      (K := fun i : Fin (k + n + 1) => (K.unop i).len) I (pointTime _ _)).symm

/-- The intervals of time are contractible, so this is a levelwise weak equivalence. -/
theorem isWeakEquivalence_withPointTime (K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((withPointTime a).app K) := by
  refine IsWeakEquivalence.of_comp_right
    (g := fst ((Labels.Labelled a).obj ((forgetTime k n).obj K))
      ((lastTime k n ⋙ HigherBord.Int).obj K)) ?_ ?_
  · rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    exact ((Int.isWeakEquivalence_toUnit _).tensor_left _).comp (isWeakEquivalence_of_isIso _)
  · exact (congrArg HigherCat.IsWeakEquivalence (lift_fst _ _)).mpr (isWeakEquivalence_id _)

/-- **Products with the interval of the framed point** are those of slices with it as interval of
the last time. -/
theorem withPointTime_suspTimed :
    withPointTime (labelPlane 0 k n) ≫ suspTimed k n = Slices.toRegular 0 k n :=
  rfl

end TangleGeneral.DimensionOne
