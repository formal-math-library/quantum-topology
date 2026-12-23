import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ConfigurationValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterCompatibility
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterConfigurations

/-!
# The outer part of the shape of a birth as vertical curves

The configurations of the outer part of the shape, labelled by the ends at the turns, give marked
curves without horizontal points: vertical strands with zero marks.  A marked family of curves is
this value when it has the selected intervals, the strands' points and the planes of the ends.

## Main definitions

* `TangleGeneral.DimensionOne.outerCurves k`: the outer part as marked curves.

## Main results

* `TangleGeneral.DimensionOne.eq_outerCurves`: when a marked family is its value.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (forgetSign MarkedSimplex regularCurves signedTurnsVal)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ}

variable (k) in
/-- **The outer part of the shape with signed turns, as marked curves without horizontal
points.** -/
def outerCurves : (birthShapeOuter k).toDiagram ⋙ tensorRight (signedTurns k) ⟶
    (regularCurves k).toDiagram :=
  overParameter (outerConfigurations k) ≫
    Functor.whiskerLeft (timedLabelled (basePlanes k Bool))
      ((tensoringRight SSet.{0}).map (forgetSign 0 k)) ≫
    endsLabelled k ≫ markedSlices k

variable {K : (Fin (k + (0 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The configuration over the first time selected. -/
abbrev outerConfiguration
    (z : (((birthShapeOuter k).toDiagram ⋙ tensorRight (signedTurns k)).obj K).obj L) :
    Labels.LabelledSimplex (basePlanes k Bool) (fun _ ↦ 1) L.unop.len :=
  outerPoints (turnDirections ((forgetSign 0 k).app L z.2))
    (timeSelect (ULift.down (α := K.unop ⟶ longCell k) z.1.1.1) 0)
    (ContinuousMap.snd.comp (signedTurnsVal z.2)) (SSet.stdSimplex.objEquiv z.1.1.2)

/-- **When a marked family of curves is a value of the outer part**: its intervals are the
selected ones, its points are those of the boxes over the points of the configuration, its planes
are those of the turning vectors of their ends, and its marks vanish. -/
theorem eq_outerCurves
    (z : (((birthShapeOuter k).toDiagram ⋙ tensorRight (signedTurns k)).obj K).obj L)
    {μ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len}
    (hI : μ.I = IntSimplex.snocFamily (K := fun i ↦ (K.unop i).len)
      (fun i : Fin (k + 0) ↦
        (standardIntervals 1 L.unop.len).reindex (spaceSelect (ULift.down z.1.1.1) i))
      ((standardIntervals 2 L.unop.len).reindex (timeSelect (ULift.down z.1.1.1))))
    (hM : ∀ x, x ∈ μ.M ↔ x.initBox ∈ (outerConfiguration z).M ∧ x.2 ∈ boxFamily μ.I)
    (hF : ∀ s v (hv : v ∈ fibre μ.M s)
      (hw : ContinuousLinearMap.adjoint (Slices.inclTime 0 (k + 0)).toContinuousLinearMap v ∈
        fibre (outerConfiguration z).M s) t,
      (μ.framing s).toFun ⟨v, hv⟩ t = Generation.Curve.normalPlane
        (endLine_ne_zero ((((signedTurnsVal z.2) s).1,
          (outerConfiguration z).label ⟨(_, s), hw⟩), t)))
    (hz : ∀ q, μ.mark q = 0) :
    μ = (((outerCurves k).app K).app L z).1 := by
  have hI' : ((outerConfiguration z).reindex (spaceSelect (ULift.down z.1.1.1))).I =
      fun i ↦ (standardIntervals 1 L.unop.len).reindex (spaceSelect (ULift.down z.1.1.1) i) := by
    change (fun i ↦ ((outerConfiguration z).I i).reindex _) = _
    rw [outerPoints_I]
  refine (eq_markedSlices (P := Slices.SlicedLabel 0 k 0) (a := Slices.labelPlane 0 k 0)
    (c := ContinuousMap.id _) (hc := fun _ ↦ rfl)
    (y := ((labelEnds ((forgetSign 0 k).app L z.2).1
      ((outerConfiguration z).reindex (spaceSelect (ULift.down z.1.1.1)))),
      (standardIntervals 2 L.unop.len).reindex (timeSelect (ULift.down z.1.1.1))))
    (eq_suspTimed ?_ (fun x ↦ ?_) fun s v hv hw t ↦ ?_) hz).trans ?_
  · exact hI.trans (congrArg (IntSimplex.snocFamily (K := fun i ↦ (K.unop i).len) · _) hI'.symm)
  · rw [hM]
    refine ⟨fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    change _ ∈ boxFamily fun i ↦ ((outerConfiguration z).I i).reindex _
    rw [outerPoints_I]
    exact ((mem_boxFamily_snocFamily _ _ _).1 (hI ▸ h.2)).1
  · exact (hF s v hv hw.1 t).trans (endLabel_path _ t).symm
  · rfl

end TangleGeneral.DimensionOne
