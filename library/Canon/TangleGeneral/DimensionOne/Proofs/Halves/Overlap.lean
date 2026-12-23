import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceLocality
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Shifted

/-!
# The overlap of the halves among the faces with a shift

On the part of the two halves outside their interiors the configurations of the halves are faces
of their source, times the edge.  So this part moves in the faces times the edge with any map at
the start, and it does so through the faces times the edge.

## Main definitions

* `TangleGeneral.DimensionOne.facesShifted u`: the faces times the edge, among these with `u` at
  the start.
* `TangleGeneral.DimensionOne.overlapConfigurations k`: the halves on their overlap.
* `TangleGeneral.DimensionOne.overlapFaces k`: the overlap in the faces times the edge.
* `TangleGeneral.DimensionOne.overlapShifted k u`: **the overlap among the shifted faces.**

## Main results

* `TangleGeneral.DimensionOne.halfConfigurations_overlap`: this is the halves on their overlap.
* `TangleGeneral.DimensionOne.overlapFaces_facesShifted`: it is through the faces times the edge.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open TangleGeneral.Local (Diagram Sub)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {P₀ : Diagram (k + (0 + 1))} (u : P₀ ⟶ halfSource k)

/-- The faces times the edge among those with a map at the start. -/
def facesShifted : (halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (shiftedHalves u).toDiagram :=
  Sub.lift (Functor.whiskerRight (halfFaces k).ι (tensorRight (Δ[1] : SSet.{0}))) (shiftedHalves u)
    fun z ↦ Or.inl z.1.2

variable (k)

/-- The configurations of the halves on their overlap. -/
abbrev overlapConfigurations : (halfOverlap k).toDiagram ⋙ tensorRight (signedTurns k) ⟶
    halfSource k ⋙ tensorRight (Δ[1] : SSet.{0}) :=
  Functor.whiskerRight (halfOverlap k).ι (tensorRight (signedTurns k)) ≫ halfConfigurations k

/-- The configurations of the halves on their overlap are faces, times the edge. -/
def overlapFaces : (halfOverlap k).toDiagram ⋙ tensorRight (signedTurns k) ⟶
    (halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) where
  app K :=
    { app := fun L ↦ ↾fun z ↦
        (⟨(((overlapConfigurations k).app K).app L z).1,
            mem_halfFaces_halfConfigurations z.1.2⟩,
          (((overlapConfigurations k).app K).app L z).2)
      naturality := fun L L' f ↦ by
        ext z : 3
        have h := ConcreteCategory.congr_hom (((overlapConfigurations k).app K).naturality f) z
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :) }
  naturality K K' a := by
    ext L z : 4
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app ((overlapConfigurations k).naturality a) L) z
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- **The overlap of the halves among the shifted faces.** -/
def overlapShifted :
    (halfOverlap k).toDiagram ⋙ tensorRight (signedTurns k) ⟶ (shiftedHalves u).toDiagram :=
  Sub.lift (overlapConfigurations k) (shiftedHalves u) fun z ↦
      Or.inl (mem_halfFaces_halfConfigurations z.1.2)

/-- **The halves on their overlap** move in the shifted faces. -/
theorem halfConfigurations_overlap :
    Functor.whiskerRight (halfOverlap k).ι (tensorRight (signedTurns k)) ≫ halfConfigurations k =
      overlapShifted k u ≫ (shiftedHalves u).ι :=
  rfl

/-- **The overlap moves through the faces times the edge.** -/
theorem overlapFaces_facesShifted : overlapFaces k ≫ facesShifted u = overlapShifted k u :=
  rfl

end TangleGeneral.DimensionOne
