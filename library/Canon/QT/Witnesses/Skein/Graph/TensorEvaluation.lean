import Canon.Skein.Graph.TensorEvaluation
import Canon.Skein.Graph.TensorEvaluation.Sanity
import Mathlib.GroupTheory.FreeGroup.Basic

noncomputable section

open Skein Skein.SikoraGraph

namespace QT.Witnesses.Skein.Graph.TensorEvaluation

/-- The free group on two generators, `π₁` of the figure eight. -/
abbrev F₂ : Type := FreeGroup (Fin 2)

/-- The first generator of `F₂`. -/
def genA : F₂ := FreeGroup.of 0

/-- The second generator of `F₂`. -/
def genB : F₂ := FreeGroup.of 1

/-- The labelling of the theta graph of `𝒢_2` by `F₂`: edge `0` labelled `a`, edge `1`
labelled `b` (it has no loops). -/
def thetaLabelling : thetaGraph.Labelling F₂ where
  edge e := ![genA, genB] e
  loop l := (l : Empty).elim

/-- The theta graph of `𝒢_2` with its edges labelled `a` and `b`, an element of `𝒢_2(F₂)`. -/
def thetaRep : LabelledGraphRep F₂ 2 :=
  ⟨thetaGraph, thetaGraph_isGn, thetaLabelling⟩

/-- The edge labelled `a` together with a loop labelled by the class of `[a, b] = a b a⁻¹ b⁻¹`,
an element of `𝒢_2'(F₂)`. -/
def commRep : LabelledRelGraphRep F₂ 2 :=
  edgeCircleRep 2 genA (ConjClasses.mk (genA * genB * genA⁻¹ * genB⁻¹))

/-- The arc decomposition of the labelled theta graph cutting edge `0` (labelled `a`) into an
arc labelled `b⁻¹` followed by an arc labelled `a b`, and leaving edge `1` (labelled `b`) whole. -/
def thetaArcs : thetaLabelling.ArcDecomposition where
  edgeArcs e := ![[genB⁻¹, genA * genB], [genB]] e
  loopArcs l := (l : Empty).elim
  edgeArcs_ne_nil e := by
    change Fin 2 at e
    fin_cases e <;> simp
  loopArcs_ne_nil l := (l : Empty).elim
  edge_prod e := by
    change Fin 2 at e
    fin_cases e <;> simp [thetaLabelling]
  loop_prod l := (l : Empty).elim

end QT.Witnesses.Skein.Graph.TensorEvaluation
