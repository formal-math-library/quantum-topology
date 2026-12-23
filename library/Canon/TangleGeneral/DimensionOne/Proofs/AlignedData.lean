import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.TimedDegenerate
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitIff

/-!
# Regular old data from configurations with intervals of time

Old data whose values at the four regular faces come from configurations with intervals of time,
empty on the bottom and the top, are regular: invertible regular boxes and idle bottom and top.

## Main results

* `TangleGeneral.DimensionOne.isRegularOld_of_configurations`,
  `isRegularMirroredOld_of_configurations`: **old data read from configurations are regular.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem pairFace_mem_old)
open CobordismLow.Local (pairOld)
open TangleGeneral.Values (Faces shape shapeMap plane IsPlane pairMap pairValue labelledFace
  reflectFaces)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + (j + 1))
    (EuclideanSpace ℝ (Fin 0 ⊕ Fin ((j + 1) + 0))))}
  {s : Faces CobordismLow.Local.pairIndex}
  (v : (shape s).toDiagram ⟶ plane j (timedLabelled (k := j + 1) (n := 0) a))
  {Y : Local.Diagram 2} (hY : IsPlane Y) (φ : plane j (timedLabelled (k := j + 1) (n := 0) a) ⟶ Y)

/-- Old data have the values of the configuration where it reads them. -/
theorem pairValue_of_configuration {t : Faces CobordismLow.Local.pairIndex}
    (o : (mapSpace (shape t).toDiagram Y) _⦋0⦌) (hs : s ≤ t)
    (ho : (mapSpace.precomp (shapeMap hs) Y).app (op ⦋0⦌) o = mapSpace.ofHom (v ≫ φ))
    {b d : ℕ} (α : ⦋b⦌ ⟶ ⦋3⦌) (β : ⦋d⦌ ⟶ ⦋2⦌) (h : labelledFace (pairMap α β) ∈ s) :
    pairValue o α β (hs h) = pairValue (mapSpace.ofHom (v ≫ φ)) α β h :=
  (Values.pairValue_precomp hs o α β).symm.trans (congrArg (pairValue · α β h) ho)

include hY in
/-- **Old data read from configurations with empty bottom and top are regular.** -/
theorem isRegularOld_of_configurations (o : (mapSpace (shape pairOld).toDiagram Y) _⦋0⦌)
    (hs : s ≤ pairOld)
    (ho : (mapSpace.precomp (shapeMap hs) Y).app (op ⦋0⦌) o = mapSpace.ofHom (v ≫ φ))
    (hl : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (2 : Fin 3))) ∈ s)
    (hr : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (0 : Fin 3))) ∈ s)
    {hb : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈ s}
    (hbottom : (pairValue (mapSpace.ofHom v) _ _ hb).1.M = ∅)
    {ht : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ∈ s}
    (htop : (pairValue (mapSpace.ofHom v) _ _ ht).1.M = ∅) :
    Values.IsRegularOld o where
  left := (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso)
    (pairValue_of_configuration v φ o hs ho _ _ hl)).mpr (isInvertibleBox_timedLabelled v hY φ)
  right := (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso)
    (pairValue_of_configuration v φ o hs ho _ _ hr)).mpr (isInvertibleBox_timedLabelled v hY φ)
  bottom := (congrArg Values.IsIdleEdge (pairValue_of_configuration v φ o hs ho _ _ hb)).mpr
    (isIdleEdge_timedLabelled v φ hbottom)
  top := (congrArg Values.IsIdleEdge (pairValue_of_configuration v φ o hs ho _ _ ht)).mpr
    (isIdleEdge_timedLabelled v φ htop)

include hY in
/-- **Mirrored old data read from configurations with empty bottom and top are regular.** -/
theorem isRegularMirroredOld_of_configurations
    (o : (mapSpace (shape (reflectFaces 0 pairOld)).toDiagram Y) _⦋0⦌)
    (hs : s ≤ reflectFaces 0 pairOld)
    (ho : (mapSpace.precomp (shapeMap hs) Y).app (op ⦋0⦌) o = mapSpace.ofHom (v ≫ φ))
    (hr : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3))) ∈ s)
    (hl : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (0 : Fin 3))) ∈ s)
    {hb : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈ s}
    (hbottom : (pairValue (mapSpace.ofHom v) _ _ hb).1.M = ∅)
    {ht : labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ∈ s}
    (htop : (pairValue (mapSpace.ofHom v) _ _ ht).1.M = ∅) :
    Values.IsRegularMirroredOld o where
  right := (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso)
    (pairValue_of_configuration v φ o hs ho _ _ hr)).mpr (isInvertibleBox_timedLabelled v hY φ)
  left := (congrArg (fun e ↦ (HoArrow.ofEdge e).IsIso)
    (pairValue_of_configuration v φ o hs ho _ _ hl)).mpr (isInvertibleBox_timedLabelled v hY φ)
  bottom := (congrArg Values.IsIdleEdge (pairValue_of_configuration v φ o hs ho _ _ hb)).mpr
    (isIdleEdge_timedLabelled v φ hbottom)
  top := (congrArg Values.IsIdleEdge (pairValue_of_configuration v φ o hs ho _ _ ht)).mpr
    (isIdleEdge_timedLabelled v φ htop)

end TangleGeneral.DimensionOne
