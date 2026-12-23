import Canon.TangleGeneral.Higher.Proofs.Pairs.Births
import Canon.TangleGeneral.Values.Proofs.BirthPath.ForcedPairs

/-!
# Mirrored configurations with a moving long box are mirrored births in the plane

Read in the plane of the last two directions, a family of configurations over the cube times the
mirrored configuration is a mirrored birth when its two regular boxes and the last position of
its long box have no critical points and the bottom of the lower left and the top of the upper
right box are idle.

## Main results

* `TangleGeneral.Higher.mirrorLongValue_planeCube`: the long cell on a square of the plane.
* `TangleGeneral.Higher.exists_isMirroredBirth`: **mirrored births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismGeneral.Generation (cubeIndex cubeFaces)
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror)
open TangleGeneral.Values (shape planeIndex planeCube plane cubeReading prefixFace
  prefixFace_mem_cubeFaces pairMap reflectFace IsIdleEdge IsMirroredBirth mirrorLongValue)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- The long cell of the mirrored configuration on a square of the plane is the long box of the
plane with the cube in front. -/
theorem mirrorLongValue_planeCube (j : ℕ) :
    (((mirrorLongValue j).app (op ((planeIndex j).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (ULift.up (planeCube j))).1 =
      prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3))) := by
  have e : Values.cellCorep (cubeIndex (j + 2)) = representableToCorep _ := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rfl
  refine Quiver.Hom.unop_inj ?_
  rw [Values.prefixFace_long, mirrorLongValue, e]
  rfl

variable {k n : ℕ} {Y : Local.Diagram (k + n + 2)} {S : SSet.{0}}
  (i : (Continuous.markedSub (filtrationCondition k (n + 1) 0)
    (Labels.baseMap 0 k (n + 1 + 1))).toDiagram ⟶ Y)
  (C : (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ Y) (a : S _⦋0⦌)

/-- **A mirrored configuration with a moving long box is a mirrored birth**: its regular boxes
and the long box at the last position have no critical points and its outer edges are idle. -/
theorem exists_isMirroredBirth
    (H : representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ Y)
    (hstart : cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight (mirrorLongValue (k + n)) (tensorRight S) ≫ C)
    (hlast : ∃ r, ((cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₁ ≫ H).app
        (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (ULift.up (planeCube (k + n)), a) = (i.app _).app (op ⦋0⦌) r)
    (hreg : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      (h : Values.labelledFace (pairMap α β) ∈ mirrorRegion),
      CobordismGeneral.Generation.IsRegularBoxFace
          (reflectFace 0 (Values.labelledFace (pairMap α β))) →
      ∃ r, (C.app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) (pairMap α β), prefixFace_mem_cubeFaces (k + n) h⟩, a) =
        (i.app _).app (op ⦋0⦌) r)
    (hbottom : ∀ h : Values.labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈ mirrorRegion,
      IsIdleEdge (Y := plane (k + n) Y)
        ((C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)))
    (htop : ∀ h : Values.labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ∈ mirrorRegion,
      IsIdleEdge (Y := plane (k + n) Y)
        ((C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a))) :
    ∃ w : (shape mirrorRegion).toDiagram ⟶ plane (k + n) Y,
      mapSpace.ofHom w =
          (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl Y).app _
            ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)) ∧ IsMirroredBirth w := by
  obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl Y).app _
      ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)))
  refine ⟨w, hw, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hreg (pairFace_mem_mirror
      (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (β := SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide))
      (Or.inl (Prod.le_def.2 ⟨fun x ↦ match x with
        | 0 => by decide
        | 1 => by decide, by decide⟩))
    exact isDegenerateBox_of_regularMarked i w r ((pairValue_member C a hw _ _ _).trans hr)
  · obtain ⟨r, hr⟩ := hreg (pairFace_mem_mirror
      (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (β := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide))
      (Or.inr (Prod.le_def.2 ⟨fun x ↦ match x with
        | 0 => by decide
        | 1 => by decide, by decide⟩))
    exact isDegenerateBox_of_regularMarked i w r ((pairValue_member C a hw _ _ _).trans hr)
  · exact isDegenerateBox_of_moving i C (mirrorLongValue (k + n))
      (mirrorLongValue_planeCube (k + n)) H hstart a hw hlast _
  · rw [pairValue_member C a hw]
    exact hbottom (pairFace_mem_mirror (by decide) (by decide))
  · rw [pairValue_member C a hw]
    exact htop (pairFace_mem_mirror (by decide) (by decide))

end TangleGeneral.Higher

end
