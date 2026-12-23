import Canon.TangleGeneral.Higher.Proofs.Pairs.Cylinder
import Canon.TangleGeneral.Higher.Proofs.Pairs.CubeCells
import Canon.TangleGeneral.Higher.Proofs.Pairs.Degenerate
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedBirths

/-!
# Configurations with a moving long box are births in the plane

Families of configurations over a cube, read at a parameter in the plane of the last two
directions, take at a box the value at the cube times the box.  When the long boxes move to boxes
without critical points, they are degenerate.  So when the regular boxes have no critical points
and the outer edges are idle, configurations are births, in any dimension and in whatever receives
the marked tangles without critical points.

## Main results

* `TangleGeneral.Higher.pairValue_member`: the values of a member read in the plane.
* `TangleGeneral.Higher.isDegenerateBox_of_moving`: **moving long boxes are degenerate.**
* `TangleGeneral.Higher.exists_isBirth`: **births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem)
open CobordismLow.Local (pairIndex pairRegion pairLong longVertices)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeFaces cubeLong_le)
open TangleGeneral.Values (Faces shape shapeMap plane planeIndex planeCube cubeReading prefixFace
  prefixFace_mem_cubeFaces pairMap pairValue IsDegenerateBox IsIdleEdge IsBirth)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

section Reading

variable {j : ℕ} {Y : Local.Diagram (j + 2)} {S : SSet.{0}} {s : Faces pairIndex}

/-- **The values of a member read in the plane** are those of the family at the cube times the
face. -/
theorem pairValue_member (C : (shape (cubeFaces j s)).toDiagram ⋙ tensorRight S ⟶ Y) (a : S _⦋0⦌)
    {w : (shape s).toDiagram ⟶ plane j Y}
    (hw : mapSpace.ofHom w = (cubeReading j (S := cubeFaces j s) le_rfl Y).app (op ⦋0⦌)
      ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)))
    {b d : ℕ} (α : ⦋b⦌ ⟶ ⦋3⦌) (β : ⦋d⦌ ⟶ ⦋2⦌) (h) :
    pairValue (mapSpace.ofHom w) α β h = (C.app _).app (op ⦋0⦌)
      (⟨prefixFace j (pairMap α β), prefixFace_mem_cubeFaces j (f := pairMap α β) h⟩, a) := by
  rw [hw]
  refine (Values.faceValue_cubeShapeMaps j s _ _ (pairMap α β) h).trans ?_
  rw [Values.member_app_vertex, Canon.mapSpace.precomp_ofHom]
  exact congrArg (fun b ↦ (C.app _).app (op ⦋0⦌)
    (⟨prefixFace j (pairMap α β), prefixFace_mem_cubeFaces j (f := pairMap α β) h⟩, b))
    (Values.map_const_self a)

end Reading

variable {k n : ℕ} {Y : Local.Diagram (k + n + 2)} {S : SSet.{0}} {s : Faces pairIndex}
  (i : (Continuous.markedSub (filtrationCondition k (n + 1) 0)
    (Labels.baseMap 0 k (n + 1 + 1))).toDiagram ⟶ Y)

/-- **A moving long box is degenerate**, when at its last position it has no critical points. -/
theorem isDegenerateBox_of_moving
    (C : (shape (cubeFaces (k + n) s)).toDiagram ⋙ tensorRight S ⟶ Y)
    (L : representable.{0} (cubeIndex (k + n + 2)) ⟶ (shape (cubeFaces (k + n) s)).toDiagram)
    (hL : ((L.app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (ULift.up (planeCube (k + n)))).1 =
      prefixFace (k + n) (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3))))
    (H : representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ Y)
    (hstart : cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight L (tensorRight S) ≫ C)
    (a : S _⦋0⦌) {w : (shape s).toDiagram ⟶ plane (k + n) Y}
    (hw : mapSpace.ofHom w =
      (cubeReading (k + n) (S := cubeFaces (k + n) s) le_rfl Y).app (op ⦋0⦌)
      ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)))
    (hlast : ∃ r, ((cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₁ ≫ H).app
        (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (ULift.up (planeCube (k + n)), a) = (i.app _).app (op ⦋0⦌) r) (h) :
    IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)) h := by
  obtain ⟨r, hr⟩ := hlast
  let J : (Fin (k + n + 2) → SimplexCategory)ᵒᵖ :=
    op ((planeIndex (k + n)).obj (cellIndex 1 1))
  let u : ((representable.{0} (cubeIndex (k + n + 2))).obj J) _⦋0⦌ :=
    ULift.up (planeCube (k + n))
  let e : (Δ[1] : SSet.{0}) ⟶ Y.obj J :=
    CartesianMonoidalCategory.lift (SSet.const u)
      (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _)) ≫ H.app J
  let v : Fin 2 → (Δ[1] : SSet.{0}) _⦋0⦌ := fun b ↦
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ b)
  have he := congrArg (SSet.mapπ₀ e)
    (Subsingleton.elim (SSet.π₀.mk (v 0)) (SSet.π₀.mk (v 1)))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at he
  have hv : ∀ b, e.app (op ⦋0⦌) (v b) = (H.app J).app (op ⦋0⦌) (u, a, v b) := fun b ↦
    congrArg (fun B ↦ (H.app J).app (op ⦋0⦌) (u, B, v b)) (Values.map_const_self a)
  have h₀ : (H.app J).app (op ⦋0⦌) (u, a, v 0) = pairValue (mapSpace.ofHom w)
      (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (SimplexCategory.δ (1 : Fin 3)) h := by
    rw [pairValue_member C a hw]
    have hs := congrArg (fun φ ↦ (φ.app J).app (op ⦋0⦌)
      (show ((representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight S).obj J) _⦋0⦌ from (u, a)))
      hstart
    refine Eq.trans ?_ (hs.trans ?_)
    · exact congrArg (fun t : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ (H.app J).app (op ⦋0⦌) (u, a, t)) rfl
    · exact congrArg (fun f ↦ (C.app J).app (op ⦋0⦌) (f, a)) (Subtype.ext hL)
  have h₁ : (H.app J).app (op ⦋0⦌) (u, a, v 1) = (i.app J).app (op ⦋0⦌) r := by
    exact Eq.trans rfl hr
  rw [hv, hv, h₀, h₁] at he
  obtain ⟨z, hz⟩ := exists_degenerate_of_regularMarked i r
  exact ⟨z, he.trans hz⟩

section Birth

variable (C : (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ Y) (a : S _⦋0⦌)

/-- The long cell on a square of the plane is the long box of the plane with the cube in front. -/
theorem longCell_planeCube (j : ℕ) :
    (((longCell j ≫ shapeMap (cubeLong_le j)).app
        (op ((planeIndex j).obj (cellIndex 1 1)))).app (op ⦋0⦌) (ULift.up (planeCube j))).1 =
      prefixFace j (pairMap (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
        (SimplexCategory.δ (1 : Fin 3))) := by
  refine Quiver.Hom.unop_inj ?_
  rw [Values.prefixFace_long]
  rfl

/-- **A configuration with a moving long box is a birth**: its regular boxes and the long box at
the last position have no critical points and its outer edges are idle. -/
theorem exists_isBirth
    (H : representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ Y)
    (hstart : cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight (longCell (k + n) ≫ shapeMap (cubeLong_le (k + n))) (tensorRight S) ≫
        C)
    (hlast : ∃ r, ((cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₁ ≫ H).app
        (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (ULift.up (planeCube (k + n)), a) = (i.app _).app (op ⦋0⦌) r)
    (hreg : ∀ {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
      (h : Values.labelledFace (pairMap α β) ∈ pairRegion),
      CobordismGeneral.Generation.IsRegularBoxFace (Values.labelledFace (pairMap α β)) →
      ∃ r, (C.app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) (pairMap α β), prefixFace_mem_cubeFaces (k + n) h⟩, a) =
        (i.app _).app (op ⦋0⦌) r)
    (hbottom : ∀ h : Values.labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈ pairRegion,
      IsIdleEdge (Y := plane (k + n) Y)
        ((C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)))
    (htop : ∀ h : Values.labelledFace (pairMap (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ∈ pairRegion,
      IsIdleEdge (Y := plane (k + n) Y)
        ((C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
          (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a))) :
    ∃ w : (shape pairRegion).toDiagram ⟶ plane (k + n) Y,
      mapSpace.ofHom w =
          (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl Y).app _
            ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)) ∧ IsBirth w := by
  obtain ⟨w, hw⟩ := Canon.mapSpace.ofHom_surjective
    ((cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl Y).app _
      ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom C)))
  refine ⟨w, hw, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hreg (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (β := SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide))
      (Or.inl (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl))
    exact isDegenerateBox_of_regularMarked i w r ((pairValue_member C a hw _ _ _).trans hr)
  · obtain ⟨r, hr⟩ := hreg (pairFace_mem (α := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (β := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide))
      (Or.inr (Values.labelledFace_pairMap_le
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩)
        (fun x ↦ Finset.mem_map.2 ⟨x, Finset.mem_univ _, by fin_cases x <;> rfl⟩) rfl))
    exact isDegenerateBox_of_regularMarked i w r ((pairValue_member C a hw _ _ _).trans hr)
  · exact isDegenerateBox_of_moving i C (longCell (k + n) ≫ shapeMap (cubeLong_le (k + n)))
      (longCell_planeCube (k + n)) H hstart a hw hlast _
  · rw [pairValue_member C a hw]
    exact hbottom (pairFace_mem (by decide) (by decide))
  · rw [pairValue_member C a hw]
    exact htop (pairFace_mem (by decide) (by decide))

end Birth

end TangleGeneral.Higher
