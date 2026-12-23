import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.TangleGeneral.Values.Proofs.Forced.Units

/-!
# Boxes and edges degenerate in the source of a map to a plane

Let a map out of a shape go to a diagram in two directions and follow it by a map to a plane.  A
box which is degenerate in the second direction up to paths already in the diagram becomes
invertible in the plane, and an edge degenerate in the first direction up to paths becomes idle.
So the conditions of forcing are checked once, on the members, for every map.

## Main definitions

* `TangleGeneral.Values.IsDegenerateBox`: a box degenerate in the second direction up to paths.
* `TangleGeneral.Values.IsBirth`, `IsMirroredBirth`: the conditions on the two members.

## Main results

* `TangleGeneral.Values.isInvertibleBox_of_member`, `isIdleEdge_of_member`
* `TangleGeneral.Values.forced_of_births`: **every map out of the births is forced.**
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (isIso_ofEdge_of_π₀_mk_eq_σ)
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {X Y : Local.Diagram 2} {s : Faces CobordismLow.Local.pairIndex}
  (v : (shape s).toDiagram ⟶ X) (φ : X ⟶ Y)

/-- A box whose value is degenerate in the second direction, up to paths. -/
def IsDegenerateBox (α : ⦋1⦌ ⟶ ⦋3⦌) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex 1 1))
      (DualPart.pairFace α β) ∈ s) : Prop :=
  ∃ z : ((NUpleSimplicialSpace.cells 1 X _⦋1⦌) _⦋0⦌) _⦋0⦌,
    SSet.π₀.mk (pairValue (mapSpace.ofHom v) α β h) =
      SSet.π₀.mk ((((NUpleSimplicialSpace.cells 1 X) _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z)

/-- Values of a composite at the faces. -/
theorem pairValue_ofHom_comp {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (h) :
    pairValue (mapSpace.ofHom (v ≫ φ)) α β h =
      (φ.app _).app (op ⦋0⦌) (pairValue (mapSpace.ofHom v) α β h) :=
  rfl

/-- **A box degenerate in the source is invertible in the plane.** -/
theorem isInvertibleBox_of_member (hY : IsPlane Y) {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {h}
    (hv : IsDegenerateBox v α β h) : IsInvertibleBox (mapSpace.ofHom (v ≫ φ)) α β h := by
  obtain ⟨z, hz⟩ := hv
  refine isIso_ofEdge_of_π₀_mk_eq_σ
    (fun k ↦ (hY.isSegalSpace_row (op ⦋1⦌)).kanComplex_obj (op ⦋k⦌))
    (x := (φ.app _).app (op ⦋0⦌) z) ?_
  have e := congrArg (SSet.mapπ₀ (φ.app (op (cellIndex 1 1)))) hz
  refine ((SSet.mapπ₀_mk _ _).symm.trans e).trans
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) (op ⦋0⦌)) z

/-- **An edge degenerate in the source is idle in every target.** -/
theorem isIdleEdge_of_member {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌} {h}
    (hx : IsIdleEdge (pairValue (mapSpace.ofHom v) α β h)) :
    IsIdleEdge (pairValue (mapSpace.ofHom (v ≫ φ)) α β h) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨(φ.app _).app (op ⦋0⦌) z, ?_⟩
  have e := congrArg (SSet.mapπ₀ (φ.app (op (cellIndex 1 0)))) hz
  refine ((SSet.mapπ₀_mk _ _).symm.trans e).trans
    ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) (op ⦋0⦌)) z

section Births

variable (w : (shape CobordismLow.Local.pairRegion).toDiagram ⟶ X)
  (w' : (shape mirrorRegion).toDiagram ⟶ X)

/-- A birth: degenerate regular boxes and long box, idle bottom and top. -/
structure IsBirth : Prop where
  /-- The lower left box. -/
  left : IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The upper right box. -/
  right : IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The long box. -/
  long : IsDegenerateBox w (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem (by decide) (by decide))
  /-- The bottom of the lower right box. -/
  bottom : IsIdleEdge (pairValue (mapSpace.ofHom w)
    (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide)))
  /-- The top of the upper left box. -/
  top : IsIdleEdge (pairValue (mapSpace.ofHom w)
    (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide)))

/-- A mirrored birth: the same conditions on the mirrored configuration. -/
structure IsMirroredBirth : Prop where
  /-- The lower right box. -/
  right : IsDegenerateBox w' (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The upper left box. -/
  left : IsDegenerateBox w' (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The long box. -/
  long : IsDegenerateBox w' (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide))
  /-- The bottom of the lower left box. -/
  bottom : IsIdleEdge (pairValue (mapSpace.ofHom w')
    (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide)))
  /-- The top of the upper right box. -/
  top : IsIdleEdge (pairValue (mapSpace.ofHom w')
    (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide)))

variable {w w'}

/-- Every map out of a birth gives a zigzag in a plane. -/
theorem IsBirth.isZigzag (h : IsBirth w) (hY : IsPlane Y) :
    IsZigzag (mapSpace.ofHom (w ≫ φ)) :=
  ⟨isInvertibleBox_of_member w φ hY h.left, isInvertibleBox_of_member w φ hY h.right,
    isInvertibleBox_of_member w φ hY h.long, isIdleEdge_of_member w φ h.bottom,
    isIdleEdge_of_member w φ h.top⟩

/-- Every map out of a mirrored birth gives a mirrored zigzag in a plane. -/
theorem IsMirroredBirth.isMirroredZigzag (h : IsMirroredBirth w') (hY : IsPlane Y) :
    IsMirroredZigzag (mapSpace.ofHom (w' ≫ φ)) :=
  ⟨isInvertibleBox_of_member w' φ hY h.right, isInvertibleBox_of_member w' φ hY h.left,
    isInvertibleBox_of_member w' φ hY h.long, isIdleEdge_of_member w' φ h.bottom,
    isIdleEdge_of_member w' φ h.top⟩

/-- **Every map out of two births with one corner is forced**: it has unit data on the lower boxes
and universal caps on the corners. -/
theorem forced_of_births (hY : IsPlane Y)
    (hadj : ∀ q : levelPoint (NUpleSimplicialSpace.cells 1 Y) 1,
      IsAdjointable (NUpleSimplicialSpace.cells 1 Y) q)
    (h : IsBirth w) (h' : IsMirroredBirth w')
    (e : SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ w')) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom w))) :
    SSet.π₀.mk (oldData (mapSpace.ofHom (w ≫ φ))) ∈ unitClasses hY ∧
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (w ≫ φ))) ∈ capClasses hY := by
  refine forced_mem_classes hY hadj (h.isZigzag φ hY) (h'.isMirroredZigzag φ hY) ?_
  simp only [regionCorner, oldData, toCorner, mapSpace.precomp_ofHom, ← Category.assoc] at e ⊢
  exact mapSpace.π₀_mk_ofHom_comp_right e φ

end Births

end TangleGeneral.Values

end
