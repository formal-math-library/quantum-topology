import Canon.TangleGeneral.Values.Proofs.Extension.Pair
import Canon.TangleGeneral.Values.Proofs.Forced.Units
import Canon.TangleGeneral.Values.Proofs.Mirror.Zigzag
import Canon.TangleGeneral.Values.Proofs.Pointed.Components

/-!
# Regular data of both births at an aligned parameter

A cap lies in a birth on each side.  At an aligned parameter the old data with the long box of
both births are given, with invertible boxes and idle outer edges.

## Main definitions

* `TangleGeneral.Values.mirrorLong`: the old data with the long box of the mirrored configuration.
* `TangleGeneral.Values.IsRegularBirth`, `IsRegularMirroredBirth`: invertible boxes and idle outer
  edges on the data with the long box.

-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge Limits HomotopicalAlgebra
open HigherCat hiding cellIndex
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (avoiding pairIndex pairRegion pairLong pairOld pairCorner pairLong_le
  pairOld_le_long pairCorner_le_old Face)
open CobordismGeneral.Values (mirrorRegion shiftCuts pairFace_mem_mirror)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-! ### The shapes -/

/-- The old data with the long box of the mirrored configuration. -/
abbrev mirrorLong : Faces pairIndex :=
  reflectFaces (0 : Fin 2) pairLong

/-- A face of the configuration lies in the data with the long box when it misses a vertex of
each of the two boxes left out. -/
theorem pairFace_mem_long {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b))
      (pairFace α β) ∈ pairRegion)
    (h' : (∀ q, α.toOrderHom q ≠ 0) ∨ (∀ q, β.toOrderHom q ≠ 1) ∨ ∀ q, β.toOrderHom q ≠ 2) :
    CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b))
      (pairFace α β) ∈ pairLong := by
  have h₀ : ∀ {s : Finset (Fin 4)}, (0 : Fin 4) ∈ s →
      CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈
        avoiding (k := pairIndex) s ({1, 2} : Finset (Fin 3)) := fun hs ↦
    pairFace_mem_avoiding (by
      rcases h' with h' | h' | h'
      exacts [Or.inl ⟨0, hs, h'⟩, Or.inr ⟨1, by decide, h'⟩, Or.inr ⟨2, by decide, h'⟩])
  exact ⟨⟨h, h₀ (by decide)⟩, h₀ (by decide)⟩

/-- A face of the mirrored configuration lies in the data with the long box when it misses a
vertex of each of the two boxes left out. -/
theorem pairFace_mem_mirrorLong {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b))
      (pairFace α β) ∈ mirrorRegion)
    (h' : (∀ q, α.toOrderHom q ≠ 3) ∨ (∀ q, β.toOrderHom q ≠ 1) ∨ ∀ q, β.toOrderHom q ≠ 2) :
    CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b))
      (pairFace α β) ∈ mirrorLong := by
  have h₀ : ∀ {s : Finset (Fin 4)}, (3 : Fin 4) ∈ s →
      CobordismLow.Local.face (d := CobordismLow.Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈
        avoiding (k := pairIndex) s ({1, 2} : Finset (Fin 3)) := fun hs ↦
    pairFace_mem_avoiding (by
      rcases h' with h' | h' | h'
      exacts [Or.inl ⟨3, hs, h'⟩, Or.inr ⟨1, by decide, h'⟩, Or.inr ⟨2, by decide, h'⟩])
  exact ⟨⟨(SetLike.ext_iff.1 reflectFaces_pairRegion _).2 h,
    (SetLike.ext_iff.1 (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _ rfl) _).2
      (h₀ (s := ({0, 3} : Finset (Fin 4)).image Fin.rev) (by decide))⟩,
    (SetLike.ext_iff.1 (reflectFaces_avoiding ({0, 2} : Finset (Fin 4)) _ rfl) _).2
      (h₀ (s := ({0, 2} : Finset (Fin 4)).image Fin.rev) (by decide))⟩

/-- The shifted corner lies in the mirrored data with the long box. -/
theorem labelledFace_shiftVertices_comp_mem_mirrorLong {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (h : labelledFace f ∈ pairCorner) :
    labelledFace (CobordismGeneral.Values.shiftVertices.op ≫ f) ∈ mirrorLong := by
  have two : ∀ {s : Finset (Fin 3)}, (2 : Fin 3) ∈ s →
      ¬ s ⊆ (labelledFace (CobordismGeneral.Values.shiftVertices.op ≫ f)).1 1 := fun hs hsub ↦
    (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (h.1.2 (hsub hs))
  exact ⟨⟨(SetLike.ext_iff.1 reflectFaces_pairRegion _).2
      (labelledFace_shiftVertices_comp_mem f h),
    (SetLike.ext_iff.1 (reflectFaces_avoiding ({0, 3} : Finset (Fin 4)) _ rfl) _).2
      fun e ↦ two (by decide) e.2.2⟩,
    (SetLike.ext_iff.1 (reflectFaces_avoiding ({0, 2} : Finset (Fin 4)) _ rfl) _).2
      fun e ↦ two (by decide) e.2.2⟩

variable {Y : Local.Diagram 2}

/-- Restriction keeps the values on the configuration. -/
theorem pairValue_precomp {s t : Faces pairIndex} (hst : s ≤ t)
    (y : (mapSpace (shape t).toDiagram Y) _⦋0⦌) {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) {h} :
    pairValue ((mapSpace.precomp (shapeMap hst) Y).app (op ⦋0⦌) y) α β h =
      pairValue y α β (hst h) :=
  faceValue_precomp hst y (pairMap α β) h

/-! ### Regular data -/

/-- Data with the long box whose regular boxes and long box are invertible and whose bottom and
top are idle. -/
structure IsRegularBirth (o : (mapSpace (shape pairLong).toDiagram Y) _⦋0⦌) : Prop where
  /-- The lower left box. -/
  left : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_long (pairFace_mem (by decide) (by decide)) (by decide))
  /-- The upper right box. -/
  right : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem_long (pairFace_mem (by decide) (by decide)) (by decide))
  /-- The long box. -/
  long : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3))
    (pairFace_mem_long (pairFace_mem (by decide) (by decide)) (by decide))
  /-- The bottom of the lower right box. -/
  bottom : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (pairFace_mem_long (pairFace_mem (by decide) (by decide)) (by decide)))
  /-- The top of the upper left box. -/
  top : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    (pairFace_mem_long (pairFace_mem (by decide) (by decide)) (by decide)))

/-- Mirrored data with the long box whose regular boxes and long box are invertible and whose
bottom and top are idle. -/
structure IsRegularMirroredBirth (o : (mapSpace (shape mirrorLong).toDiagram Y) _⦋0⦌) : Prop where
  /-- The lower right box. -/
  right : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_mirrorLong (pairFace_mem_mirror (by decide) (by decide)) (by decide))
  /-- The upper left box. -/
  left : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (0 : Fin 3))
    (pairFace_mem_mirrorLong (pairFace_mem_mirror (by decide) (by decide)) (by decide))
  /-- The long box. -/
  long : IsInvertibleBox o (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
    (SimplexCategory.δ (1 : Fin 3))
    (pairFace_mem_mirrorLong (pairFace_mem_mirror (by decide) (by decide)) (by decide))
  /-- The bottom of the lower left box. -/
  bottom : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (pairFace_mem_mirrorLong (pairFace_mem_mirror (by decide) (by decide)) (by decide)))
  /-- The top of the upper right box. -/
  top : IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    (pairFace_mem_mirrorLong (pairFace_mem_mirror (by decide) (by decide)) (by decide)))

variable {hY : IsPlane Y}

/-! ### Extensions -/

/-- A point over chosen components extends. -/
theorem exists_app_eq_of_extendsOver {J : Type} [SmallCategory J] {Z X X' : J ⥤ SSet.{0}}
    {α : X ⟶ X'} {T : Set (SSet.π₀ (mapSpace X Z))} (h : Local.ExtendsOver Z T α)
    {x : (mapSpace X Z) _⦋0⦌} (hx : SSet.π₀.mk x ∈ T) :
    ∃ y, (mapSpace.precomp α Z).app (op ⦋0⦌) y = x := by
  have : Mono (initial.to (Δ[0] : SSet.{0})) := MorphismProperty.monomorphisms.infer_property _
  obtain ⟨w, -, hw⟩ := h (initial.to (Δ[0] : SSet.{0})) (initial.to _) (SSet.const x)
    (initial.hom_ext _ _) fun b ↦ by simpa using hx
  exact ⟨SSet.yonedaEquiv w, (SSet.yonedaEquiv_comp w _).symm.trans
    ((congrArg SSet.yonedaEquiv hw).trans (SSet.yonedaEquiv_const x))⟩

end TangleGeneral.Values
