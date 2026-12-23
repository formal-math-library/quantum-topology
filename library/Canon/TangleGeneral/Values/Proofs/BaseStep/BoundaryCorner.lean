import Canon.TangleGeneral.Values.Proofs.BaseStep.Boundary
import Canon.TangleGeneral.Values.Proofs.BaseStep.CornerSquare

/-!
# Corners over boundaries from triangles

The square of a boundary of a cap with a given triangle has the long edge of the triangle as its
target and the object on its other three sides.  So a square with these sides fills the boundary
to a corner.

## Main results

* `TangleGeneral.Values.boundaryReading_boundarySides`: the sides of its square.
* `TangleGeneral.Values.boundaryTop_boundaryReading`: its triangle.
* `TangleGeneral.Values.exists_boundaryCorner`: the corners with a given square on it.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow (Local.pairIndex Local.cornerBoundary Local.cornerSides Local.pairCorner)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ} {Y : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
  {M : SSet.{0}} (τ : M ⟶ Y.obj (op (DualPart.cellIndex 2 0)))
  (h : ∀ v : Fin 2, τ ≫ Y.map (triangleVertex (![0, 2] v)) = SSet.const (objPoint y _))

/-- They are constant on the bottom and the outer sides. -/
theorem boundaryReading_base :
    boundaryReading τ h ≫ mapSpace.precomp (shapeMap outerBase_le_boundary) Y =
    SSet.const (constVertex (shape outerBase).toDiagram y) :=
  faceLift_base _ _ _ _ _

/-- On vertices the triangle on top is the given one. -/
theorem boundaryTop_boundaryReading (o : M _⦋0⦌) :
    boundaryTop ((boundaryReading τ h).app (op ⦋0⦌) o) = τ.app (op ⦋0⦌) o := by
  have H := boundaryReading_faceEval (eT := τ) h
  generalize boundaryReading τ h = g at H ⊢
  subst H
  rw [NatTrans.comp_app_apply, faceEval_app_zero]
  rfl

/-- Their values at the faces of the triangle are those of the triangle. -/
theorem boundaryReading_face {f : op Local.pairIndex ⟶ J} (a : op (DualPart.cellIndex 2 0) ⟶ J)
    (e : f = topTriangle ≫ a) (hf : labelledFace f ∈ Local.cornerBoundary) :
    boundaryReading τ h ≫ faceEval f hf = τ ≫ Y.map a := by
  rw [← faceEval_map topTriangle a topTriangle_mem_cornerBoundary e, ← Category.assoc,
    boundaryReading_faceEval]

/-- Their values at the outer faces are the object. -/
theorem boundaryReading_outer {f : op Local.pairIndex ⟶ J} (hf : labelledFace f ∈ outerBase) :
    boundaryReading τ h ≫ faceEval f (outerBase_le_boundary hf) = SSet.const (objPoint y J) := by
  rw [← precomp_shapeMap_faceEval outerBase_le_boundary f hf, ← Category.assoc,
    boundaryReading_base, faceEval, ← Category.assoc, SSet.const_comp, precomp_constVertex,
    const_constVertex_evalCorep]

/-- The bottom of the square is outer. -/
theorem squareBottom_mem : labelledFace (squareFace ≫ sideFace (.inl 0)) ∈ outerBase := by
  have e : squareFace ≫ sideFace (.inl 0) =
      pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) :=
    Quiver.Hom.unop_inj (funext fun i ↦ match i with
      | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by revert q; decide))
      | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))
  rw [e]
  exact bottom_mem_outerBase (by decide) (by decide)

/-- The two sides of the square are outer. -/
theorem squareSide_mem (v : Fin 2) :
    labelledFace (squareFace ≫ sideFace (.inr v)) ∈ outerBase := by
  let g := squareFace ≫ sideFace (.inr v)
  have hb : labelledFace g ∈ Local.cornerBoundary := by
    have := sideFace_mem (.inr v) (𝟙 _)
    rwa [Category.comp_id] at this
  have h₀ : ∀ x, x ∈ (labelledFace g).1 0 → x = (![1, 3] : Fin 2 → Fin 4) v := fun x hx ↦ by
    obtain ⟨q, rfl⟩ := (mem_labelledFace_iff g 0 x).1 hx
    exact (by decide : ∀ w : Fin 2,
      (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom w = ![1, 3] w) v
  have hne := (by decide : ∀ w : Fin 2, (![1, 3] : Fin 2 → Fin 4) w ≠ 2 ∧
    ¬(1 = (![1, 3] : Fin 2 → Fin 4) w ∧ 3 = (![1, 3] : Fin 2 → Fin 4) w)) v
  have h2 : ∀ {s : Finset (Fin 4)}, (2 : Fin 4) ∈ s → ¬ s ⊆ (labelledFace g).1 0 :=
    fun hs h ↦ hne.1 (h₀ _ (h hs)).symm
  have h13 : labelledFace g ∈ Local.cornerSides :=
    ⟨hb, fun h ↦ hne.2 ⟨h₀ 1 (h.2.1 (Finset.mem_insert_self _ _)),
      h₀ 3 (h.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩⟩
  exact ⟨⟨⟨h13, fun h ↦ h2 (Finset.mem_insert_self _ _) h.2.1⟩,
    ⟨h13, fun h ↦ h2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h.2.1⟩⟩,
    fun h ↦ h2 (Finset.mem_singleton_self _) h.2.1⟩

/-- The target of the square is the long edge of the triangle. -/
theorem squareFace_target : squareFace ≫ sideFace (.inl 1) =
    topTriangle ≫ triangleEdge 1 :=
  Quiver.Hom.unop_inj (funext fun i ↦ match i with
    | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by
        revert q; decide))
    | 1 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (_ : Fin 1) ↦ rfl)))

/-- **The sides of their square**: the long edge of the triangle and the object. -/
theorem boundaryReading_boundarySides :
    boundaryReading τ h ≫ boundarySides Y =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (τ ≫ Y.map (triangleEdge 1))
          (SSet.const (objPoint y _)))
        (CartesianMonoidalCategory.lift (SSet.const (objPoint y _))
          (SSet.const (objPoint y _))) := by
  rw [boundarySides, CartesianMonoidalCategory.comp_lift]
  congr 1 <;> (erw [CartesianMonoidalCategory.comp_lift]; congr 1)
  exacts [boundaryReading_face τ h _ squareFace_target _,
    boundaryReading_outer τ h squareBottom_mem, boundaryReading_outer τ h (squareSide_mem 0),
    boundaryReading_outer τ h (squareSide_mem 1)]

/-- **The corners with a given square and triangle** on the boundary of the latter. -/
theorem exists_boundaryCorner (σ : M ⟶ Y.obj (op (DualPart.cellIndex 1 1)))
    (htgt : σ ≫ Y.map squareTarget = τ ≫ Y.map (triangleEdge 1))
    (hsrc : σ ≫ Y.map squareSource = SSet.const (objPoint y _))
    (hside : ∀ v, σ ≫ Y.map (squareSide v) = SSet.const (objPoint y _)) :
    ∃ c : M ⟶ mapSpace (shape Local.pairCorner).toDiagram Y,
      c ≫ mapSpace.precomp (shapeMap CobordismLow.Local.cornerBoundary_le) Y = boundaryReading τ h ∧
        c ≫ faceEval squareFace squareFace_mem = σ :=
  let sq := isPullback_boundarySides Y
  have w : boundaryReading τ h ≫ boundarySides Y = σ ≫ squareSides Y := by
    rw [boundaryReading_boundarySides, squareSides, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, htgt, hsrc,
      hside, hside]
  ⟨sq.lift _ _ w, sq.lift_fst _ _ w, sq.lift_snd _ _ w⟩

end TangleGeneral.Values

end
