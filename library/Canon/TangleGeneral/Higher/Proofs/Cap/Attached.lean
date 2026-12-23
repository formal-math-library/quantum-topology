import Canon.TangleGeneral.Assembly.Proofs.Step
import Canon.TangleGeneral.Generation.Proofs.Exports
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep
import Canon.TangleGeneral.Local.Proofs.Families

/-!
# The caps are attached to the tangles without critical points

Let a filtration of a model of the tangles of dimension `n + 1` have at its bottom those without
critical points and let a class of new families, each with a slot, include locally in the first
step.  When the new families of each slot are read by weak equivalences and so are the caps, the
first step is the bottom with the cell of a cap times its parameters attached along its boundary,
up to a local map.  With such an attachment a filtered model over a model of the framed tangles
gives generators.

## Main definitions and results

* `TangleGeneral.Higher.IsCentredStep.isAttached_index_zero`: the caps are attached along a
  centred step over the families without marked points.
* `TangleGeneral.Higher.capGenerators`: generators from a filtered model with attached caps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Local (Diagram Sub IsLocal)
open TangleGeneral.Generation (IsAttached cellWith cellBoundaryWith cellBoundaryWithι attachingMap
  newPart slotPart OffBoundary IsOnBoundary)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **The caps are attached along a centred step.**  When the bottom is the families without
marked points, a centred step over them includes locally in the first step, and the new families
of each slot and the caps are read by weak equivalences, the caps are attached. -/
theorem IsCentredStep.isAttached_index_zero {F : Diagram (k + n + 1)} {M : PointMarking F}
    {W V U : Sub F} (h : IsCentredStep M W) (hM : V = M.unmarked) (hVU : V ≤ U)
    (hW : W ≤ U) (hloc : IsLocal (Sub.homOfLE hW))
    {S R : SSet.{0}} (φ : cellWith (k + n) S ⟶ F)
    (hφ : ∀ {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((cellWith (k + n) S).obj K).obj l), W.Mem ((φ.app K).app l z))
    (hcell : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), ¬ M.unmarked.Mem
      ((φ.app (op (cellIndex (k + n + 1) (k + n + 1)))).app l (ULift.up (𝟙 _), u)))
    (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (r : ∀ K, (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ R)
    (hr : ∀ (K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (cellIndex (k + n + 1) (k + n + 1)) K),
      Canon.IsWeakEquivalence ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ r K))
    (hread : ∀ (K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((cellWith (k + n) S).obj K).obj l)
      (hz : (φ.app K).app l z ∈ (newPart h.mem_of_simplicial K).obj l),
        (r K).app l ⟨_, hz⟩ = ρ.app l z.2) :
    IsAttached (cellBoundaryWithι (k + n) S)
      (attachingMap φ (hM ▸ fun z ↦ IsCentredStep.mem_unmarked_app_iff (M := M) φ hcell z :
        ∀ {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
          (z : ((cellWith (k + n) S).obj K).obj l), V.Mem ((φ.app K).app l z) ↔
            IsOnBoundary (cellIndex (k + n + 1) (k + n + 1)) z.1.down))
      (Sub.lift φ W hφ ≫ Sub.homOfLE hW) (Sub.homOfLE hVU) := by
  subst hM
  exact (h.isAttached φ hφ hcell ρ hρ r hr hread).comp_isLocal hloc

/-- A filtered model over a model of the framed tangles, with completed families seen as all
tangles, the framed point at the bottom and the caps attached along their boundaries at the first
step, as generators. -/
def capGenerators {model : Diagram (k + (n + 1))} {part : ℕ → Sub model}
    (hpart : Monotone part) {top : ℕ} (htop : 2 ≤ top)
    {tangles completed : Diagram (k + (n + 1))} (toTangles : Tang 0 k (n + 1) ⟶ tangles)
    (htoTangles : IsLocal toTangles) {topModel : Diagram (k + (n + 1))}
    (toTopModel : (part top).toDiagram ⟶ topModel) (htoTopModel : IsLocal toTopModel)
    (forgetModel : topModel ⟶ tangles) (completion : completed ⟶ topModel)
    (hcompletion : IsLocal (completion ≫ forgetModel))
    (point : pushout (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
        representable.desc (Tang.pointIntervals k (n + 1)))
      (representableBoundaryι (cellIndex (k + (n + 1)) k)) ⟶ (part 0).toDiagram)
    (hpoint : point ≫ Sub.homOfLE (hpart (Nat.zero_le top)) ≫ toTopModel ≫ forgetModel =
      pushout.desc (Tang.empty 0 k (n + 1)) (representable.desc (Tang.point 0 k (n + 1)))
        (Tang.cellBoundary_point 0 k (n + 1)).symm ≫ toTangles)
    (pointCompleted : pushout (representableBoundaryι (cellIndex (k + (n + 1)) k) ≫
        representable.desc (Tang.pointIntervals k (n + 1)))
      (representableBoundaryι (cellIndex (k + (n + 1)) k)) ⟶ completed)
    (hpointCompleted : pointCompleted ≫ completion =
      point ≫ Sub.homOfLE (hpart (Nat.zero_le top)) ≫ toTopModel)
    {S : SSet.{0}} {b : cellBoundaryWith (k + n) S ⟶ (part 0).toDiagram}
    {c : cellWith (k + n) S ⟶ (part 1).toDiagram}
    (h : IsAttached (cellBoundaryWithι (k + n) S) b c (Sub.homOfLE (hpart (Nat.zero_le 1)))) :
    Generators k (n + 1) where
  model := model
  part := part
  monotone_part := hpart
  top := top
  two_le_top := htop
  tangles := tangles
  toTangles := toTangles
  isLocal_toTangles := htoTangles
  topModel := topModel
  toTopModel := toTopModel
  isLocal_toTopModel := htoTopModel
  forgetModel := forgetModel
  completed := completed
  completion := completion
  isLocal_completion := hcompletion
  point := point
  point_forget := hpoint
  pointCompleted := pointCompleted
  pointCompleted_completion := hpointCompleted
  boundary := cellBoundaryWith (k + n) S
  cap := cellWith (k + n) S
  boundaryMap := b
  boundaryι := cellBoundaryWithι (k + n) S
  mono_boundaryι := Local.mono_whiskerRight _ S
  capMap := c
  comm := h.comm
  isLocal_attach := h.isLocal_desc

end TangleGeneral.Higher
