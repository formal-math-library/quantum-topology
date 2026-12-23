import Canon.TangleGeneral.Generation.Proofs.CentredStep.Class
import Canon.TangleGeneral.Generation.Proofs.Exports
import Canon.TangleGeneral.Generation.Proofs.Steps.Centre

/-!
# The minima are attached by the members of a minimum

A natural family of members in the cell which are horizontal at the origin only attaches the
minima to the regular curves, as soon as its turns at the origins are all turns up to weak
equivalence, the new families of each slot of a centred step are read by their turns at the
centres by weak equivalences, and the step includes locally in the minima.

## Main results

* `TangleGeneral.Generation.CellFamily.IsCentred.mem_onePointSub`: the members lie in the step.
* `TangleGeneral.Generation.CellFamily.IsCentred.isAttached_minimaCurves`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation.CellFamily.IsCentred

variable {k : ℕ} {S : SSet.{0}} {E : CellFamily k S} (hE : E.IsCentred)

include hE in
/-- Where the old condition fails at the origins, these are the centres. -/
theorem hasCentre_member {P₀ : PointCondition k} {L : SimplexCategoryᵒᵖ} (u : S.obj L)
    (h : ∀ s : ExtSimplex L.unop.len, ¬ P₀ (E.member u).M ((0 : Fin 0 → ℝ), 0, s)
      ((E.member u).markAt (hE.origin_mem u s))) :
    HasCentre P₀ (E.member u) := by
  refine ⟨fun _ ↦ 0, continuous_const, fun x ↦ ⟨fun ⟨hx, hh, _⟩ ↦
    (hE.horizontal_iff u x hx).1 hh, fun e ↦ ?_⟩⟩
  obtain ⟨x₀, x₁, s⟩ := x
  obtain rfl : x₁ = 0 := e
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  exact ⟨hE.origin_mem u s, (hE.horizontal_iff u _ (hE.origin_mem u s)).2 rfl, h s⟩

include hE in
/-- **The members lie in the class of one new point**, when they have the allowed condition and
the property, and not the old condition, at the origins. -/
theorem mem_onePointSub {P₀ Q : PointCondition k} {R : MemberCondition k}
    (hP₀ : IsExactCondition P₀) (hQ : IsLocalCondition Q) (hR : IsMemberCondition P₀ R)
    {L : SimplexCategoryᵒᵖ} (u : S.obj L)
    (h₀ : ∀ s : ExtSimplex L.unop.len, ¬ P₀ (E.member u).M ((0 : Fin 0 → ℝ), 0, s)
      ((E.member u).markAt (hE.origin_mem u s)))
    (h₁ : ∀ s : ExtSimplex L.unop.len, Q (E.member u).M ((0 : Fin 0 → ℝ), 0, s)
      ((E.member u).markAt (hE.origin_mem u s)))
    (hmember : R (E.member u)) :
    (onePointSub hP₀ hQ hR).Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := L)
      (E.member u) :=
  ⟨(hE.hasPoints_member_iff E Q u).2 h₁, Or.inr ⟨hE.hasCentre_member u h₀, hmember⟩⟩

include hE in
/-- The member at the identity is not regular. -/
theorem not_mem_regularCurves_cellMap (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (regularCurves k).Mem
      ((E.cellMap.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)) :=
  hE.not_mem_cellMap_id E isLocalCondition_noPoint u (s := ExtSimplex.vertex 0) fun h ↦ h

/-- **The minima are attached by the cell of a centred family**, given the weak equivalences of
its turns and of the turns at the centres of each slot, and the locality of the step. -/
theorem isAttached_minimaCurves {W : Sub (Marked k)}
    (h : IsCentredStep isExactCondition_noPoint W) (hW : W ≤ minimaCurves k)
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L),
      W.Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := L) (E.member u))
    (hloc : IsLocal (Sub.homOfLE hW)) (hρ : Canon.IsWeakEquivalence hE.originTurn)
    (hr : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K),
      Canon.IsWeakEquivalence
        ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.turnReading K)) :
    IsAttached (cellBoundaryWithι k S)
      (attachingMap E.cellMap (IsCentredStep.mem_pointsSub_app_iff
        (hP₀ := isExactCondition_noPoint) E.cellMap hE.not_mem_regularCurves_cellMap))
      (Sub.lift E.cellMap W (E.mem_cellMap W hmem) ≫ Sub.homOfLE hW)
      (Sub.homOfLE (regularCurves_le_minimaCurves k)) :=
  Generation.isAttached_minimaCurves E.cellMap (E.mem_cellMap W hmem) hE.originTurn hρ h
    hE.not_mem_regularCurves_cellMap h.turnReading hW hloc hr
    fun _ _ z hz ↦ hE.turnReading_cellMap h z hz

end TangleGeneral.Generation.CellFamily.IsCentred
