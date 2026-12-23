import Canon.TangleGeneral.Generation.Proofs.Steps.Centre
import Canon.TangleGeneral.Generation.Proofs.Steps.MarkSign

/-!
# Reading the new families of the step of the maxima at their centres

In a centred step over the minima inside the marked extrema the centres of a new family are
marked maxima, so the mark has a sign on the turn there, continuous in the parameter, and the
family reads a simplex of turns with signs.  For a map of the cell whose marks do not vanish on
the tangents at the origins, the reading is that of the origins.

## Main definitions

* `TangleGeneral.Generation.IsCentredStep.signedReading`: the turns with signs at the centres.
* `TangleGeneral.Generation.CellFamily.IsCentred.originSignedTurn`: those at the origins.

## Main results

* `TangleGeneral.Generation.CellFamily.IsCentred.signedReading_cellMap`: the reading of the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {W : Sub (Marked k)}

namespace IsCentredStep

variable (h : IsCentredStep (isExactCondition_minimumPoint (k := k)) W) (hW : W ≤ maximaCurves k)
  {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

include hW in
/-- The centres are marked maxima: the mark does not vanish on the tangents there. -/
theorem markPairing_centrePoint_ne_zero (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : markPairing z.1 (h.centrePoint z s).1 ≠ 0 := by
  obtain ⟨hx, hh, hn⟩ := h.isNewPoint_centre z s
  exact ((hW z.1 z.2.1 _ hx hh).resolve_left hn).markPairing_ne_zero hx

/-- **The turns with signs at the centres.** -/
def signedReading (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ signedTurnSet 0 k where
  app L := ↾fun z ↦ readSignedTurn (MarkedSimplex.toTangSimplex z.1) (h.centrePoint z)
    (markSign (σ := z.1) ⟨fun s ↦ (h.centrePoint z s).1,
      continuous_subtype_val.comp (h.centrePoint z).continuous⟩
      (h.markPairing_centrePoint_ne_zero hW z))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine (map_readSignedTurn f.unop (h.centrePoint z) _ _ _
      (h.spatialHorizontal_centrePoint f z) fun s ↦ ?_).symm
    refine markSign_congr (σ := z.1) (σ' := MarkedSimplex.spatial f.unop.toOrderHom z.1) _ _ _ _ ?_
    exact (markPairing_spatial z.1 f.unop.toOrderHom _).trans
      (congrArg (fun p ↦ markPairing z.1 p.1) (h.spatialHorizontal_centrePoint f z s))

end IsCentredStep

namespace CellFamily.IsCentred

variable {S : SSet.{0}} {E : CellFamily k S} (hE : E.IsCentred)
  (hsign : ∀ {L : SimplexCategoryᵒᵖ} (u : S.obj L) (s : ExtSimplex L.unop.len),
    markPairing (E.member u) (hE.originPoint u s).1 ≠ 0)

/-- **The turns with signs at the origins.** -/
def originSignedTurn : S ⟶ signedTurnSet 0 k where
  app L := ↾fun u ↦ readSignedTurn (E.member u).toTangSimplex (hE.originPoint u)
    (markSign (σ := E.member u) ⟨fun s ↦ (hE.originPoint u s).1,
      continuous_subtype_val.comp (hE.originPoint u).continuous⟩ (hsign u))
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun u ↦ by
    have key : ∀ (σ : MarkedSimplex (cellLengths k) L'.unop.len)
        (p : C(ExtSimplex L'.unop.len, HorizontalPoint σ.toTangSimplex))
        (hp : ∀ s, markPairing σ (p s).1 ≠ 0),
        σ = (E.member u).spatial f.unop.toOrderHom →
        (∀ s, (p s).1.1 = (euclid 0 (k + 1) ((0 : Fin 0 → ℝ), 0), s)) →
        readSignedTurn σ.toTangSimplex p
            (markSign ⟨fun s ↦ (p s).1, continuous_subtype_val.comp p.continuous⟩ hp) =
          (signedTurnSet 0 k).map f (readSignedTurn (E.member u).toTangSimplex (hE.originPoint u)
            (markSign ⟨fun s ↦ (hE.originPoint u s).1,
              continuous_subtype_val.comp (hE.originPoint u).continuous⟩ (hsign u))) := by
      rintro σ p hp rfl hps
      have hpt : ∀ s, spatialHorizontal (z := (E.member u).toTangSimplex) f.unop.toOrderHom (p s) =
          hE.originPoint u (ExtSimplex.map f.unop.toOrderHom s) := fun s ↦
        Subtype.ext (Subtype.ext (by
          change ((p s).1.1.1, ExtSimplex.map f.unop.toOrderHom (p s).1.1.2) = _
          rw [hps s]
          rfl))
      refine (map_readSignedTurn (z := (E.member u).toTangSimplex) f.unop (hE.originPoint u) _ p _
        hpt fun s ↦ ?_).symm
      refine markSign_congr (σ := E.member u) _ _ _ _ ?_
      exact (markPairing_spatial (E.member u) f.unop.toOrderHom _).trans
        (congrArg (fun q ↦ markPairing (E.member u) q.1) (hpt s))
    exact key _ (hE.originPoint (S.map f u)) (hsign (S.map f u)) (E.member_map f u) fun s ↦ rfl

/-- **The reading of the cell is the turn with the sign at the origin.** -/
theorem signedReading_cellMap (h : IsCentredStep (isExactCondition_minimumPoint (k := k)) W)
    (hW : W ≤ maximaCurves k) {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((cellWith k S).obj K).obj L)
    (hz : (E.cellMap.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    (h.signedReading hW K).app L ⟨_, hz⟩ = (hE.originSignedTurn hsign).app L z.2 := by
  have hpt : ∀ s, reindexHorizontal (z := (E.member z.2).toTangSimplex)
      (fun i ↦ (z.1.down i).toOrderHom) (h.centrePoint ⟨_, hz⟩ s) =
        hE.originPoint z.2 s := fun s ↦ by
    obtain ⟨hx, hh, -⟩ := h.isNewPoint_centre ⟨_, hz⟩ s
    have h0 : h.centre ⟨_, hz⟩ s = 0 :=
      (hE.horizontal_iff z.2 _ hx.1).1 ((isHorizontal_inter_iff _ hx.2).1 hh)
    exact Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y)) h0) rfl))
  refine Eq.trans ?_ (readSignedTurn_reindex (z := (E.member z.2).toTangSimplex)
    (fun i ↦ (z.1.down i).toOrderHom) (hE.originPoint z.2) (h.centrePoint ⟨_, hz⟩) _ hpt)
  refine congrArg (readSignedTurn _ (h.centrePoint ⟨_, hz⟩)) (ContinuousMap.ext fun s ↦ ?_)
  refine markSign_congr (σ := E.member z.2) _ _ _ _ ?_
  exact (markPairing_reindex (E.member z.2) (fun i ↦ (z.1.down i).toOrderHom) _).trans
    (congrArg (fun q ↦ markPairing (E.member z.2) q.1) (hpt s))

end CellFamily.IsCentred

end TangleGeneral.Generation
