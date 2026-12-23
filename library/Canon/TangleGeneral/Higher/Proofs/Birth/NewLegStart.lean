import Canon.TangleGeneral.Higher.Proofs.Birth.LegDescent
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.ShrinkStage

/-!
# The start of the new leg

The first map on the new middle of the part at the births takes each simplex to the family which
the squeeze there squeezes.  So flattening and shrinking from this map starts at the end of the
squeeze, and where it stays in the new middle of the part it is the first deformation of the new
leg.

## Main results

* `TangleGeneral.Higher.toSimplex_birthNewSqueeze_one`: the end of the squeeze, by the first map.
* `TangleGeneral.Higher.SimplexData.Stage.IsReached.shrink`: **the first deformation.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Generation (newPart)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (T : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet))

/-- **The end of the squeeze on the new middle** squeezes the family of the first map. -/
theorem toSimplex_birthNewSqueeze_one {L : SimplexCategoryᵒᵖ} (D : T.Data L)
    (C : FoldStar (LabelledSimplex.toPBordSimplex
      ((birthNewMap h hn hπ hQ hB (SimplexData.self _)).app L (T.toSimplex D)))) :
    (T.toSimplex ((birthNewSqueeze hπ hQ hB hn (isGoodOffHorizontal_classCondition _ _) hBP h
        T).deform (fun _ ↦ 1) D)).1 =
      squeezeFold ((birthNewMap h hn hπ hQ hB (SimplexData.self _)).app L (T.toSimplex D) :
          LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
            (fun i ↦ (d.unop i).len) L.unop.len)
        C.toProfile C.isFold C.isSmooth hn (fun _ ↦ 1) :=
  (toSimplex_birthNewSqueeze hπ hQ hB hn _ _ hBP h T D).trans
    (toSimplex_foldSqueezeStage (SimplexData.self _) _
      (nonempty_foldStar_birthFirstMap hπ hQ hB _ hn) hn
      (squeezeFold_birthFirstMap_mem hπ hQ hB _ hn) _ _ C)

variable (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (flat : SmoothMargins ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

/-- **Flattening and shrinking starts at the end of the squeeze**, where it stays in the new
middle of the part. -/
theorem SimplexData.Stage.IsReached.shrink
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
      (z : ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L),
      shrinkImage (birthNewMap h hn hπ hQ hB (SimplexData.self _))
          (nonempty_foldStar_birthNewMap h hn hπ hQ hB _) hn
          (hasMemberCharts_birthNewMap h hn hπ hQ hB _)
          (descends_birthNewMap h hn hBP hπ hQ hB _ hall) flat hflat (markTwistAction k n) w z ∈
        (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L) :
    SimplexData.Stage.IsReached
      (birthNewSqueeze hπ hQ hB hn (isGoodOffHorizontal_classCondition _ _) hBP h T)
      (shrinkStage (birthNewMap h hn hπ hQ hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ hQ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ hQ hB _)
        (descends_birthNewMap h hn hBP hπ hQ hB _ hall) flat hflat (markTwistAction k n) T
        hmem) :=
  .of_start fun _ D ↦ Subtype.ext
    ((toSimplex_birthNewSqueeze_one h hn hπ hQ hB hBP T D
      (nonempty_foldStar_birthNewMap h hn hπ hQ hB _ (T.toSimplex D)).some).trans
        (toSimplex_shrinkStage_zero _ _ hn _ _ flat hflat (markTwistAction k n) T hmem D _).symm)

end TangleGeneral.Higher
