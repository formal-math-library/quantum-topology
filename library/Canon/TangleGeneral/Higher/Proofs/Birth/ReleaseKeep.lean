import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValuesKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.TailReach

/-!
# The part at the births keeps released values

Releasing or moving the values of the graphs at the end of a deformation leaves their points and
boxes. So in the new part at the births all that this asks is a chart with the data at each
parameter: the class holds the tangles formed near each member.

## Main results

* `TangleGeneral.Higher.GraphChoice.valued_mem_of_data`: graphs with other shares and values.
* `TangleGeneral.Higher.GraphChoice.releaseMem_of_data`: **the release stays.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 1 ≤ n)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {S : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
  {r : Fin (k + n)} (C : GraphChoice S r) {L : SimplexCategoryᵒᵖ} (D : S.Data L)

include hπ hn hBP hle hall

/-- **Graphs at the end with other shares and values stay in the new part at the births**, when at
each parameter a chart has the data. -/
theorem GraphChoice.valued_mem_of_data (α : TwistAction k (n + 1) (Mark k n))
    (sh : C(ExtSimplex L.unop.len, unitInterval)) {kk' : Fin (k + (n + 1)) → ℕ}
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre ρ.M s)
    (hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane (C.plane (fun _ ↦ 1) D s.1) r
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)))
    (hform : ∀ s, ∃ dom φ F sh',
      IsBirthChart (l := 0) p (memberOverPoint (planeGraphSet (C.centre (fun _ ↦ 1) D)
          (C.plane (fun _ ↦ 1) D) (C.height (fun _ ↦ 1) D) (C.intervals (fun _ ↦ 1) D)) s)
        dom φ F sh' ∧
      HasMemberAxisData p Q (simplexMembers (planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D)
        (C.contDiff_centre _ D) (C.contDiff_height _ D) (C.placed _ D) α sh ρ (sectionPoints _ o ho)
          fun q ↦ hU q.1.2) s) dom φ F) :
    planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre _ D)
        (C.contDiff_height _ D) (C.placed _ D) α sh ρ (sectionPoints _ o ho) (fun q ↦ hU q.1.2) ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L :=
  mem_birthPart_inf_newPart_of_toPBordSimplex_eq h hπ hn hBP hall
    (ρ₁ := (C.graph (fun _ ↦ 1) D).1)
    (ρ₂ := planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre _ D)
      (C.contDiff_height _ D) (C.placed _ D) α sh ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2) rfl
    (C.mem (fun _ ↦ 1) D) hform (hle _ fun s ↦ by
      obtain ⟨dom, φ, F, sh', hb, hdata⟩ := hform s
      exact hasBirthFormNear_of_memberChart hπ hb hdata)

/-- **The release of the values stays in the new part at the births**, when at each share on the way
and each parameter a chart has the data. -/
theorem GraphChoice.releaseMem_of_data (w : Fin (L.unop.len + 1) → ℝ)
    (hform : ∀ s, ∃ dom φ F sh',
      IsBirthChart (l := 0) p (memberOverPoint (planeGraphSet (C.centre (fun _ ↦ 1) D)
          (C.plane (fun _ ↦ 1) D) (C.height (fun _ ↦ 1) D) (C.intervals (fun _ ↦ 1) D)) s)
        dom φ F sh' ∧
      HasMemberAxisData p Q (simplexMembers (planeGraphLabelled (C.isPlaneField (fun _ ↦ 1) D)
        (C.contDiff_centre _ D) (C.contDiff_height _ D) (C.placed _ D) C.action
          (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
          (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
            fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) s) dom φ F) :
    planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
        (C.placed _ D) C.action (C.releasedShare w D) (C.source (fun _ ↦ 1) D)
        (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 1) D))
        (fun q ↦ C.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L :=
  C.valued_mem_of_data h hπ hn hBP hle hall D C.action (C.releasedShare w D) _ (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource (fun _ ↦ 1) D) hform

end TangleGeneral.Higher

end
