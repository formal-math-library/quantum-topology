import Canon.TangleGeneral.Higher.Proofs.Birth.PathStage
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelStage

/-!
# The parts at the births keep relabelled graphs

Moving and waiting labels changes the paths of planes alone: the points, boxes and values of the
graphs at the end of a deformation stay.  So where the values are those of the source points at
the end, the relabelled graphs stay in each part at the births which holds the graphs.

## Main results

* `TangleGeneral.Higher.GraphChoice.relabelMem_of_isBirthSubpart`: **the relabelled graphs stay.**
-/

open CategoryTheory Opposite HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}

/-- A part at the births holding a labelled graph with the values of its sources holds the
relabelled graphs. -/
private theorem relabelledGraph_mem
    (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hZ : IsBirthSubpart π p Q B Z) {L : SimplexCategoryᵒᵖ} (r : Fin (k + n))
    {c : (Fin (L.unop.len + 1) → ℝ) → Fin (k + n) → ℝ}
    {P : (Fin (L.unop.len + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h : (Fin (k + n) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {J : ∀ i, IntSimplex (d.unop i).len L.unop.len}
    (hP : IsPlaneField P) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
    (hJ : IsPlanePlaced c P h J) {kk' : Fin (k + (n + 1)) → ℕ}
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre ρ.M s)
    (hU : ∀ s, IsSourcePlane (P s.1) r
      (pathStart (markProj π (Mark k n)) (sourceLabel ρ o ho s)))
    (α : TwistAction k (n + 1) (Mark k n)) {sh : C(ExtSimplex L.unop.len, I)}
    (hsh : ∀ s, sh s = 1)
    (hgraph : planeGraphLabelled hP hc hh hJ α sh ρ (sectionPoints _ o ho) (fun q ↦ hU q.1.2) ∈
      Z.obj L)
    (a b : C(ExtSimplex L.unop.len, ℝ)) (hb : ∀ s, 0 ≤ b s) :
    relabelledGraph r hP hc hh hJ ρ o ho hU a b hb ∈ Z.obj L := by
  rw [← relabelledGraph_zero r hP hc hh hJ ρ o ho hU 0 0 (fun _ ↦ le_rfl) α hsh (fun _ ↦ rfl)
    fun _ ↦ rfl] at hgraph
  exact hZ.mem_of_values hB (ρ' := relabelledGraph r hP hc hh hJ ρ o ho hU a b hb)
    (ρ := relabelledGraph r hP hc hh hJ ρ o ho hU 0 0 fun _ ↦ le_rfl) rfl (fun q' q e ↦
    ((value_relabelledGraph r hP hc hh hJ ρ o ho hU a b hb q').trans (by rw [e])).trans
      (value_relabelledGraph r hP hc hh hJ ρ o ho hU 0 0 (fun _ ↦ le_rfl) q).symm) hgraph

/-- **The parts at the births keep relabelled graphs**, when the values stay at the end. -/
theorem GraphChoice.relabelMem_of_isBirthSubpart
    (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hZ : IsBirthSubpart π p Q B Z) {S : SimplexData (Z : SSet)} {r : Fin (k + n)}
    (C : GraphChoice S r)
    (hshare : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), C.share (fun _ ↦ 1) D s = 1) :
    C.RelabelMem := fun D a b hb ↦
  relabelledGraph_mem hB hZ r (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre (fun _ ↦ 1) D)
    (C.contDiff_height (fun _ ↦ 1) D) (C.placed (fun _ ↦ 1) D) (C.source (fun _ ↦ 1) D) (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource (fun _ ↦ 1) D) C.action (hshare D)
    (C.mem (fun _ ↦ 1) D) a b hb

end TangleGeneral.Higher

end
