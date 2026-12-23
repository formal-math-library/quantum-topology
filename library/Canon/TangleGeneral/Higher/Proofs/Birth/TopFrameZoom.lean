import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameMem
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducer

/-!
# Zooms of the straight graphs at the top axis stay at the births

At the time one the moved marks at the points of the inflections read the lifts of the planes along
the slopes of the values as the data do.  So the graphs of the chosen top frames there have data
along the axes where the second derivatives of the models over the magnification are allowed, and
their weighted normalising zooms stay in the part at the births and its new middle.

## Main results

* `TangleGeneral.Higher.FrameChoice.weightedZoom_ofTopFrameData_mem`: **the zooms stay.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j : ℕ} {p : Fin (j + 1 + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (j + 1 + 1))} {ι : Type} [Fintype ι] {ax : Fin (k + (j + 1))}
  {A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (j + 1)))}
  {d : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (j + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (j + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (j + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (j + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (j + 1))).obj d).obj L), B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass A p))
    (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k (j + 1) ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (j + 1 + 1))
  {S : SimplexData (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet}
  (r : (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet ⟶
    (Labelled (r := 0) (e := k) (n := j + 1 + 1) (pathStart (markProj π (Mark k (j + 1))))).obj d)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      C(ExtSimplex L.unop.len, Mark k (j + 1)))
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k (j + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass A p) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
      IsTopFrameData ax A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hax : (ax : ℕ) + 1 = k + (j + 1))

include hBP hle hall hπ h hax in
/-- **The weighted normalising zooms of the straight graphs of the chosen top frames stay** in the
part at the births and its new middle, where the second derivatives of the models over the
magnification are allowed for the data. -/
theorem FrameChoice.weightedZoom_ofTopFrameData_mem (hp : (p : ℕ) = j + 1) {a₀ : ι}
    (hA : A a₀ = 1) (C : FrameChoice S ax fun E ↦ topBirthSlopeAt ax (D (S.toSimplex E)) A)
    (haction : C.action = markTwistAction k (j + 1))
    (hframe : ∀ {L} (E : S.Data L), C.frame E = topInflectionFrame ax A
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E)))
    (hsource : ∀ {L} (E : S.Data L), C.source E = markedFamily r b (S.toSimplex E))
    (hpoint : ∀ {L} (E : S.Data L), C.point E = inflectionSource (Nat.le_add_left 1 j)
      (h (S.toSimplex E)).hasMemberCharts (h (S.toSimplex E)).exists_inflection)
    (N : NormalNumbers S) (K : CoordinateFactors k (j + 1) S)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (j + 1 + 1)) → ℝ)
    (hbase : ∀ {L} (E : S.Data L), ContDiff ℝ ∞ (base E))
    (hbasePoint : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      C.toGraphChoice.point E s = euclidVectorL (k + (j + 1 + 1)) (base E s.1))
    (hbd : ∀ {L} (E : S.Data L) (s : ExtSimplex L.unop.len),
      let z := S.toSimplex E
      let F := topInflectionFrame ax A
        (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
      ∀ Y, (F.axisPoint ax (StraightFrame.moveTime (fun _ ↦ 1) s.1) Y s.1, s) ∈
          boxFamily (C.intervals E) →
        ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦
            F.profileAt (StraightFrame.moveTime (fun _ ↦ 1) s.1) W s.1) Y),
          (s, c / μ z s) ∈ (topBirthFrame ax (D z) (topBirthSlopeAt ax (D z) A) F.centre
            (g z)).boundSet ax A
              (fun t ↦ (D z t).covectorRead ax le_rfl) fun t ↦ (D z t).mark.2.2)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L) :
    (N.weightedZoom K C.toGraphChoice base hbase hbasePoint).labelled w E ∈
      (birthPart π p (IsPairClass A p) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (j + 1))).obj d).Subcomplex).obj L := by
  refine N.labelled_weightedZoom_mem hπ (isOpenCondition_isPairClass A p)
    (Nat.le_add_left 1 j) hle hs hBP hall K C.toGraphChoice base hbase hbasePoint hax haction w E
    (fun _ ↦ rfl) (fun s ↦ ?_) fun s ↦ ?_
  · refine ⟨deriv (fun Y ↦ foldValue (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
      (Y, s)) (foldInflection (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s), ?_⟩
    have key : ∀ (ρ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
          (pathStart (markProj π (Mark k (j + 1)))) (fun i ↦ (d.unop i).len) L.unop.len)
        (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (j + 1 + 1)))))
        (ho : ∀ t, o t ∈ fibre ρ.M t), ρ = markedFamily r b (S.toSimplex E) →
        o = inflectionSource (Nat.le_add_left 1 j) (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection →
        ∀ v, (pathStart (markProj π (Mark k (j + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
          ∃ x, (C.frame E).plane s.1 x = x ∧ euclidVectorL (k + (j + 1 + 1)) (slopeLift ax
            (deriv (fun Y ↦ foldValue (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
              (Y, s)) (foldInflection
                (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s)) *ᵥ x) = v := by
      rintro ρ o ho rfl rfl v
      rw [hframe]
      exact (h (S.toSimplex E)).toIsInflectionData.source_lift (Nat.le_add_left 1 j) hax
        (fun y ↦ topInflectionFrame_plane ax A _ _ _ _ s y) v
    exact key _ _ _ (hsource E) (hpoint E)
  · have key : ∀ (F : StraightFrame k (j + 1) (j + 1) L.unop.len)
        (hF : IsStraightFrame (topBirthSlopeAt ax (D (S.toSimplex E)) A) F)
        (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1) (C.intervals E))
        (ρ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
          (pathStart (markProj π (Mark k (j + 1)))) (fun i ↦ (d.unop i).len) L.unop.len)
        (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (j + 1 + 1)))))
        (ho : ∀ t, o t ∈ fibre ρ.M t)
        (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
          (pathStart (markProj π (Mark k (j + 1))) (ρ.label ⟨(o t, t), ho t⟩)))
        (α : TwistAction k (j + 1 + 1) (Mark k (j + 1))),
        F = topInflectionFrame ax A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
          (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E)) →
        ρ = markedFamily r b (S.toSimplex E) →
        o = inflectionSource (Nat.le_add_left 1 j) (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection → α = markTwistAction k (j + 1) →
        ∃ dom φ G sh, IsBirthChart (l := 0) p
            (memberOverPoint (frameGraph hF hJ α ρ o ho hU).M s) dom φ G sh ∧
          HasMemberAxisData p (IsPairClass A p)
            (simplexMembers (frameGraph hF hJ α ρ o ho hU) s) dom φ G := by
      rintro F hF hJ ρ o ho hU α rfl rfl rfl rfl
      exact IsTopFrameData.exists_hasMemberAxisData hax hA (h (S.toSimplex E)) hp hJ s (hbd E s)
    exact key _ (C.isStraightFrame E) (C.placed _ E) _ _ (C.point_mem E) (C.isSource E) _
      (hframe E) (hsource E) (hpoint E) haction

end TangleGeneral.Higher
