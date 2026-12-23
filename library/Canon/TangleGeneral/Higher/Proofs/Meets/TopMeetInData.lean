import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomGap
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndGraphData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetIn

/-!
# Walls in to the starts of a meet from the straight starts

Over straight starts whose zooms go to the value at the inflection by the cube of the radius in
the last time the gap around the critical values reaches beyond one, and the intervals surround
the start points.  Where the source marks read the ends as the rows and products of the fields,
without weights, the data along the axes hold at the end.  So the walls move in to the starts of
the meet.

## Main results

* `TangleGeneral.Higher.FrameChoice.exists_meetWallsIn_starts`: **walls in from the starts.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold pairProfile)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Data

variable {k n : ℕ} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1 + 1))}
  {L : SimplexCategoryᵒᵖ} {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {F : TopFields k (n + 1) n L.unop.len} {G' : StraightFrame k (n + 1) (n + 1) L.unop.len}
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {ax : Fin (k + (n + 1))}
  {A : TwistAction k (n + 1 + 1) (Mark k (n + 1))} {kk' : Fin (k + (n + 1 + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1 + 1)
    (pathStart (markProj π (Mark k (n + 1)))) kk' L.unop.len}

/-- The data at the end for frames which are those of the fields. -/
theorem IsTopFields.exists_hasMemberAxisData_endGraph_of_eq
    (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F) (hone : ∃ a, g a = 1)
    (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hG : IsStraightFrame (F.readSlopes fun a ↦ topSlopeMatrix (g a)) G')
    (hframe : G' = F.frame fun a ↦ topSlopeMatrix (g a)) (hA : A = markTwistAction k (n + 1))
    (hJ : IsPlanePlaced G'.centre G'.plane (G'.timedHeight ax fun _ ↦ 1) J)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1 + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (G'.plane u.1) ax
      (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {s : ExtSimplex L.unop.len} {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1 + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ x x', F.plane s.1 x = x → F.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') = x ⬝ᵥ F.product s.1 *ᵥ x')
    (hcov : ∀ b x, F.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax a *ᵥ x) = (F.rows s.1 *ᵥ x) b)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) :
    ∃ dom φ G sh, IsBirthChart (l := 0) (Fin.last (n + 1))
        (memberOverPoint (frameGraph hG hJ A ρ o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData (Fin.last (n + 1)) (IsPairClass g (n + 1))
        (simplexMembers (frameGraph hG hJ A ρ o ho hU) s) dom φ G := by
  subst hframe hA
  exact h.exists_hasMemberAxisData_endGraph hone hax hJ o ho hU hsrc hprod hcov hwt

end Data

variable {k m : ℕ} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1)
    (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (m + 1)
      (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) hP))
  {S : SimplexData ((birthPart π (Fin.last (m + 1)) (IsPairClass g (m + 1)) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex) : SSet)}
  (c' : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))) {a₀ : ι}
  {F : ∀ {L}, S.Data L → TopFields k (m + 1) m L.unop.len}
  (hF : ∀ {L} (D : S.Data L), IsTopFields (fun a ↦ topSlopeMatrix (g a)) (F D))
  (C : FrameChoice S (Fin.last (k + m) : Fin (k + (m + 1)))
    fun D ↦ (F D).readSlopes (fun a ↦ topSlopeMatrix (g a)))
  (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1)) (hn : 0 < m + 1)
  (hframe : ∀ {L} (D : S.Data L), C.frame D = (F D).frame fun a ↦ topSlopeMatrix (g a))
  (hR : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (m + 1 + 1))
    (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) →
        ∀ x, ((F D).readSlopes (fun a ↦ topSlopeMatrix (g a)) t.1 a₀ *ᵥ x) a =
          (C.frame D).lift t.1 x r)
  (hRc : ∀ {L} (D : S.Data L) a b,
    Continuous fun t : ExtSimplex L.unop.len ↦
      (F D).readSlopes (fun a ↦ topSlopeMatrix (g a)) t.1 a₀ a b)
  (hRcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ t : ExtSimplex L.unop.len, (F D).readSlopes (fun a ↦ topSlopeMatrix (g a)) t.1 a₀ =
      (F D').readSlopes (fun a ↦ topSlopeMatrix (g a)) t.1 a₀)
  (hRnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (t : ExtSimplex L'.unop.len),
    (F (S.comap φ D)).readSlopes (fun a ↦ topSlopeMatrix (g a)) t.1 a₀ =
      (F D).readSlopes (fun a ↦ topSlopeMatrix (g a)) (ExtSimplex.map φ.unop.toOrderHom t).1 a₀)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1)
    (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 1 + 1))
  (u : ∀ {L}, S.Data L → (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L)
  (G : InTargets (n := m + 1) S d)
  {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
  (T : StraightStarts S d a₀ R') (g₀ f₀ : NaturalFunction (birthPart π (Fin.last (m + 1))
    (IsPairClass g (m + 1)) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex))

include hF hframe hBP hall hπ in
/-- **Walls in to the starts of a meet from straight starts**, in the new part at the births, when
the straight moves end at the framings of the chosen maps with their cubics, the zooms in the last
time go to the values at the inflections of the starts by the cubes of the radii, the targets are
the intervals of the meet on the sides of the start points, and the source marks read the ends by
the rows and products of the fields without weights. -/
theorem FrameChoice.exists_meetWallsIn_starts (ha₀ : g a₀ = 1)
    (hend : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len),
      let E := startDir (smoothPoint (u D) t).1
      (F D).centre t.1 = 0 ∧ (∃ b, (F D).framing t.1 = topEndFraming b E (meetFraming hone E)
        (meetMapFactor (Fin.last (m + 1)) hone E)) ∧
      (∀ Y, (F D).model (Y, t.1) =
        pairProfile 0 (Y / axisEntry (meetMap (Fin.last (m + 1)) hone E))) ∧
      4 * axisEntry (meetMap (Fin.last (m + 1)) hone E) ≤ G.width.value (S.toSimplex D) t)
    (htarget : ∀ {L} (D : S.Data L), G.target D = meetEndIntervals hone (u D) (c' D))
    (hg : ∀ {L} (D : S.Data L) t,
      (G.foldReach T).value (S.toSimplex D) t ≤ g₀.value (S.toSimplex D) t)
    (hC : ∀ {L} (D : S.Data L), C.intervals D = G.zoomedOut T g₀ _
      (fun D ↦ (C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D))
      (fun D ↦ (C.isStraightFrame D).isSaddle_saddlePath hax hn (hR D)
        (p := Fin.last (m + 1)) rfl (hRc D))
      (C.saddlePath_congr hs hn hax hR hRc hRcongr)
      (C.saddlePath_natural hs hn hax hR hRc hRnat) f₀ hn rfl hax D
      (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D)))
    (hstart : ∀ {L} (D : S.Data L),
      (∃ t₁ t₂, IsStraightFold (lastTwoIntervals (T.intervals D))
        (fun z ↦ (T.frame D).profile (z.1, z.2.1)) t₁ t₂) ∧
      (∀ s : ExtSimplex L.unop.len,
        let μ := fun x ↦ (T.frame D).profile (x, s.1)
        let o := (T.frame D).centre s.1 (Fin.last (k + m) : Fin (k + (m + 1)))
        (IsInflectedProfile μ o ∧ deriv μ o ≤ 0) ∧
        o ∈ Ioo ((T.intervals D (axisDir k (m + 1))).a 0 s)
          ((T.intervals D (axisDir k (m + 1))).b (Fin.last _) s)) ∧
      (T.frame D).model = modelProfile (T.frame D).profile ∧
      Avoids
        (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D)
          (Fin.last (k + (m + 1))))
        (T.intervals D (Fin.last (k + (m + 1)))) ∧
      Continuous
        (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D)
          (Fin.last (k + (m + 1)))) ∧
      IsSurrounded (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D))
        (T.intervals D))
    (hzoom : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), (T.frame D).endSlope s.1 < 0 ∧
      G.shift D s.1 (Fin.last (k + (m + 1))) = (T.frame D).endValue s.1 ∧
      G.size D s.1 (Fin.last (k + (m + 1))) = inflectionRadius ((T.frame D).endSlope s.1) ^ 3)
    (hside : ∀ {L} (D : S.Data L) r,
      sideOf (StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D) r)
          (T.intervals D r) =
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (c' D) r))
    (hle : memberwiseSub (HasBirthFormNear (Fin.last (m + 1)) (IsPairClass g (m + 1)))
      (fun g' _ h ↦ h.restrict g') ≤ B)
    (haction : C.action = markTwistAction k (m + 1))
    (hread : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), ∃ a : ℝ,
      let z := (C.source D).label ⟨(C.point D s, s), C.point_mem D s⟩
      let e := fun x ↦ slopeLift (Fin.last (k + m) : Fin (k + (m + 1))) a *ᵥ x
      (∀ v, (pathStart (markProj π (Mark k (m + 1))) z).1 v = 0 ↔
        ∃ x, (F D).plane s.1 x = x ∧ euclidVectorL (k + (m + 1 + 1)) (e x) = v) ∧
      (∀ x x', (F D).plane s.1 x = x → (F D).plane s.1 x' = x' →
        weightedDot z.1.1.2.2.1 (e x) (e x') = x ⬝ᵥ (F D).product s.1 *ᵥ x') ∧
      (∀ b x, (F D).plane s.1 x = x → z.1.1.2.1 b ⬝ᵥ e x = ((F D).rows s.1 *ᵥ x) b) ∧
      z.1.1.2.2.2 = 0) :
    ∃ M : IntervalMove C.toGraphChoice.heldEnd,
      (∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D) ∧
      ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 1) D = meetEndIntervals hone (u D) (c' D) := by
  have hR₀ : ∀ (b : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + b →
      (r : ℕ) = k + (m + 1) + b - (m + 1 + 1) →
        ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) b = y r := by
    intro b r hb hr y
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 from fun e ↦ by simp [e] at hb)
    rw [topSlopeMatrix_mulVec_succ, ha₀, one_mulVec]
    refine congrArg y (Fin.ext ?_)
    simp at hr ⊢
    omega
  refine C.exists_meetWallsIn hone hs c' hF hR₀ hax hn hframe hR hRc hRcongr hRnat hBP hall hπ u G
    T g₀ f₀
    (fun D ↦ StraightFrame.startPoint (k := k) (n := m + 1) (Fin.last (k + m)) (T.frame D))
    hend htarget
    hg hC hside (fun D r ↦ ?_) (fun D t ↦ ?_) hle fun w D hJ t ↦ ?_
  · obtain ⟨⟨t₁, t₂, hμ⟩, hd, hm, hav, hco, hsur⟩ := hstart D
    exact (T.isStraightFrame D).sideOf_startPoint_ends hμ (fun s ↦ (hd s).1) (fun s ↦ (hd s).2) hm
      hav hco (hzoom D (ExtSimplex.vertex 0)).1 hsur r
  · obtain ⟨⟨t₁, t₂, hμ⟩, hd, hm, hav, hco, -⟩ := hstart D
    exact (T.isStraightFrame D).exists_zoomed_gap hμ (fun s ↦ (hd s).1) (fun s ↦ (hd s).2) hm
      hav hco (hzoom D t).1 _ _ _ (hzoom D t).2.1 (hzoom D t).2.2
  · obtain ⟨a, hsrc, hprod, hcov, hwt⟩ := hread D t
    exact (hF D).exists_hasMemberAxisData_endGraph_of_eq ⟨a₀, ha₀⟩ hax (C.isStraightFrame D)
      (hframe D) haction hJ (C.point D) (C.point_mem D) (C.isSource D) hsrc hprod hcov hwt

end TangleGeneral.Higher
