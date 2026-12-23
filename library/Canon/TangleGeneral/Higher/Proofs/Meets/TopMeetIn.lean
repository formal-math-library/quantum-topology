import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndCorners
import Canon.TangleGeneral.Higher.Proofs.Meets.TopWallsIn

/-!
# Walls in to the starts of a meet at the top axis

Straight moves of fields at the top axis which end at the framings and models of the chosen maps,
over zoomed walls out with numbers above what this asks and a gap of the zoomed intervals of the
last time, move their intervals in to those of the starts before the factors of the squeeze, in
the new part at the births.

## Main results

* `TangleGeneral.Higher.FrameChoice.exists_meetWallsIn`: **walls in to the starts of a meet.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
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

variable {k m : ℕ} {ι κ : Type} [Fintype κ] [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {Q : CobordismGeneral.CriticalData (m + 1 + 1) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1)
    (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k (m + 1)
      (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 1)) hP))
  {S : SimplexData ((birthPart π (Fin.last (m + 1)) Q B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex) : SSet)}
  (c' : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)))) {a₀ : κ}
  {R₀ : κ → Matrix (Fin (m + 2)) (Fin (k + (m + 1))) ℝ}
  {F : ∀ {L}, S.Data L → TopFields k (m + 1) m L.unop.len}
  (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (F D))
  (hR₀ : ∀ (a : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
    (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  (C : FrameChoice S (Fin.last (k + m) : Fin (k + (m + 1)))
    fun D ↦ (F D).readSlopes R₀)
  (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1)) (hn : 0 < m + 1)
  (hframe : ∀ {L} (D : S.Data L), C.frame D = (F D).frame R₀)
  (hR : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (m + 1 + 1))
    (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
      (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) →
        ∀ x, ((F D).readSlopes R₀ t.1 a₀ *ᵥ x) a = (C.frame D).lift t.1 x r)
  (hRc : ∀ {L} (D : S.Data L) a b,
    Continuous fun t : ExtSimplex L.unop.len ↦ (F D).readSlopes R₀ t.1 a₀ a b)
  (hRcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ t : ExtSimplex L.unop.len, (F D).readSlopes R₀ t.1 a₀ = (F D').readSlopes R₀ t.1 a₀)
  (hRnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (t : ExtSimplex L'.unop.len),
    (F (S.comap φ D)).readSlopes R₀ t.1 a₀ =
      (F D).readSlopes R₀ (ExtSimplex.map φ.unop.toOrderHom t).1 a₀)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1)
    (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 1 + 1))
  (u : ∀ {L}, S.Data L → (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L)
  (G : InTargets (n := m + 1) S d)
  {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (m + 1 + 1)) (Fin (k + (m + 1))) ℝ}
  (T : StraightStarts S d a₀ R') (g₀ f₀ : NaturalFunction (birthPart π (Fin.last (m + 1)) Q B
    IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex))
  (c : ∀ {L}, S.Data L → Fin (k + (m + 1 + 1)) → ExtSimplex L.unop.len → ℝ)

include hF hR₀ hframe hBP hall hπ in
/-- **Walls in to the starts of a meet at the top axis**, in the new part at the births, when the
straight moves end at the framings of the chosen maps without centre with their cubics as models,
the targets are their intervals with four times their entries on the axis within the width, the
zoomed walls out have radius above that for the cubics and a gap around their critical values, and
a chart at each parameter has the data. -/
theorem FrameChoice.exists_meetWallsIn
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
      (C.saddlePath_natural hs hn hax hR hRc hRnat) f₀ hn rfl hax D (c D))
    (hside : ∀ {L} (D : S.Data L) r, sideOf (c D r) (T.intervals D r) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (c' D) r))
    (hends : ∀ {L} (D : S.Data L) r, sideOf (c D r) (T.intervals D r) 0 = false ∧
      sideOf (c D r) (T.intervals D r) (Fin.last _) = true)
    (hgap : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len), ∃ g₁ g₂ : ℝ,
      let J := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + (m + 1)))
      (g₁ < -1 ∧ 1 < g₂) ∧ (J.a 0 t ≤ g₁ ∧ g₂ ≤ J.b (Fin.last _) t) ∧
        ∀ j, (sideOf (c D (Fin.last (k + (m + 1)))) (T.intervals D (Fin.last (k + (m + 1)))) j =
            true → g₂ ≤ J.a j t) ∧
          (sideOf (c D (Fin.last (k + (m + 1)))) (T.intervals D (Fin.last (k + (m + 1)))) j =
            false → J.b j t ≤ g₁))
    (hle : memberwiseSub (HasBirthFormNear (Fin.last (m + 1)) Q) (fun g' _ h ↦ h.restrict g') ≤ B)
    (hdata : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) hJ t,
      let Γ := frameGraph (C.isStraightFrame D) (ax := (Fin.last (k + m) : Fin (k + (m + 1))))
        (w := fun _ ↦ 1) (J := inIntervals (Fin.last (m + 1)) (C.intervals D) (G.target D) w) hJ
        C.action (C.source D) (C.point D) (C.point_mem D) (C.isSource D)
      ∃ dom φ G' sh, IsBirthChart (l := 0) (Fin.last (m + 1)) (memberOverPoint Γ.M t) dom φ G' sh ∧
        HasMemberAxisData (Fin.last (m + 1)) Q (simplexMembers Γ t) dom φ G') :
    ∃ M : IntervalMove C.toGraphChoice.heldEnd,
      (∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D) ∧
      ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 1) D = meetEndIntervals hone (u D) (c' D) := by
  choose g₁ g₂ hgap' using fun {L} (D : S.Data L) t ↦ hgap D t
  have key : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len)
      (G' : StraightFrame k (m + 1) (m + 1) _)
      (hG : IsStraightFrame ((F D).readSlopes R₀) G') hR', G' = (F D).frame R₀ →
      ∀ lo hi : ∀ i, Fin ((d.unop i).len + 1) → ℝ,
        (hG.saddlePath hax hn hR' (hRc D)).member (t, 1) lo hi =
          ((hF D).isStraightFrame_frame.saddlePath hax hn ((hF D).readSlopes_lift hR₀)
            (hRc D)).member (t, 1) lo hi := by
    rintro L D t _ hG hR' rfl lo hi
    rfl
  refine (C.exists_cubicWallsIn hs hn hax hR hRc hRcongr hRnat hBP hall hπ rfl G T
    g₀ f₀ c hg hC
    (fun {L} D t ↦ axisEntry (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint (u D) t).1)))
    g₁ g₂ (fun D t Y ↦ ?_)
    (fun D t ↦ ⟨(exists_isRowPositive_meetMap hone
      (smoothPoint (u D) t).2).choose_spec.axisEntry_pos, (hend D t).2.2.2, (hgap' D t).1.1,
      (hgap' D t).1.2⟩)
    (fun D t ↦ (hgap' D t).2) (fun D t ↦ ?_) hends hle hdata).imp
    fun M h ↦ ⟨h.1, fun D ↦ (h.2 D).trans (htarget D)⟩
  · rw [hframe]
    exact (hend D t).2.2.1 Y
  · obtain ⟨hc, ⟨b, hb⟩, hm, hw⟩ := hend D t
    obtain ⟨hwall, hfold⟩ := (hF D).isWalled_meetEndIntervals (hone := hone) (z := u D)
      (c := c' D) hR₀ hn hax (hRc D) b hc hb hm
      (side := fun r ↦ sideOf (c D r) (T.intervals D r)) (hside D)
    rw [htarget D]
    dsimp only
    rw [key D t _ (C.isStraightFrame D) (hR D) (hframe D)]
    exact ⟨_, hwall, hfold, neg_le_neg hw, hw⟩

end TangleGeneral.Higher
