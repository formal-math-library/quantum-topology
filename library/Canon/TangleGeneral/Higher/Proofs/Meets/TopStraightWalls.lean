import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsMem
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WalledStraight
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.TopTailNumbers

/-!
# The straight move from the marks at the end between walls

Where the members of the frames of the fields at the end are between walls at all times, with the
conditions on their profiles and intervals on both sides, the graphs are placed, both profiles are
straight folds with critical values in one gap and the axis over their spans is in the boxes.  So
the straight move from the marks at the end stays in the part at the births and its new middle
where it starts in it and the cubics at the end descend somewhere, as those of the fields over
parameters of a meet do.

## Main results

* `TangleGeneral.Higher.IsTopMove.isPlanePlaced_straight_of_walled`: the graphs are placed.
* `TangleGeneral.Higher.IsTopMove.straightGraph_mem_of_walled`: **the straight move stays.**
* `TangleGeneral.Higher.InTargets.isEndWalled_topWalls`: **the chosen walls serve it.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold pairProfile)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))} {ι : Type} [Fintype ι] {G : GraphChoice S ax}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {T : TopMove S k n}

namespace IsTopMove

/-- The members of the frame of the fields at the end are between walls with intervals on both
sides at all times. -/
def IsEndWalled (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (T : TopMove S k n)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (ax : Fin (k + (n + 1)))
    (J : ∀ a, IntSimplex (d.unop a).len L.unop.len) : Prop :=
  ∃ (a₀ : ι) (h : IsStraightFrame ((T.endFields D).readSlopes fun a ↦ topSlopeMatrix (g a))
      (endFrame g T D)) (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hR : ∀ (s : ExtSimplex L.unop.len) (a : Fin (n + 1 + 1)) (r : Fin (k + (n + 1))),
      n + 1 + 1 ≤ n + 1 + a → (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) →
        ∀ x, ((T.endFields D).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ *ᵥ x) a =
          (endFrame g T D).lift s.1 x r)
    (hRc : ∀ a b, Continuous fun s : ExtSimplex L.unop.len ↦
      (T.endFields D).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ a b)
    (side : ∀ a, Fin ((d.unop a).len + 1) → Bool),
    (∀ a, side a 0 = false ∧ side a (Fin.last _) = true) ∧
      ∀ (s : ExtSimplex L.unop.len) (τ : I),
        let M := (h.saddlePath hax n.succ_pos hR hRc).member (s, τ) (fun a b ↦ (J a).a b s)
          fun a b ↦ (J a).b b s
        IsWalledFold side M ∧ ∃ B, IsWalled (Fin.last (n + 1)) side B M

/-- **Between walls at all times the graphs are placed.** -/
theorem isPlanePlaced_straight_of_walled {L : SimplexCategoryᵒᵖ} {D : S.Data L}
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} (hw : IsEndWalled g T D ax J)
    (w : Fin (L.unop.len + 1) → ℝ) :
    IsPlanePlaced (endFrame g T D).centre (endFrame g T D).plane
      ((endFrame g T D).timedHeight ax w) J := by
  obtain ⟨a₀, h, hax, hR, hRc, side, -, hw⟩ := hw
  refine h.isPlanePlaced_of_walled (p := Fin.last (n + 1)) hax n.succ_pos hR hRc w _
    fun s τ _ ↦ ?_
  obtain ⟨hF, B, hB⟩ := hw s τ
  exact ⟨side, B, hB, hF⟩

variable (h : IsTopMove G g T) (hone : ∃ i, g i = 1)
  {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
include h hone hstep

/-- **The straight move from the marks at the end stays** in the part at the births and its new
middle, where the moved graphs are in it and its members are between walls at all times. -/
theorem straightGraph_mem_of_walled {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (haction : G.action = markTwistAction k (n + 1)) (hshare : G.share (fun _ ↦ 1) D = 0)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 2))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (n + 1))).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub
      (filtrationCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 2)) π)
    (hB : memberwiseSub (HasBirthFormNear (Fin.last (n + 1)) (IsPairClass g (n + 1)))
      (fun g _ h ↦ h.restrict g) ≤ B)
    (hzero : G.valuedGraph (h.values hone) (fun _ ↦ 1) D ∈
      (birthPart π (Fin.last (n + 1)) (IsPairClass g (n + 1)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d).obj L)
    (hax : ax = Fin.last (k + n))
    (hcentre : ∀ s : ExtSimplex L.unop.len,
      G.centre (fun _ ↦ 1) D s.1 = (T.fields D).centre s.1)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ (T.fields D).plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z,
      y - (T.fields D).centre s.1 = (T.endFields D).framing s.1 *ᵥ z →
      G.height (fun _ ↦ 1) D (y, s.1) = (T.fields D).profile (y ax, s.1) + 1 / 2 *
        (((T.endFields D).framing s.1 *ᵥ z) ⬝ᵥ
          (T.fields D).hessian s.1 *ᵥ ((T.endFields D).framing s.1 *ᵥ z)))
    (hsrc : ∀ (s : ExtSimplex L.unop.len) v,
      (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v)
    (hread : ∀ (s : ExtSimplex L.unop.len) x y, (T.fields D).plane s.1 x = x →
      (T.fields D).plane s.1 y = y →
      weightedDot (G.sourceMark D s).2.1 (slopeLift ax (T.slope D s) *ᵥ x)
        (slopeLift ax (T.slope D s) *ᵥ y) = x ⬝ᵥ (T.fields D).product s.1 *ᵥ y)
    (hmodel : ∀ u : ExtSimplex L.unop.len, ∃ Y, deriv (fun x ↦ (T.fields D).model (x, u.1)) Y < 0)
    (hw : IsEndWalled g T D ax (G.intervals (fun _ ↦ 1) D)) (w : Fin (L.unop.len + 1) → ℝ) :
    frameGraph ((h.isTopEndFields D).isTopFields hone (T.side D)).isStraightFrame_frame
      (isPlanePlaced_straight_of_walled hw w) (markTwistAction k (n + 1)) (h.endSource hone D)
      (G.point D) (G.point_mem _ D) (G.isSource_changeValues D _ hplanes) ∈
      (birthPart π (Fin.last (n + 1)) (IsPairClass g (n + 1)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
        ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L := by
  have hJ := isPlanePlaced_straight_of_walled hw w
  have hJ₀ := isPlanePlaced_straight_of_walled hw fun _ ↦ 0
  obtain ⟨a₀, hF, hax', hR, hRc, side, hends, hside⟩ := hw
  obtain ⟨t, t', g₁, g₂, hμ, hν, hgap, hwin, hv, hv'⟩ :=
    hF.exists_isStraightFold_of_walled hax' n.succ_pos hR hRc hends fun s τ ↦ (hside s τ).1
  refine h.straightGraph_mem hone hstep D haction hshare hπ hBP hall hB hzero hax hcentre hplanes
    hheight hsrc hread hJ hJ₀ hμ hν hgap hwin hv hv' hmodel fun u Y hY ↦ ?_
  have hτ : StraightFrame.moveTime w u.1 ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨e₁, e₂⟩ := acrossScale_mem w u.1
    exact ⟨sub_nonneg.2 e₂, sub_le_self _ e₁⟩
  obtain ⟨-, B', hB'⟩ := hside u ⟨_, hτ⟩
  exact hF.axisPoint_mem_of_walled hax' n.succ_pos hR hRc hends hB' hY

end IsTopMove

namespace InTargets

variable (W : InTargets (n := n + 1) S d) {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  (T₀ : StraightStarts S d a₀ R)
  (hF : ∀ {L} (D : S.Data L), IsTopFields (fun a ↦ topSlopeMatrix (g a)) (T.endFields D))
  (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) a = y r)
  (hax : (ax : ℕ) + 1 = k + (n + 1))
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len,
      (IsTopMove.endFrame g T D).fixed s.1 = (IsTopMove.endFrame g T D').fixed s.1 ∧
      (T.endFields D).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ =
        (T.endFields D').readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀)
  (hnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    (IsTopMove.endFrame g T (S.comap φ D)).fixed s.1 =
        (IsTopMove.endFrame g T D).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      (T.endFields (S.comap φ D)).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ =
        (T.endFields D).readSlopes (fun a ↦ topSlopeMatrix (g a))
          (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)
  (e f : NaturalFunction (Z : SSet))

/-- **The chosen walls serve the straight move from the marks at the end**: over them its members
are between walls at all times, for standard cubics within the width, straight starts and zooms to
their inflections by the cubes of their radii. -/
theorem isEndWalled_topWalls {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (a b : ExtSimplex L.unop.len → ℝ)
    (hscale : ∀ t, 0 < a t ∧ 0 < b t ∧ 4 * a t ≤ W.width.value (S.toSimplex D) t ∧
      4 * b t ≤ W.width.value (S.toSimplex D) t)
    (hprofile : ∀ (t : ExtSimplex L.unop.len) Y,
      (T.fields D).profile (Y, t.1) = pairProfile 0 (Y / a t))
    (hmodel : ∀ (t : ExtSimplex L.unop.len) Y,
      (T.fields D).model (Y, t.1) = pairProfile 0 (Y / b t))
    (hg : ∀ t, (W.foldReach T₀).value (S.toSimplex D) t ≤ e.value (S.toSimplex D) t)
    (hstart : (∃ t₁ t₂, IsStraightFold (lastTwoIntervals (T₀.intervals D))
        (fun z ↦ (T₀.frame D).profile (z.1, z.2.1)) t₁ t₂) ∧
      (∀ s : ExtSimplex L.unop.len,
        let μ := fun x ↦ (T₀.frame D).profile (x, s.1)
        let o := (T₀.frame D).centre s.1 ax
        (IsInflectedProfile μ o ∧ deriv μ o ≤ 0) ∧
        o ∈ Ioo ((T₀.intervals D (axisDir k (n + 1))).a 0 s)
          ((T₀.intervals D (axisDir k (n + 1))).b (Fin.last _) s)) ∧
      (T₀.frame D).model = modelProfile (T₀.frame D).profile ∧
      Avoids
        (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D) (Fin.last (k + (n + 1))))
        (T₀.intervals D (Fin.last (k + (n + 1)))) ∧
      Continuous
        (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D)
          (Fin.last (k + (n + 1)))) ∧
      IsSurrounded (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D))
        (T₀.intervals D))
    (hzoom : ∀ s : ExtSimplex L.unop.len, (T₀.frame D).endSlope s.1 < 0 ∧
      W.shift D s.1 (Fin.last (k + (n + 1))) = (T₀.frame D).endValue s.1 ∧
      W.size D s.1 (Fin.last (k + (n + 1))) = inflectionRadius ((T₀.frame D).endSlope s.1) ^ 3) :
    IsTopMove.IsEndWalled g T D ax (W.topWalls T₀ hF hR₀ hax hcongr hnat e f D) := by
  obtain ⟨⟨t₁, t₂, hμ⟩, hd, hm, hav, hco, hsur⟩ := hstart
  refine ⟨a₀, (hF D).isStraightFrame_frame, hax, (hF D).readSlopes_lift hR₀,
    (hF D).continuous_readSlopes,
    fun r ↦ sideOf (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D) r)
      (T₀.intervals D r),
    (T₀.isStraightFrame D).sideOf_startPoint_ends hμ (fun s ↦ (hd s).1) (fun s ↦ (hd s).2) hm hav
      hco (hzoom (ExtSimplex.vertex 0)).1 hsur, fun t τ ↦ ?_⟩
  have hfold := W.isWalledFold_zoomedOut_cubics T₀ e ax
    (fun D ↦ (hF D).saddlePath hR₀ hax) (fun D ↦ (hF D).isSaddle_saddlePath hR₀ hax)
    (fun {_ _ D'} h ↦ (hF D').saddlePath_comap hR₀ hax (hF _) (ContinuousMap.id _) (hcongr h))
    (fun φ D ↦ (hF D).saddlePath_comap hR₀ hax (hF _) (simplexParameter φ) (hnat φ D))
    f (Nat.succ_pos n) rfl hax D
    (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D))
    (hF D).isStraightFrame_frame ((hF D).readSlopes_lift hR₀) (hF D).continuous_readSlopes rfl t
    (hscale t).1 (hscale t).2.1 (hscale t).2.2 (hprofile t) (hmodel t) (hg t)
    ((T₀.isStraightFrame D).exists_zoomed_gap hμ (fun s ↦ (hd s).1) (fun s ↦ (hd s).2) hm hav hco
      (hzoom t).1 _ _ _ (hzoom t).2.1 (hzoom t).2.2) τ
  exact ⟨hfold, W.exists_isWalled_zoomedOut T₀ e ax (fun D ↦ (hF D).saddlePath hR₀ hax)
    (fun D ↦ (hF D).isSaddle_saddlePath hR₀ hax)
    (fun {_ _ D'} h ↦ (hF D').saddlePath_comap hR₀ hax (hF _) (ContinuousMap.id _) (hcongr h))
    (fun φ D ↦ (hF D).saddlePath_comap hR₀ hax (hF _) (simplexParameter φ) (hnat φ D))
    f (Nat.succ_pos n) rfl hax D
    (StraightFrame.startPoint (k := k) (n := n + 1) ax (T₀.frame D)) t τ⟩

end InTargets

end TangleGeneral.Higher

end
