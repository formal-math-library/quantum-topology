import Canon.TangleGeneral.Higher.Proofs.Birth.StraightMem
import Canon.TangleGeneral.Higher.Proofs.Meets.TopBoundSet
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMarkMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightReach

/-!
# The straight move from the marks at the end stays in the part

After the move of marks to the end the covectors at the source points are the rows of the fields
and the products are theirs, grown along the axes.  So these make the axes close to the last
vectors of the framings, every second derivative is allowed for the frames of the fields, and
their graphs are in the part at the births and its new middle at all times where they are at the
time zero.  So they are a choice of frames in it, over the intervals, labels and points of the
moved graphs.

## Main definitions

* `TangleGeneral.Higher.IsTopMove.straightChoice`: **the choice of frames.**

## Main results

* `TangleGeneral.Higher.IsTopMove.exists_hasMemberAxisData_straightGraph`: the data along the axes
  at every time.
* `TangleGeneral.Higher.IsTopMove.straightGraph_mem`: **the straight move stays.**
-/

open CategoryTheory Opposite Matrix Set Function HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 2))}
  {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
  {ax : Fin (k + (n + 1))}

namespace IsTopMove

variable {ι : Type} [Fintype ι] {G : GraphChoice S ax}
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {T : TopMove S k n}
  (h : IsTopMove G g T) (hone : ∃ i, g i = 1)

/-- The frame of the fields at the end. -/
abbrev endFrame (g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (T : TopMove S k n)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) : StraightFrame k (n + 1) (n + 1) L.unop.len :=
  (T.endFields D).frame fun a ↦ topSlopeMatrix (g a)

/-- The labels with the marks at the end. -/
abbrev endSource {L : SimplexCategoryᵒᵖ} (D : S.Data L) :=
  changeValues (h.values hone (fun _ ↦ 1) D) (G.source (fun _ ↦ 1) D)

include h hone

/-- **The data along the axes at every time** of the graphs of the frames of the fields with the
marks at the end, which read the products of the fields. -/
theorem exists_hasMemberAxisData_straightGraph {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (hax : ax = Fin.last (k + n)) {w : Fin (L.unop.len + 1) → ℝ}
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ : IsPlanePlaced (endFrame g T D).centre (endFrame g T D).plane
      ((endFrame g T D).timedHeight ax w) J)
    (hplanes : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ (T.fields D).plane s.1 y = y)
    (s : ExtSimplex L.unop.len)
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1)))
        ((G.source (fun _ ↦ 1) D).label ⟨(G.point D s, s), G.point_mem _ D s⟩)).1 v = 0 ↔
      ∃ x, (T.fields D).plane s.1 x = x ∧
        euclidVectorL (k + (n + 2)) (slopeLift ax (T.slope D s) *ᵥ x) = v)
    (hread : ∀ x y, (T.fields D).plane s.1 x = x → (T.fields D).plane s.1 y = y →
      weightedDot (G.sourceMark D s).2.1 (slopeLift ax (T.slope D s) *ᵥ x)
        (slopeLift ax (T.slope D s) *ᵥ y) = x ⬝ᵥ (T.fields D).product s.1 *ᵥ y) :
    let ν := frameGraph ((h.isTopEndFields D).isTopFields hone (T.side D)).isStraightFrame_frame hJ
      (markTwistAction k (n + 1)) (h.endSource hone D) (G.point D) (G.point_mem _ D)
      (G.isSource_changeValues D _ hplanes)
    ∃ dom φ F sh, IsBirthChart (l := 0) (Fin.last (n + 1)) (memberOverPoint ν.M s) dom φ F sh ∧
      HasMemberAxisData (Fin.last (n + 1)) (IsPairClass g (n + 1)) (simplexMembers ν s)
        dom φ F := by
  intro ν
  have hE := h.isTopEndFields D
  have hT := hE.isTopFields hone (T.side D)
  obtain ⟨hinj, hmem, haxis, -⟩ :=
    hE.topEndVelocity_spec hone (T.side D) s.1 (T.slope D s) (h.weights D s)
  obtain ⟨a₀, ha₀⟩ := id hone
  have hR₀ : ∀ (b : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + b →
      (r : ℕ) = k + (n + 1) + b - (n + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) b = y r := by
    intro b r hb hr y
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 from fun e ↦ by simp [e] at hb)
    rw [topSlopeMatrix_mulVec_succ, ha₀, one_mulVec]
    refine congrArg y (Fin.ext ?_)
    simp at hr ⊢
    omega
  have hval : ((h.endSource hone D).label ⟨(G.point D s, s), G.point_mem _ D s⟩).1.1.2 =
      topEndMark (T.velocity D s) ((T.endFields D).rows s.1) (G.sourceMark D s) :=
    h.values_one hone D s _
  refine hT.isStraightFrame_frame.exists_hasMemberAxisData_frameGraph (p := Fin.last (n + 1))
    (g := g) (ℓ := fun u ↦ (T.endFields D).readRows u.1) (t := fun _ ↦ 0) hT.isStraightFrame_frame
    (by simp) n.succ_pos (by simp [hax]; omega) a₀ (hT.readSlopes_lift hR₀ s) one_pos rfl rfl rfl
    (by rw [one_smul]) hJ (ρ := h.endSource hone D) (G.point D) (G.point_mem _ D)
    (G.isSource_changeValues D _ hplanes) (a := T.slope D s) hsrc (fun x y hx hy ↦ ?_)
    (fun b x hx ↦ ?_) ?_ (fun Y _ c _ ↦ ?_)
  · rw [hval]
    refine (hT.weightedDot_topEndMark hinj hmem hax
      (topEndVelocity_eq_slopeLift _ _ _ _ _ hax _) haxis (fun x y hx hy ↦ ?_) rfl
      (hT.exists_framing_eq s hx) (hT.exists_framing_eq s hy)).trans
        (orthoRead_dotProduct (hT.posDef s.1) x y).symm
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hy
    exact hread _ _ (hT.plane_framing s z) (hT.plane_framing s z')
  · rw [hval]
    refine (horizontalIncl_dotProduct _ _).trans ?_
    rw [slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl, horizontal_lastUnit,
      smul_zero, add_zero]
    exact (congrFun (hT.readRows_mulVec_orthoRead s.1 x) b).symm
  · rw [hval]
    exact h.weights D s
  · refine hT.mem_boundSet_frame hone hax (fun b ↦ ?_) rfl fun _ ↦ ?_
    · have e := rowProjection_mulVec_transpose (hT.isUnit_det s.1) (Pi.single b 1)
      rwa [mulVec_single_one] at e
    · rw [hax]
      exact isAxisClose_liftProduct ⟨_, hE.posDef s.1⟩ (hE.axis_unit s.1)
        (hT.framing_last_axis_pos hone)

section Keep

variable {B : Sub (markedTangles π (Mark k (n + 1)))}
  {P : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (n + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (n + 1)
    (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1))).IsCentreCondition P}
  (hstep : IsCentredStep (newMarking π (filtrationCondition k (n + 1)
      (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)))
    (oneNewSub π (middleCondition k (n + 1) (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + 1)) hP))
include hstep

/-- **The straight move from the marks at the end stays** in the part at the births and its new
middle, where the moved graphs are in it and the profiles at both ends are straight folds with the
critical values in one gap, with the axes over the folds in the boxes. -/
theorem straightGraph_mem {L : SimplexCategoryᵒᵖ} (D : S.Data L)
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
    {w : Fin (L.unop.len + 1) → ℝ}
    (hJ : IsPlanePlaced (endFrame g T D).centre (endFrame g T D).plane
      ((endFrame g T D).timedHeight ax w) (G.intervals (fun _ ↦ 1) D))
    (hJ₀ : IsPlanePlaced (endFrame g T D).centre (endFrame g T D).plane
      ((endFrame g T D).timedHeight ax fun _ ↦ 0) (G.intervals (fun _ ↦ 1) D))
    {t t' : C(ExtSimplex L.unop.len, ℝ)} {g₁ g₂ : ExtSimplex L.unop.len → ℝ}
    (hμ : IsStraightFold (lastTwoIntervals (G.intervals (fun _ ↦ 1) D))
      (fun z ↦ (T.fields D).profile (z.1, z.2.1)) t t')
    (hν : IsStraightFold (lastTwoIntervals (G.intervals (fun _ ↦ 1) D))
      (fun z ↦ (T.fields D).model (z.1, z.2.1)) t t')
    (hgap : ∀ u j, (lastTwoIntervals (G.intervals (fun _ ↦ 1) D)).hi 1 j u ≤ g₁ u ∨
      g₂ u ≤ (lastTwoIntervals (G.intervals (fun _ ↦ 1) D)).lo 1 j u)
    (hwin : ∀ u, (lastTwoIntervals (G.intervals (fun _ ↦ 1) D)).lo 1 0 u ≤ g₁ u ∧
      g₂ u ≤ (lastTwoIntervals (G.intervals (fun _ ↦ 1) D)).hi 1 (Fin.last _) u)
    (hv : ∀ u : ExtSimplex L.unop.len, ∀ Y,
      deriv (fun x ↦ (T.fields D).profile (x, u.1)) Y = 0 →
      (T.fields D).profile (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hv' : ∀ u : ExtSimplex L.unop.len, ∀ Y,
      deriv (fun x ↦ (T.fields D).model (x, u.1)) Y = 0 →
      (T.fields D).model (Y, u.1) ∈ Ioo (g₁ u) (g₂ u))
    (hmodel : ∀ u : ExtSimplex L.unop.len, ∃ Y, deriv (fun x ↦ (T.fields D).model (x, u.1)) Y < 0)
    (hin : ∀ u : ExtSimplex L.unop.len, ∀ Y ∈ spanFold
        (lastTwoIntervals (G.intervals (fun _ ↦ 1) D))
        (fun z ↦ (endFrame g T D).profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) u,
      ((endFrame g T D).axisPoint ax (StraightFrame.moveTime w u.1) Y u.1, u) ∈
        boxFamily (G.intervals (fun _ ↦ 1) D)) :
    frameGraph ((h.isTopEndFields D).isTopFields hone (T.side D)).isStraightFrame_frame hJ
      (markTwistAction k (n + 1)) (h.endSource hone D) (G.point D) (G.point_mem _ D)
      (G.isSource_changeValues D _ hplanes) ∈
      (birthPart π (Fin.last (n + 1)) (IsPairClass g (n + 1)) B IsStarMember d ⊓
        newPart hstep.mem_of_simplicial d :
        ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex).obj L := by
  have hT := (h.isTopEndFields D).isTopFields hone (T.side D)
  obtain ⟨a₀, ha₀⟩ := id hone
  have hR₀ : ∀ (b : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + b →
      (r : ℕ) = k + (n + 1) + b - (n + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) b = y r := by
    intro b r hb hr y
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 from fun e ↦ by simp [e] at hb)
    rw [topSlopeMatrix_mulVec_succ, ha₀, one_mulVec]
    refine congrArg y (Fin.ext ?_)
    simp at hr ⊢
    omega
  refine hT.isStraightFrame_frame.frameGraph_mem_inf_newPart hstep hBP hB hall hπ n.succ_pos
    (by simp) (by simp [hax]; omega) a₀ (hT.readSlopes_lift hR₀) hJ hJ₀ (ρ := h.endSource hone D)
    (G.point D) (G.point_mem _ D) (G.isSource_changeValues D _ hplanes) ?_ hμ hν hgap hwin hv hv'
    hmodel hin
    fun u ↦ h.exists_hasMemberAxisData_straightGraph hone D hax hJ hplanes u (hsrc u) (hread u)
  exact mem_of_eq_of_mem (G.valuedGraph_eq_topFrameGraph (h.values hone) (fun _ ↦ 1) D haction
    hshare hT hcentre hplanes hheight hJ₀).symm hzero

end Keep

/-- **The choice of frames of the fields at the end**, over the intervals, the labels with the
marks at the end and the points of the moved graphs. -/
def straightChoice
    (hplanes : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len) y,
      G.plane (fun _ ↦ 1) D s.1 y = y ↔ (T.fields D).plane s.1 y = y)
    (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      IsPlanePlaced (endFrame g T D).centre (endFrame g T D).plane
        ((endFrame g T D).timedHeight ax w) (G.intervals (fun _ ↦ 1) D))
    (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
      frameGraph ((h.isTopEndFields D).isTopFields hone (T.side D)).isStraightFrame_frame
        (hplaced w D) (markTwistAction k (n + 1)) (h.endSource hone D) (G.point D)
        (G.point_mem _ D) (G.isSource_changeValues D _ (hplanes D)) ∈ Z.obj L)
    (hfix : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ s : ExtSimplex L.unop.len, (endFrame g T D).fixed s.1 = (endFrame g T D').fixed s.1)
    (hfixnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      (endFrame g T (S.comap φ D)).fixed s.1 =
        (endFrame g T D).fixed (ExtSimplex.map φ.unop.toOrderHom s).1) :
    FrameChoice S ax fun D ↦ (T.endFields D).readSlopes fun a ↦ topSlopeMatrix (g a) where
  frame D := endFrame g T D
  intervals := G.intervals fun _ ↦ 1
  source D := h.endSource hone D
  point := G.point
  point_mem D := G.point_mem (fun _ ↦ 1) D
  isStraightFrame D := ((h.isTopEndFields D).isTopFields hone (T.side D)).isStraightFrame_frame
  action := markTwistAction k (n + 1)
  isSource D := G.isSource_changeValues D _ (hplanes D)
  placed := hplaced
  mem := hmem
  congr e := by
    obtain ⟨hI, hρ, hp⟩ := G.congr (fun _ ↦ 1) e
    exact ⟨hI, by rw [endSource, endSource, hρ, h.values_congr hone _ e],
      fun s ↦ ⟨(hp s).1, hfix e s⟩⟩
  natural φ D := by
    obtain ⟨hI, hρ, hp⟩ := G.natural φ (fun _ ↦ 1) D
    refine ⟨hI, ?_, fun s ↦ ⟨(hp s).1, hfixnat φ D s⟩⟩
    simp only [Function.comp_def] at hρ
    rw [endSource, hρ]
    exact changeValues_spatial _ _ _ _ fun s v ↦ h.values_natural hone φ (fun _ ↦ 1) D s v

end IsTopMove

end TangleGeneral.Higher

end
