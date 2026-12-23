import Canon.TangleGeneral.Higher.Proofs.Meets.LegWallNumbers
import Canon.TangleGeneral.Higher.Proofs.Meets.TopLegWallsFront
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetMove
import Canon.TangleGeneral.Higher.Proofs.Meets.TopMeetTargets
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStraightWalls

/-!
# The one choice of numbers of the front at the top axis

The frames, the points and the numbers of the zoom of the chosen frames do not depend on their
walls.  So targets of walls in are built from the choice over the bound of the ends, and the numbers
of the walls are what these targets ask for the straight move of fields at the end.  Over these
walls the intervals of the zoomed graphs at the time one are the chosen walls of this move.

## Main definitions

* `TangleGeneral.Higher.InTargets.topRadiusBound`, `topNumberBound`: **what the numbers exceed.**
* `TangleGeneral.Higher.topEndBoundChoice`: **the chosen frames over the bound of the ends.**
* `TangleGeneral.Higher.topFrontZoom`: their normalising zoom.
* `TangleGeneral.Higher.topFrontTargets`: **the targets.**

## Main results

* `TangleGeneral.Higher.InTargets.endReach_le_topRadiusBound`: the radius is beyond the ends.
* `TangleGeneral.Higher.intervals_weightedZoom_topWallsChoice`: the zoom does not see the walls.
* `TangleGeneral.Higher.zoomIntervals_topWallsChoice`: **the zoomed walls are those of the move.**
* `TangleGeneral.Higher.topChoiceStarts_spec`: the starts, their zooms and their radius.
* `TangleGeneral.Higher.topFrontTargets_spec`: the intervals and the width of the targets.
* `TangleGeneral.Higher.FrameChoice.topMeetMove_eq_of_frame`, `InTargets.topWalls_congr`: so the
  move of the marks to the end and its walls may be taken at the choice over the bound of the ends.
* `TangleGeneral.Higher.intervals_topFront`: **the zoomed front is over the chosen walls.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (IsStraightFold pairProfile)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace InTargets

variable {k n : ℕ} {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {S : SimplexData X} (G : InTargets (n := n + 1) S d) {κ : Type} [Fintype κ] {a₀ : κ}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  (T₀ : StraightStarts (SimplexData.self X) d a₀ R) (g : NaturalFunction X)

/-- **What the radius of the walls exceeds**: the radius of the tail and the reach of the
targets. -/
abbrev topRadiusBound : NaturalFunction X :=
  G.radiusBound (G.tailRadius T₀ g)

/-- It is beyond the ends of the starts. -/
theorem endReach_le_topRadiusBound {L : SimplexCategoryᵒᵖ} (z : X.obj L)
    (s : ExtSimplex L.unop.len) :
    (T₀.frame z).endReach (T₀.intervals z) s ≤ (G.topRadiusBound T₀ g).value z s :=
  (G.tailRadius_spec T₀ g z s).2.1

variable {R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {F : ∀ {L}, S.Data L → TopFields k (n + 1) n L.unop.len}
  (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (F D))
  (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
    (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  {ax : Fin (k + (n + 1))} (hax : (ax : ℕ) + 1 = k + (n + 1))
  (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len, ((F D).frame R₀).fixed s.1 = ((F D').frame R₀).fixed s.1 ∧
      (F D).readSlopes R₀ s.1 a₀ = (F D').readSlopes R₀ s.1 a₀)
  (hnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
    ((F (S.comap φ D)).frame R₀).fixed s.1 =
        ((F D).frame R₀).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      (F (S.comap φ D)).readSlopes R₀ s.1 a₀ =
        (F D).readSlopes R₀ (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)
  (f : NaturalFunction X)

/-- **What the number of the walls exceeds**, through the zoom for the straight move of the fields
at the end, with a given function. -/
abbrev topNumberBound : NaturalFunction X :=
  G.numberBound (T₀.onData S) (G.tailRadius T₀ g) ax (fun D ↦ (hF D).saddlePath hR₀ hax)
    (fun D ↦ (hF D).isSaddle_saddlePath hR₀ hax)
    (fun {_ _ D'} e ↦ (hF D').saddlePath_comap hR₀ hax (hF _) (ContinuousMap.id _) (hcongr e))
    (fun φ D ↦ (hF D).saddlePath_comap hR₀ hax (hF _) (simplexParameter φ) (hnat φ D)) f

end InTargets

namespace InTargets

variable {k n : ℕ} {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {S : SimplexData X} (G : InTargets (n := n + 1) S d) {κ : Type} [Fintype κ] {a₀ : κ}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
  (T : StraightStarts S d a₀ R) {R₀ : κ → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {F F' : ∀ {L}, S.Data L → TopFields k (n + 1) n L.unop.len}

/-- **The walls of fields which agree are the same.** -/
theorem topWalls_congr (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (F D))
    (hF' : ∀ {L} (D : S.Data L), IsTopFields R₀ (F' D))
    (hR₀ : ∀ (a : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + a →
      (r : ℕ) = k + (n + 1) + a - (n + 1 + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
    {ax : Fin (k + (n + 1))} (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ s : ExtSimplex L.unop.len, ((F D).frame R₀).fixed s.1 = ((F D').frame R₀).fixed s.1 ∧
        (F D).readSlopes R₀ s.1 a₀ = (F D').readSlopes R₀ s.1 a₀)
    (hcongr' : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
      ∀ s : ExtSimplex L.unop.len, ((F' D).frame R₀).fixed s.1 = ((F' D').frame R₀).fixed s.1 ∧
        (F' D).readSlopes R₀ s.1 a₀ = (F' D').readSlopes R₀ s.1 a₀)
    (hnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ((F (S.comap φ D)).frame R₀).fixed s.1 =
          ((F D).frame R₀).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
        (F (S.comap φ D)).readSlopes R₀ s.1 a₀ =
          (F D).readSlopes R₀ (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)
    (hnat' : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      ((F' (S.comap φ D)).frame R₀).fixed s.1 =
          ((F' D).frame R₀).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
        (F' (S.comap φ D)).readSlopes R₀ s.1 a₀ =
          (F' D).readSlopes R₀ (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)
    (g f : NaturalFunction X) (e : ∀ {L} (D : S.Data L), F D = F' D) {L : SimplexCategoryᵒᵖ}
    (D : S.Data L) :
    G.topWalls T hF hR₀ hax hcongr hnat g f D = G.topWalls T hF' hR₀ hax hcongr' hnat' g f D := by
  obtain rfl : (@F) = @F' := funext fun L ↦ funext fun D ↦ e D
  rfl
end InTargets

/-- Choices with the same frames have the same numbers at the end. -/
theorem FrameChoice.endNumbers_eq_of_frame {k n i : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
    {ax : Fin (k + n)} {ι : Type} [Fintype ι]
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (C C' : FrameChoice S ax R)
    (hne : ∀ {L} (D : S.Data L) u,
      (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0)
    (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)
    (hne' : ∀ {L} (D : S.Data L) u,
      (C'.frame D).lift u (dualRow ((C'.frame D).rows u) (Fin.last i)) ax ≠ 0)
    (hneg' : ∀ {L} (D : S.Data L) u, (C'.frame D).endSlope u < 0)
    (e : ∀ {L} (D : S.Data L), C.frame D = C'.frame D) :
    C.endNumbers hne hneg = C'.endNumbers hne' hneg' := by
  simp only [FrameChoice.endNumbers, e]

/-- Choices with the same frames, sources and points have weighted zooms at their ends with the
same sources and planes. -/
theorem FrameChoice.weightedZoom_eq_of_frame {k n i : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
    {ax : Fin (k + n)} {ι : Type} [Fintype ι]
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (C C' : FrameChoice S ax R)
    {hne : ∀ {L} (D : S.Data L) u,
      (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0}
    {hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0}
    {hne' : ∀ {L} (D : S.Data L) u,
      (C'.frame D).lift u (dualRow ((C'.frame D).rows u) (Fin.last i)) ax ≠ 0}
    {hneg' : ∀ {L} (D : S.Data L) u, (C'.frame D).endSlope u < 0}
    (K : CoordinateFactors k n S)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.toGraphChoice.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    (hpoint' : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C'.toGraphChoice.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    (e : ∀ {L} (D : S.Data L), C.frame D = C'.frame D)
    (es : ∀ {L} (D : S.Data L), C.source D = C'.source D)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    let G := (C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
    let G' := (C'.endNumbers hne' hneg').weightedZoom K C'.toGraphChoice base hbase hpoint'
    G.source w D = G'.source w D ∧
      zoomedPlane (G.size w D) (C.frame D).plane =
        zoomedPlane (G'.size w D) (C'.frame D).plane := by
  intro G G'
  simp only [G, G', C.endNumbers_eq_of_frame C' hne hneg hne' hneg' e]
  refine ⟨?_, by rw [e]; rfl⟩
  change zoomValued _ _ _ _ (C.source D) = zoomValued _ _ _ _ (C'.source D)
  rw [es]
  rfl

/-- **The move over parameters of a meet sees the frames alone.** -/
theorem FrameChoice.topMeetMove_eq_of_frame {k n : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 2))} {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles π (Mark k (n + 1))).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
    {ι : Type} [Fintype ι] {ax : Fin (k + (n + 1))}
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (n + 1 + 1)) (Fin (k + (n + 1))) ℝ}
    {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (C C' : FrameChoice S ax R) (K : CoordinateFactors k (n + 1) S)
    (hne : ∀ {L} (D : S.Data L) u,
      (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
    (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)
    (hne' : ∀ {L} (D : S.Data L) u,
      (C'.frame D).lift u (dualRow ((C'.frame D).rows u) (Fin.last (n + 1))) ax ≠ 0)
    (hneg' : ∀ {L} (D : S.Data L) u, (C'.frame D).endSlope u < 0) (hone : ∃ a, g a = 1)
    (u : (Z : SSet) ⟶ withSign (meetFrameSet (Fin.last (n + 1)) g : SSet.{0}))
    (a : ∀ {L}, S.Data L → C(ExtSimplex L.unop.len, ℝ))
    (e : ∀ {L} (D : S.Data L), C.frame D = C'.frame D) :
    C.topMeetMove K hne hneg hone u a = C'.topMeetMove K hne' hneg' hone u a := by
  unfold FrameChoice.topMeetMove
  have en : ∀ {L} (D : S.Data L), C.normalisedFactor K D = C'.normalisedFactor K D := fun D ↦ by
    funext v r
    simp only [FrameChoice.normalisedFactor, e D]
  congr 1 <;> funext L D
  · rw [e D, en D]
  · refine ContinuousMap.ext fun x ↦ ?_
    simp only [FrameChoice.zoomedSlope, ContinuousMap.coe_mk, en D]

variable {k m : ℕ} {p : Fin (m + 2)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 2))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {B : Sub (markedTangles π (Mark k (m + 1)))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hp : (p : ℕ) = m + 1) {a₀ : ι} (hg : g a₀ = 1)
  {ax : Fin (k + (m + 1))} (hax : (ax : ℕ) + 1 = k + (m + 1))

section Choice

variable (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
    ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤ u.value z s)

/-- The chosen frames have a coordinate along the axis at the end. -/
theorem endAxis_topWallsChoice_ne_zero {L : SimplexCategoryᵒᵖ} (E : T.Data L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    let F := (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).frame E
    F.lift w (dualRow (F.rows w) (Fin.last (m + 1))) ax ≠ 0 :=
  (isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax (topLegFlat h hπ hB hBP hall hp hg hax)
    (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E)).endAxis_ne_zero hax hg w

/-- Their models are the cubics of their numbers at the end, with negative slopes. -/
theorem endNumbers_topWallsChoice {L : SimplexCategoryᵒᵖ} (E : T.Data L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    let F := (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).frame E
    F.endSlope w < 0 ∧
      ∀ Y, F.model (Y, w) = inflectionCubic (F.endInflection w) (F.endValue w) (F.endSlope w) Y :=
  (isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax (topLegFlat h hπ hB hBP hall hp hg hax)
    (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex E)).endNumbers_spec w

end Choice

/-- The bound of the ends of the starts is beyond them. -/
theorem endReach_le_endBound_topChoice {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤
      (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound.value z s :=
  ((topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound_value z s).ge

/-- **The chosen frames over the bound of the ends.**  Those over any numbers have the same frames,
sources and points. -/
abbrev topEndBoundChoice : FrameChoice T ax fun E ↦
    topBirthSlopeAt ax (birthLegData h (Nat.le_add_left 1 m) hπ hB hBP hall (T.toSimplex E)) g :=
  topWallsChoice h hπ hB hBP hall T hp hg hax
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax)

variable (K : CoordinateFactors k (m + 1) T)

/-- **Their normalising zoom with the scaled weights.** -/
abbrev topFrontZoom : GraphZoom (topEndBoundChoice h hπ hB hBP hall T hp hg hax).toGraphChoice :=
  let e := exists_base_topWallsChoice h hπ hB hBP hall T hp hg hax
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax)
  ((topEndBoundChoice h hπ hB hBP hall T hp hg hax).endNumbers
      (endAxis_topWallsChoice_ne_zero h hπ hB hBP hall T hp hg hax _ _
        (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax))
      (fun E w ↦ (endNumbers_topWallsChoice h hπ hB hBP hall T hp hg hax _ _
        (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax) E w).1)).weightedZoom
    K (topEndBoundChoice h hπ hB hBP hall T hp hg hax).toGraphChoice e.choose e.choose_spec.1
      e.choose_spec.2

/-- **The zoom of the chosen frames over any numbers is this zoom**: the zoomed intervals at the
time one are those by its shift and sizes. -/
theorem intervals_weightedZoom_topWallsChoice
    (u v : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
    (hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      ((topChoiceStarts h hπ hB hBP hall T hp hg hax).frame z).endReach
        ((topChoiceStarts h hπ hB hBP hall T hp hg hax).intervals z) s ≤ u.value z s)
    (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
    (hbase : ∀ {L} (D : T.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : T.Data L) (s : ExtSimplex L.unop.len),
      (topWallsChoice h hπ hB hBP hall T hp hg hax u v hu).toGraphChoice.point D s =
        euclidVectorL (k + (m + 2)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    let C := topWallsChoice h hπ hB hBP hall T hp hg hax u v hu
    let N := C.endNumbers (endAxis_topWallsChoice_ne_zero h hπ hB hBP hall T hp hg hax u v hu)
      fun E w ↦ (endNumbers_topWallsChoice h hπ hB hBP hall T hp hg hax u v hu E w).1
    let Z₀ := topFrontZoom h hπ hB hBP hall T hp hg hax K
    ((N.weightedZoom K C.toGraphChoice base hbase hpoint).toGraphChoice
        (weightedZoom_topWallsChoice_mem h hπ hB hBP hall T hp hg hax u v hu N K base hbase
          hpoint)).intervals (fun _ ↦ 1) D =
      zoomIntervals (Z₀.contDiff_shift (fun _ ↦ 1) D) (Z₀.contDiff_size (fun _ ↦ 1) D)
        (Z₀.size_pos (fun _ ↦ 1) D) (C.intervals D) := by
  intro C N Z₀
  rw [show N = _ from C.endNumbers_eq_of_frame (topEndBoundChoice h hπ hB hBP hall T hp hg hax)
    _ _ (endAxis_topWallsChoice_ne_zero h hπ hB hBP hall T hp hg hax _ _
        (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax))
      (fun E w ↦ (endNumbers_topWallsChoice h hπ hB hBP hall T hp hg hax _ _
        (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax) E w).1) fun _ ↦ rfl]
  rfl

section Targets

variable (hone : ∃ a, g a = 1)
  (fr : ∀ {L}, T.Data L → (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).obj L)
  (hfr : ∀ {L} {D D' : T.Data L}, T.toSimplex D = T.toSimplex D' → fr D = fr D')
  (hfr' : ∀ {L L'} (f : L ⟶ L') (D : T.Data L),
    fr (T.comap f D) = (meetFrameSet (Fin.last (m + 1)) g : SSet.{0}).map f (fr D))
  (slot : ∀ {L}, T.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {D D' : T.Data L}, T.toSimplex D = T.toSimplex D' → slot D = slot D')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (D : T.Data L), slot (T.comap f D) = slot D)

/-- **The targets**: the intervals of a meet after the zoom, of a width above four times the factors
along the axis too. -/
def topFrontTargets : InTargets (n := m + 1) T d :=
  ((topFrontZoom h hπ hB hBP hall T hp hg hax K).meetTargets hone fr hfr hfr' slot hslot
    hslot').widen (K.scaleWidth ax.castSucc)

variable (g₁ f : NaturalFunction (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- **What walls in after the zoom ask of the starts**: straight starts, zooms to the values at the
inflections by the cubes of the radii, and a radius beyond what the cubics ask. -/
theorem topChoiceStarts_spec {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    let W := topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot hslot'
    let S₀ := (topChoiceStarts h hπ hB hBP hall T hp hg hax).onData T
    ((∃ t₁ t₂, IsStraightFold (lastTwoIntervals (S₀.intervals D))
        (fun z ↦ (S₀.frame D).profile (z.1, z.2.1)) t₁ t₂) ∧
      (∀ s : ExtSimplex L.unop.len,
        let μ := fun x ↦ (S₀.frame D).profile (x, s.1)
        let o := (S₀.frame D).centre s.1 ax
        (IsInflectedProfile μ o ∧ deriv μ o ≤ 0) ∧
        o ∈ Ioo ((S₀.intervals D (axisDir k (m + 1))).a 0 s)
          ((S₀.intervals D (axisDir k (m + 1))).b (Fin.last _) s)) ∧
      (S₀.frame D).model = modelProfile (S₀.frame D).profile ∧
      Avoids
        (StraightFrame.startPoint (k := k) (n := m + 1) ax (S₀.frame D) (Fin.last (k + (m + 1))))
        (S₀.intervals D (Fin.last (k + (m + 1)))) ∧
      Continuous
        (StraightFrame.startPoint (k := k) (n := m + 1) ax (S₀.frame D)
          (Fin.last (k + (m + 1)))) ∧
      IsSurrounded (StraightFrame.startPoint (k := k) (n := m + 1) ax (S₀.frame D))
        (S₀.intervals D)) ∧
    (∀ s : ExtSimplex L.unop.len, (S₀.frame D).endSlope s.1 < 0 ∧
      W.shift D s.1 (Fin.last (k + (m + 1))) = (S₀.frame D).endValue s.1 ∧
      W.size D s.1 (Fin.last (k + (m + 1))) = inflectionRadius ((S₀.frame D).endSlope s.1) ^ 3) ∧
    ∀ t, (W.foldReach S₀).value (T.toSimplex D) t ≤
      (W.tailRadius (topChoiceStarts h hπ hB hBP hall T hp hg hax) g₁).value (T.toSimplex D) t := by
  intro W S₀
  have hS := isStraightStart_topChoice h hπ hB hBP hall T hp hg hax (T.toSimplex D)
  have hd := isTopFrameData_birthLeg h hπ hB hBP hall T hp hg hax
    (topLegFlat h hπ hB hBP hall hp hg hax)
    (isUpperSet_topLegFlat h hπ hB hBP hall hp hg hax) (T.toSimplex D)
  have e := exists_base_topWallsChoice h hπ hB hBP hall T hp hg hax
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (topChoiceStarts h hπ hB hBP hall T hp hg hax).endBound
    (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax)
  obtain ⟨hdown, hcentre, -, hsur, hav⟩ := hS.spec hd.isStraightFrame hax (Nat.le_add_left 1 m)
    (hd.slope_lift hg) hp
  refine ⟨⟨hS.fold, fun s ↦ ⟨hdown s, ?_⟩, hS.model_eq, hav,
    hsur.continuous (Fin.last (k + (m + 1))), hsur⟩, fun s ↦ ⟨(hd.endNumbers_spec s.1).1,
      (topEndBoundChoice h hπ hB hBP hall T hp hg hax).weightedZoom_last
        (endAxis_topWallsChoice_ne_zero h hπ hB hBP hall T hp hg hax _ _
          (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax))
        (fun E w ↦ (endNumbers_topWallsChoice h hπ hB hBP hall T hp hg hax _ _
          (endReach_le_endBound_topChoice h hπ hB hBP hall T hp hg hax) E w).1)
        K e.choose e.choose_spec.1 e.choose_spec.2 D s⟩,
    fun t ↦ (W.tailRadius_spec _ g₁ _ t).2.2.1⟩
  rw [show (S₀.frame D).centre s.1 ax = birthLegCentre h (Nat.le_add_left 1 m) hπ hB hBP hall
    (T.toSimplex D) s.1 from hcentre s]
  exact hS.centre_mem s

variable {F : ∀ {L}, T.Data L → TopFields k (m + 1) m L.unop.len}
  (hF : ∀ {L} (D : T.Data L), IsTopFields (fun a ↦ topSlopeMatrix (g a)) (F D))
  (hR₀ : ∀ (a : Fin (m + 2)) (r : Fin (k + (m + 1))), m + 1 + 1 ≤ m + 1 + a →
    (r : ℕ) = k + (m + 1) + a - (m + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) a = y r)
  (hcongr : ∀ {L} {D D' : T.Data L}, T.toSimplex D = T.toSimplex D' →
    ∀ s : ExtSimplex L.unop.len,
      ((F D).frame fun a ↦ topSlopeMatrix (g a)).fixed s.1 =
        ((F D').frame fun a ↦ topSlopeMatrix (g a)).fixed s.1 ∧
      (F D).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ =
        (F D').readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀)
  (hnat : ∀ {L L'} (φ : L ⟶ L') (D : T.Data L) (s : ExtSimplex L'.unop.len),
    ((F (T.comap φ D)).frame fun a ↦ topSlopeMatrix (g a)).fixed s.1 =
        ((F D).frame fun a ↦ topSlopeMatrix (g a)).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 ∧
      (F (T.comap φ D)).readSlopes (fun a ↦ topSlopeMatrix (g a)) s.1 a₀ =
        (F D).readSlopes (fun a ↦ topSlopeMatrix (g a))
          (ExtSimplex.map φ.unop.toOrderHom s).1 a₀)

/-- **The walls of the choice over the numbers, zoomed at the time one, are those of the straight
move of the fields**, as the intervals of the zoomed graphs. -/
theorem zoomIntervals_topWallsChoice {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    let S₀ := topChoiceStarts h hπ hB hBP hall T hp hg hax
    let W := topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot hslot'
    let Z₀ := topFrontZoom h hπ hB hBP hall T hp hg hax K
    zoomIntervals (Z₀.contDiff_shift (fun _ ↦ 1) D) (Z₀.contDiff_size (fun _ ↦ 1) D)
        (Z₀.size_pos (fun _ ↦ 1) D)
        ((topWallsChoice h hπ hB hBP hall T hp hg hax (W.topRadiusBound S₀ g₁)
          (W.topNumberBound S₀ g₁ hF hR₀ hax hcongr hnat f)
          (W.endReach_le_topRadiusBound S₀ g₁)).intervals D) =
      W.topWalls (S₀.onData T) hF hR₀ hax hcongr hnat (W.tailRadius S₀ g₁) f D := by
  obtain rfl : p = Fin.last (m + 1) := Fin.ext hp
  intro S₀ W Z₀
  exact W.zoomIntervals_wallsAt S₀ (W.tailRadius S₀ g₁) f hax (Nat.succ_pos m) rfl
    (fun D ↦ (hF D).saddlePath hR₀ hax) (fun D ↦ (hF D).isSaddle_saddlePath hR₀ hax)
    (fun {_ _ D'} e ↦ (hF D').saddlePath_comap hR₀ hax (hF _) (ContinuousMap.id _) (hcongr e))
    (fun φ D ↦ (hF D).saddlePath_comap hR₀ hax (hF _) (simplexParameter φ) (hnat φ D)) D
    (Z₀.contDiff_shift (fun _ ↦ 1) D) (Z₀.contDiff_size (fun _ ↦ 1) D)
    (Z₀.size_pos (fun _ ↦ 1) D) fun _ ↦ ⟨rfl, rfl⟩

/-- **The targets are the intervals of the meet at the parameters**, with a width above four times
the factors along the axis and the entries of the chosen maps. -/
theorem topFrontTargets_spec {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    let W := topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot hslot'
    W.target D = meetEndIntervals hone (fr D) (slot D) ∧
      ∀ t, 0 < K.factor D t.1 ax.castSucc ∧
        4 * K.factor D t.1 ax.castSucc ≤ W.width.value (T.toSimplex D) t ∧
        4 * axisEntry (meetMap (Fin.last (m + 1)) hone (startDir (smoothPoint (fr D) t).1)) ≤
          W.width.value (T.toSimplex D) t :=
  ⟨rfl, fun t ↦ ⟨K.pos D _ _, (K.scaleWidth_value ax.castSucc D t).symm.trans_le (le_max_right _ _),
    (meetWidth_value hone fr hfr hfr' D t).symm.trans_le (le_max_left _ _)⟩⟩

/-- **The intervals of the zoomed front at the time one are the chosen walls of the straight move
of the fields.** -/
theorem intervals_topFront
    (base : ∀ {L}, T.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (m + 2)) → ℝ)
    (hbase : ∀ {L} (D : T.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : T.Data L) (s : ExtSimplex L.unop.len),
      (topWallsChoice h hπ hB hBP hall T hp hg hax
          ((topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot
            hslot').topRadiusBound (topChoiceStarts h hπ hB hBP hall T hp hg hax) g₁)
          ((topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot
            hslot').topNumberBound (topChoiceStarts h hπ hB hBP hall T hp hg hax) g₁ hF hR₀ hax
              hcongr hnat f)
          ((topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot
            hslot').endReach_le_topRadiusBound (topChoiceStarts h hπ hB hBP hall T hp hg hax)
              g₁)).toGraphChoice.point D s =
        euclidVectorL (k + (m + 2)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : T.Data L) :
    let S₀ := topChoiceStarts h hπ hB hBP hall T hp hg hax
    let W := topFrontTargets h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot hslot'
    let u := W.topRadiusBound S₀ g₁
    let v := W.topNumberBound S₀ g₁ hF hR₀ hax hcongr hnat f
    let hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
        (S₀.frame z).endReach (S₀.intervals z) s ≤ u.value z s :=
      W.endReach_le_topRadiusBound S₀ g₁
    let C := topWallsChoice h hπ hB hBP hall T hp hg hax u v hu
    let N := C.endNumbers (endAxis_topWallsChoice_ne_zero h hπ hB hBP hall T hp hg hax u v hu)
      fun E w ↦ (endNumbers_topWallsChoice h hπ hB hBP hall T hp hg hax u v hu E w).1
    ((N.weightedZoom K C.toGraphChoice base hbase hpoint).toGraphChoice
        (weightedZoom_topWallsChoice_mem h hπ hB hBP hall T hp hg hax u v hu N K base hbase
          hpoint)).intervals (fun _ ↦ 1) D =
      W.topWalls (S₀.onData T) hF hR₀ hax hcongr hnat (W.tailRadius S₀ g₁) f D := by
  intro S₀ W u v hu C N
  rw [intervals_weightedZoom_topWallsChoice,
    zoomIntervals_topWallsChoice h hπ hB hBP hall T hp hg hax K hone fr hfr hfr' slot hslot hslot'
      g₁ f hF hR₀ hcongr hnat D]

end Targets

end TangleGeneral.Higher

end
