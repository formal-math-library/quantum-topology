import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.DualIn
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart

/-!
# Walls in after a straight move

A straight move ends at the graphs of one frame, that of its end at the time zero.  So where the
members at the time one are between walls at the corners of walls in, with intervals on both
sides, the intervals of the held graphs move in to given ones: the graphs stay placed, and in the
new part at the births when those at the end of the move are, when they are in the given subobject
and their charts have the data.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.inMove`: **walls in after the straight move.**
* `TangleGeneral.Higher.FrameChoice.wallsInMove`: the same in the new part, from walls at the
  corners.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.isPlanePlaced_endWallsIn`,
  `isPlanePlaced_endFrameWallsIn`: the graphs are placed.
* `TangleGeneral.Higher.IsStraightFrame.mem_inf_newPart_endWallsIn`: **they stay in the new part.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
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

variable {k n i : ℕ}

namespace IsStraightFrame

variable {l : ℕ} {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (t : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  (hRc : ∀ a b, Continuous fun t : ExtSimplex l ↦ R t.1 a₀ a b)

/-- **The graphs at the time one are placed on the way in**, between walls at the corners. -/
theorem isPlanePlaced_endWallsIn {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
    {side : ∀ a, Fin (K a + 1) → Bool} {J₀ J₁ : ∀ a, IntSimplex (K a) l}
    (hin : IsWalledIn p (h.saddlePath hax hn hR hRc) 1 side J₀ J₁) (w : Fin (l + 1) → ℝ) :
    IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1) (inIntervals p J₀ J₁ w) :=
  h.isPlanePlaced_of_walled hax hn hR hRc (p := p) _ _ fun s τ hτ ↦ by
    obtain rfl : τ = 1 :=
      Subtype.ext (hτ.trans (by simp [StraightFrame.moveTime, acrossScale_one]))
    obtain ⟨B₀, B, hfar, hmid, hend, ho, hwin⟩ := hin.corners s
    obtain ⟨B', hB, hB'⟩ :=
      exists_isWalled_inIntervals (p := p) (w := w) hfar hmid hend ho hwin
    exact ⟨side, B', hB, hB'⟩

/-- **So are those of the frame of the end at the time zero.** -/
theorem isPlanePlaced_endFrameWallsIn {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
    {side : ∀ a, Fin (K a + 1) → Bool} {J₀ J₁ : ∀ a, IntSimplex (K a) l}
    (hin : IsWalledIn p (h.saddlePath hax hn hR hRc) 1 side J₀ J₁) (w : Fin (l + 1) → ℝ) :
    IsPlanePlaced F.endFrame.centre F.endFrame.plane (F.endFrame.timedHeight ax fun _ ↦ 0)
      (inIntervals p J₀ J₁ w) :=
  h.endFrame.isPlanePlaced_of_walled hax hn hR hRc (p := p) _ _ fun t τ hτ ↦ by
    obtain rfl : τ = 0 :=
      Subtype.ext (hτ.trans (by simp [StraightFrame.moveTime, acrossScale_zero]))
    obtain ⟨B₀, B', hfar, hmid, hend, ho, hwin⟩ :=
      (hin.congr (Q' := h.endFrame.saddlePath hax hn hR hRc) (τ' := 0)
        fun t lo hi ↦ h.saddlePath_endFrame hax hn hR hRc t lo hi).corners t
    obtain ⟨B'', hB₁, hB₂⟩ :=
      exists_isWalled_inIntervals (p := p) (w := w) hfar hmid hend ho hwin
    exact ⟨side, B'', hB₁, hB₂⟩

end IsStraightFrame

section Part

variable {p : Fin (n + 1)} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
  {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι}

include hBP hall hπ hp in
/-- **Walls in after the move stay in the new part at the births**, between walls at the corners
with intervals on both sides, when the graphs are in the given subobject and their charts have
the data. -/
theorem IsStraightFrame.mem_inf_newPart_endWallsIn {L : SimplexCategoryᵒᵖ}
    {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i L.unop.len} (h : IsStraightFrame R F)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
    {J₀ J₁ : ∀ a, IntSimplex (d.unop a).len L.unop.len} {kk' : Fin (k + (n + 1)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
      L.unop.len}
    {α : TwistAction k (n + 1) (Mark k n)}
    {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ t, o t ∈ fibre ρ.M t}
    {hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩))}
    {side : ∀ a, Fin ((d.unop a).len + 1) → Bool} {w : Fin (L.unop.len + 1) → ℝ}
    (hin : IsWalledIn p (h.saddlePath hax hn hR hRc) 1 side J₀ J₁)
    (hJ₀ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1) J₀)
    (hmem₀ : frameGraph h hJ₀ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L)
    (hplaced : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 1)
      (inIntervals p J₀ J₁ w))
    (hB : B.Mem (K := d) (l := L) (frameGraph h hplaced α ρ o ho hU))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hplaced α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hplaced α ρ o ho hU) t) dom φ G) :
    frameGraph h hplaced α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  have hin' : IsWalledIn p (h.endFrame.saddlePath hax hn hR hRc) 0 side J₀ J₁ :=
    hin.congr fun t lo hi ↦ h.saddlePath_endFrame hax hn hR hRc t lo hi
  have hplaced₀ := h.isPlanePlaced_endFrameWallsIn hax hn hR hRc hin
  have hJ₀' : IsPlanePlaced F.endFrame.centre F.endFrame.plane
      (F.endFrame.timedHeight ax fun _ ↦ 0) J₀ :=
    inIntervals_zero p J₀ J₁ ▸ hplaced₀ fun _ ↦ 0
  have hplaced' := hplaced₀ w
  have e := h.frameGraph_endFrame (α := α) (o := o) (ho := ho) (hU := hU) hplaced hplaced'
  rw [← e]
  refine h.endFrame.mem_inf_newPart_wallsIn hs hBP hall hπ hn hp hax hR hRc hin' hJ₀' ?_ hplaced'
    ?_ ?_
  · exact (h.frameGraph_endFrame (α := α) (o := o) (ho := ho) (hU := hU) hJ₀ hJ₀').symm ▸ hmem₀
  · exact e.symm ▸ hB
  · rw [e]
    exact hdata

end Part

namespace FrameChoice

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} {ι : Type} [Fintype ι]
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (C : FrameChoice S ax R) (p : Fin (n + 1))
  (J₁ : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → J₁ D = J₁ D')
  (natural₁ : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    J₁ (S.comap f D) = fun a ↦ (J₁ D a).spatial f.unop.toOrderHom)
  (hplaced : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.frame D).centre (C.frame D).plane ((C.frame D).timedHeight ax fun _ ↦ 1)
      (inIntervals p (C.intervals D) (J₁ D) w))
  (hmem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    frameGraph (C.isStraightFrame D) (hplaced w D) C.action (C.source D) (C.point D)
      (C.point_mem D) (C.isSource D) ∈ Z.obj L)

/-- **Walls in after the straight move**: the intervals move in to the given ones over the graphs
at the time one. -/
def inMove : IntervalMove C.toGraphChoice.heldEnd where
  intervals w D := inIntervals p (C.intervals D) (J₁ D) w
  placed w D := hplaced w D
  mem w D := hmem w D
  congr w _ _ h := by rw [(C.congr h).1, congr₁ h]
  natural f w D := by
    rw [(C.natural f D).1, natural₁ f D]
    exact inIntervals_spatial p (C.intervals D) (J₁ D) w f.unop.toOrderHom

/-- **It ends at the given intervals.** -/
theorem intervals_inMove_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (C.inMove p J₁ congr₁ natural₁ hplaced hmem).intervals (fun _ ↦ 1) D = J₁ D :=
  inIntervals_one p _ _

end FrameChoice

section WalledMove

variable {p : Fin (n + 1)} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  {S : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
  {ax : Fin (k + n)} {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (C : FrameChoice S ax R)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
  (hax : (ax : ℕ) + 1 = k + n)
  (hR : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
    i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R D t.1 a₀ *ᵥ x) a = (C.frame D).lift t.1 x r)
  (hRc : ∀ {L} (D : S.Data L) a b,
    Continuous fun t : ExtSimplex L.unop.len ↦ R D t.1 a₀ a b)
  (J₁ : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (congr₁ : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → J₁ D = J₁ D')
  (natural₁ : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    J₁ (S.comap f D) = fun a ↦ (J₁ D a).spatial f.unop.toOrderHom)
  (side : ∀ {L}, S.Data L → ∀ a, Fin ((d.unop a).len + 1) → Bool)
  (hin : ∀ {L} (D : S.Data L), IsWalledIn p
    ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)) 1 (side D) (C.intervals D) (J₁ D))
  (hB : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L), B.Mem (K := d) (l := L)
    (frameGraph (C.isStraightFrame D)
      ((C.isStraightFrame D).isPlanePlaced_endWallsIn hax hn (hR D) (hRc D) (hin D) w)
      C.action (C.source D) (C.point D) (C.point_mem D) (C.isSource D)))
  (hdata : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    let Γ := frameGraph (C.isStraightFrame D)
      ((C.isStraightFrame D).isPlanePlaced_endWallsIn hax hn (hR D) (hRc D) (hin D) w)
      C.action (C.source D) (C.point D) (C.point_mem D) (C.isSource D)
    ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p (memberOverPoint Γ.M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers Γ t) dom φ G)

/-- **Walls in after the straight move in the new part at the births**, from walls at the corners
with intervals on both sides, when the graphs are in the given subobject and their charts have
the data. -/
def FrameChoice.wallsInMove : IntervalMove C.toGraphChoice.heldEnd :=
  C.inMove p J₁ congr₁ natural₁
    (fun w D ↦ (C.isStraightFrame D).isPlanePlaced_endWallsIn hax hn (hR D) (hRc D) (hin D) w)
    fun w D ↦ (C.isStraightFrame D).mem_inf_newPart_endWallsIn hs hBP hall hπ hn hp hax (hR D)
      (hRc D) (hin D) (C.placed (fun _ ↦ 1) D) (C.mem (fun _ ↦ 1) D) _ (hB w D) (hdata w D)

end WalledMove

end TangleGeneral.Higher
