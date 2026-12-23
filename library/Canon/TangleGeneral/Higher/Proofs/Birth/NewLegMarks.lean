import Canon.TangleGeneral.Higher.Proofs.Birth.MarkReach
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegAlong

/-!
# The new leg up to moving the marks at the centres

At the end of the contraction along the axis of the new leg the members follow one source point at
each parameter, and moving the marks of the sources to given ones goes on from there.  Where the
moved families have the form near the centred box, they are new in the middle, so this continues
the new leg.

## Main definitions

* `TangleGeneral.Higher.birthMarkStage`: **moving the marks.**

## Main results

* `TangleGeneral.Higher.movedImage_birthSubpart_mem`: **the images stay in the new middle.**
* `TangleGeneral.Higher.isReached_birthMarkStage`: **it is reached.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {T : SimplexData (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet}
  (α : TwistAction k (n + 1) (Mark k n)) (last : T.Stage)
  (hform : ∀ {L : SimplexCategoryᵒᵖ} (D : T.Data L) (s : ExtSimplex L.unop.len),
    HasBirthForm p Q (simplexMembers ((T.toSimplex (last.deform (fun _ ↦ 1) D)).1 :
      LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
        (fun i ↦ (d.unop i).len) L.unop.len) s))
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L), ContDiff ℝ ∞ (ζ z))
  (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    ζ ((birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s.1 =
      ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z))
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z))
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z) (ζ z)
      (alongScale w))
  (hbox : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    ChordKeepsBox (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z))
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform z) (ζ z)
      (alongScale w))
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (birthPart π p Q B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    b ((birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      b z (ExtSimplex.map f.unop.toOrderHom s))
  (hnear : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    HasBirthFormNear p Q (simplexMembers (alongImage (squeezeAgainMap T last) α hn
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform) ζ hζ hroom hcut
      w z) s))
  (hmoved : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    HasBirthFormNear p Q (simplexMembers (movedImage (squeezeAgainMap T last) α hn
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform) ζ hζ hroom hcut
      b w z) s))

include hB hall hbox hmoved in
/-- **Families with moved marks stay in the new middle of the part.** -/
theorem movedImage_birthSubpart_mem {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p Q B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    movedImage (squeezeAgainMap T last) α hn
        (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform) ζ hζ hroom hcut
        b w z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L :=
  let C := (nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn last hform
    z).some
  movedImage_mem_birthPart_inf_newPart (squeezeAgainMap T last) α hn _ ζ hζ hroom hcut b w z hB
    (hbox (fun _ ↦ 1) z)
    (τ := squeezeFold ((squeezeAgainMap T last).app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
      C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1)
    rfl rfl (hmoved w z) h hBP hall
    (squeezeFold_squeezeAgainMap_mem hB (isBirthSubpart_inf_newPart h hBP) T hn last hform _ z C)

include hζn hb in
/-- **Moving the marks at the centres** after contracting along the axis. -/
def birthMarkStage : T.Stage :=
  markStage T (squeezeAgainMap T last) α hn
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T hn last hform)
    ζ hζ hζn hroom hcut b hb
    fun w z ↦ movedImage_birthSubpart_mem h hn hB hBP hall α last hform ζ hζ hroom hcut hbox b
      hmoved w z

include hnear in
/-- **It is reached** where the deformation before the contraction is. -/
theorem isReached_birthMarkStage {f₀ : T.Stage}
    (hlast : SimplexData.Stage.IsReached f₀ last) :
    SimplexData.Stage.IsReached f₀
      (birthMarkStage h hn hB hBP hall α last hform ζ hζ hζn hroom hcut hbox b hb hmoved) :=
  SimplexData.Stage.IsReached.markMove (squeezeAgainMap T last) α hn
    (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last hform)
    (acrossAgainIntervals_map (isBirthSubpart_inf_newPart h hBP) T hn last hform) ζ hζ hζn hroom hcut b hb
    (fun w z ↦ movedImage_birthSubpart_mem h hn hB hBP hall α last hform ζ hζ hroom hcut hbox b
      hmoved w z) (fun w z ↦ alongImage_birthSubpart_mem h hn hB hBP hall α last hform ζ hζ hroom hcut hbox
      hnear w z) (isReached_birthAlongStage h hn hB hBP hall α last hform ζ hζ hζn hroom hcut hbox hnear
      hlast)

end TangleGeneral.Higher

end
