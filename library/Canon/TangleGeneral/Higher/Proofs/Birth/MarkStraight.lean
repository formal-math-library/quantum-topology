import Canon.TangleGeneral.Higher.Proofs.Birth.AlongEnd
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# The move of the marks joins the straight move

Frames of straight moves which stay on the intervals of a contraction along the axis, take their
labels from its first map with the moved marks at the points over the centres and have there the
planes, centres and heights of the end of the contraction, give a straight move which starts where
the move of the marks ends.

## Main results

* `TangleGeneral.Higher.FrameChoice.toSimplex_markStage_one`: the end, as graphs of frames.
* `TangleGeneral.Higher.FrameChoice.toSimplex_markStage_one_eq_move`: **the join** with moving
  intervals.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)
  (hax : (ax : ℕ) + 1 = k + n)
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    ζ ((Z : SSet).map f z) s.1 = ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    movedImage r C.action hn J ζ hζ hroom hcut b w z ∈ Z.obj L)
include hax

variable
  (hsource : ∀ {L} (D : S.Data L), C.source D =
    moveSource (b (S.toSimplex D)) (fun _ ↦ 1) (r.app L (S.toSimplex D)))
  (he : ∀ {L} (D : S.Data L),
    IsAlongEnd p (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex D))) (ζ (S.toSimplex D))
      (C.frame D).centre (C.frame D).plane ((C.frame D).timedHeight ax fun _ ↦ 0)
      (J (S.toSimplex D)))
  (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len), C.point D s =
    euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint (LabelledSimplex.toPBordSimplex
      (r.app L (S.toSimplex D))) (ζ (S.toSimplex D) s.1, s)))
include hsource he hpoint

/-- **The move of the marks ends at the graphs of the frames at the time zero** over the intervals
of the contraction along the axis, when the frames take the labels of its first map with the given
marks at the points over the centres, and there have the planes, centres and heights of its
end. -/
theorem FrameChoice.toSimplex_markStage_one {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {J' : ∀ a, IntSimplex (d.unop a).len L.unop.len}
    (hJ' : IsPlanePlaced (C.frame D).centre (C.frame D).plane
      ((C.frame D).timedHeight ax fun _ ↦ 0) J') (hI : J' = J (S.toSimplex D)) :
    (S.toSimplex ((markStage S r C.action hn J hJ ζ hζ hζn hroom hcut b hb hmem).deform
        (fun _ ↦ 1) D)).1 =
      frameGraph (C.isStraightFrame D) hJ' C.action (C.source D) (C.point D) (C.point_mem D)
        (C.isSource D) := by
  have hk : k + n - 1 < k + n := Nat.sub_lt (by omega) one_pos
  obtain rfl : ax = (⟨k + n - 1, hk⟩ : Fin (k + n)) := Fin.ext (by simp; omega)
  have key : ∀ {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π (Mark k n))) (fun a ↦ (d.unop a).len) L.unop.len}
      (ho' : ∀ s, C.point D s ∈ fibre ρ.M s)
      (hU : ∀ s : ExtSimplex L.unop.len, IsSourcePlane ((C.frame D).plane s.1)
        (⟨k + n - 1, hk⟩ : Fin (k + n))
        (pathStart (markProj π (Mark k n)) (ρ.label ⟨(C.point D s, s), ho' s⟩))),
      ρ = moveSource (b (S.toSimplex D)) (fun _ ↦ 1) (r.app L (S.toSimplex D)) →
      movedImage r C.action hn J ζ hζ hroom hcut b (fun _ ↦ 1) (S.toSimplex D) =
        frameGraph (C.isStraightFrame D) hJ' C.action ρ (C.point D) ho' hU := by
    subst hI
    rintro ρ ho' hU rfl
    exact alongLabelled_eq_planeGraphLabelled hn (hroom _).centre C.action
      (ρ := moveSource (b (S.toSimplex D)) (fun _ ↦ 1) (r.app L (S.toSimplex D))) (he D)
      _ _ _ _ _ _ _ _ (fun s ↦ alongScale_one s) (hU := fun q ↦ hU q.1.2) (hpoint D)
  exact (toSimplex_markStage S r C.action hn J hJ ζ hζ hζn hroom hcut b hb hmem _ D).trans
    (key (C.point_mem D) (C.isSource D) (hsource D))

/-- **The move of the marks ends where a move of the intervals of the straight graphs starts**,
when this starts at the intervals of the contraction along the axis. -/
theorem FrameChoice.toSimplex_markStage_one_eq_move (M : IntervalMove C.toGraphChoice)
    (hI : ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = J (S.toSimplex D))
    (L : SimplexCategoryᵒᵖ) (D : S.Data L) :
    S.toSimplex ((markStage S r C.action hn J hJ ζ hζ hζn hroom hcut b hb hmem).deform
        (fun _ ↦ 1) D) =
      S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 0) D) :=
  Subtype.ext <| (C.toSimplex_markStage_one hax r hn J hJ ζ hζ hζn hroom hcut b hb hmem hsource he
    hpoint D (M.placed (fun _ ↦ 0) D) (hI D)).trans
      (congrArg Subtype.val (M.toGraphChoice.toSimplex_stage _ D)).symm

end TangleGeneral.Higher

end
