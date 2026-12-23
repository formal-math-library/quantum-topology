import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrame

/-!
# The straight stage of births

Frames of straight moves chosen for the data of a part of the labelled tangles, with intervals,
a source of labels and a source point over the plane at each parameter, deform the part by the
graphs over their planes with the heights of the straight path at the times of the vertices.  The
planes and the centres stay, so the source does, and the values follow all of the shears.  At the time zero the values are the graphs of
the straight members given by the frames, at the time one those of the models.

## Main definitions

* `TangleGeneral.Higher.FrameChoice S ax R`: frames and sources for the data.
* `TangleGeneral.Higher.FrameChoice.toGraphChoice`: the graphs at all times.
* `TangleGeneral.Higher.FrameChoice.straightStage`: **the deformation.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι]

section Graph

variable {l : ℕ} {kk kk' : Fin (k + (n + 1)) → ℕ}

/-- The labelled graph of a straight move at times of the vertices, with values following the
shears. -/
def frameGraph {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} (hF : IsStraightFrame R F) {ax : Fin (k + n)}
    {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J) (α : TwistAction k (n + 1) V)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre ρ.M s)
    (hU : ∀ s : ExtSimplex l, IsSourcePlane (F.plane s.1) ax
      (pathStart (markProj π V) (ρ.label ⟨(o s, s), ho s⟩))) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk l :=
  planeGraphLabelled hF.isPlaneField hF.contDiff_centre (hF.contDiff_timedHeight ax w) hJ α 0 ρ
    (sectionPoints _ o ho) fun q ↦ hU q.1.2

end Graph

/-- Frames of straight moves, intervals and sources of labels for the data of a part, which depend
on the simplices alone, are natural and keep the part at all times. -/
structure FrameChoice (S : SimplexData (Z : SSet)) (ax : Fin (k + n))
    (R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) where
  /-- The frame. -/
  frame : ∀ {L}, S.Data L → StraightFrame k n i L.unop.len
  /-- The intervals, which stay. -/
  intervals : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len
  /-- The family the labels come from. -/
  source : ∀ {L}, S.Data L → LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π V)) (fun a ↦ (d.unop a).len) L.unop.len
  /-- Its point at each parameter. -/
  point : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
  /-- It is a point of the family. -/
  point_mem : ∀ {L} (D : S.Data L) s, point D s ∈ fibre (source D).M s
  /-- The hypotheses of straight moves. -/
  isStraightFrame : ∀ {L} (D : S.Data L), IsStraightFrame (R D) (frame D)
  /-- The action by which the values follow the shears. -/
  action : TwistAction k (n + 1) V
  /-- The source planes lie over the planes. -/
  isSource : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    IsSourcePlane ((frame D).plane s.1) ax
      (pathStart (markProj π V) ((source D).label ⟨(point D s, s), point_mem D s⟩))
  /-- The graphs are placed at all times. -/
  placed : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (frame D).centre (frame D).plane ((frame D).timedHeight ax w) (intervals D)
  /-- The labelled graphs stay in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    frameGraph (isStraightFrame D) (placed w D) action (source D) (point D) (point_mem D) (isSource D) ∈
      Z.obj L
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    intervals D = intervals D' ∧ source D = source D' ∧ ∀ s : ExtSimplex L.unop.len,
      point D s = point D' s ∧ (frame D).fixed s.1 = (frame D').fixed s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    intervals (S.comap f D) = (fun a ↦ (intervals D a).spatial f.unop.toOrderHom) ∧
      source (S.comap f D) = (source D).spatial f.unop.toOrderHom ∧
        ∀ s : ExtSimplex L'.unop.len,
          point (S.comap f D) s = point D (ExtSimplex.map f.unop.toOrderHom s) ∧
            (frame (S.comap f D)).fixed s.1 =
              (frame D).fixed (ExtSimplex.map f.unop.toOrderHom s).1

namespace FrameChoice

variable {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)

/-- **The graphs of the straight path.** -/
def toGraphChoice : GraphChoice S ax where
  intervals _ D := C.intervals D
  centre _ D := (C.frame D).centre
  plane _ D := (C.frame D).plane
  height w D := (C.frame D).timedHeight ax w
  source _ := C.source
  point := C.point
  point_mem _ := C.point_mem
  isPlaneField _ D := (C.isStraightFrame D).isPlaneField
  contDiff_centre _ D := (C.isStraightFrame D).contDiff_centre
  contDiff_height w D := (C.isStraightFrame D).contDiff_timedHeight ax w
  placed := C.placed
  action := C.action
  share _ _ := 0
  isSource _ := C.isSource
  mem := C.mem
  share_congr _ _ _ _ := rfl
  share_natural _ _ _ _ := rfl
  congr w D D' h := by
    obtain ⟨hI, hs, hp⟩ := C.congr h
    exact ⟨hI, hs, fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2,
      StraightFrame.timedHeight_congr (hp s).2 rfl ax⟩⟩
  natural f w D := by
    obtain ⟨hI, hs, hp⟩ := C.natural f D
    exact ⟨hI, hs, fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2,
      StraightFrame.timedHeight_congr (hp s).2
        (congrArg (fun a ↦ 1 - a) (congrFun (acrossScale_pushforward w _) s.1)) ax⟩⟩

/-- **The straight stage.** -/
def straightStage : S.Stage :=
  C.toGraphChoice.stage

end FrameChoice

end TangleGeneral.Higher
