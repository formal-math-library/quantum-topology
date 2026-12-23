import Canon.TangleGeneral.Higher.Proofs.Birth.DualMove
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# The stage of a move to another framing and product

Ends of moves of dual framings chosen for the data of a part of the labelled tangles, with
intervals, a source of labels and a source point over the plane at each parameter, deform the part
by the graphs with the heights of the fields at the times of the vertices.  At the time zero these
are the straight members of the starts, at the time one the models of the ends.

## Main definitions

* `TangleGeneral.Higher.DualEnds.timedFrame`: the frame at times of the vertices.
* `TangleGeneral.Higher.DualChoice S ax R₀ a₀`: ends and sources for the data.
* `TangleGeneral.Higher.DualChoice.toGraphChoice`: the graphs at all times.
* `TangleGeneral.Higher.DualChoice.dualStage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.DualChoice.height_zero`, `height_one`: the heights at both ends.
* `TangleGeneral.Higher.DualChoice.toSimplex_dualStage`: its values.
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ}

namespace DualEnds

variable {ι : Type*} [Fintype ι] {l : ℕ}

/-- **The frame of the fields at times of the vertices.** -/
def timedFrame (D : DualEnds k n i l) (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι)
    (w : Fin (l + 1) → ℝ) : StraightFrame k n i l :=
  (D.fieldsAt (StraightFrame.moveTime w) R₀ a₀).frame

/-- These times are smooth. -/
theorem contDiff_moveTime (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (StraightFrame.moveTime w) :=
  contDiff_const.sub (contDiff_acrossScale w)

end DualEnds

/-- **The timed frames are those of straight moves.** -/
theorem IsDualEnds.isStraightFrame_timedFrame {ι : Type*} [Fintype ι] {l : ℕ}
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
    (h : IsDualEnds R₀ a₀ D) (w : Fin (l + 1) → ℝ) :
    IsStraightFrame ((D.fieldsAt (StraightFrame.moveTime w) R₀ a₀).readSlopes R₀)
      (D.timedFrame R₀ a₀ w) :=
  (h.isDualFields_fieldsAt _ (DualEnds.contDiff_moveTime w)).isStraightFrame_frame

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι]

/-- **The labelled graph of a move** at times of the vertices. -/
def dualGraph {l : ℕ} {kk kk' : Fin (k + (n + 1)) → ℕ}
    {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} {D : DualEnds k n i l}
    (h : IsDualEnds R₀ a₀ D) {ax : Fin (k + n)} {w : Fin (l + 1) → ℝ}
    {J : ∀ a, IntSimplex (kk a) l} (α : TwistAction k (n + 1) V)
    (hJ : IsPlanePlaced (D.timedFrame R₀ a₀ w).centre (D.timedFrame R₀ a₀ w).plane
      ((D.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ s, o s ∈ fibre ρ.M s)
    (hU : ∀ s : ExtSimplex l, IsSourcePlane (D.plane s.1) ax
      (pathStart (markProj π V) (ρ.label ⟨(o s, s), ho s⟩))) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk l :=
  frameGraph (h.isStraightFrame_timedFrame w) hJ α ρ o ho hU

/-- Ends of moves of dual framings, intervals and sources of labels for the data of a part, which
depend on the simplices alone, are natural and keep the part at all times. -/
structure DualChoice (S : SimplexData (Z : SSet)) (ax : Fin (k + n))
    (R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) (a₀ : ι) where
  /-- The ends. -/
  ends : ∀ {L}, S.Data L → DualEnds k n i L.unop.len
  /-- The intervals, which stay. -/
  intervals : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len
  /-- The family the labels come from at given times, the values moving with the framings. -/
  source : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L → LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π V)) (fun a ↦ (d.unop a).len) L.unop.len
  /-- Its point at each parameter. -/
  point : ∀ {L}, S.Data L →
    C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
  /-- It is a point of the family. -/
  point_mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) s,
    point D s ∈ fibre (source w D).M s
  /-- The hypotheses on the ends. -/
  isDualEnds : ∀ {L} (D : S.Data L), IsDualEnds R₀ a₀ (ends D)
  /-- The action by which the values follow the shears. -/
  action : TwistAction k (n + 1) V
  /-- The source planes lie over the planes. -/
  isSource : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) (s : ExtSimplex L.unop.len),
    IsSourcePlane ((ends D).plane s.1) ax
      (pathStart (markProj π V) ((source w D).label ⟨(point D s, s), point_mem w D s⟩))
  /-- The graphs are placed at all times. -/
  placed : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced ((ends D).timedFrame R₀ a₀ w).centre ((ends D).timedFrame R₀ a₀ w).plane
      (((ends D).timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) (intervals D)
  /-- The labelled graphs stay in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    dualGraph (isDualEnds D) action (placed w D) (source w D) (point D) (point_mem w D)
      (isSource w D) ∈
      Z.obj L
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    intervals D = intervals D' ∧ (∀ w, source w D = source w D') ∧ ∀ s : ExtSimplex L.unop.len,
      point D s = point D' s ∧ (ends D).fixed s.1 = (ends D').fixed s.1
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    intervals (S.comap f D) = (fun a ↦ (intervals D a).spatial f.unop.toOrderHom) ∧
      (∀ w, source (w ∘ f.unop.toOrderHom) (S.comap f D) =
        (source w D).spatial f.unop.toOrderHom) ∧
        ∀ s : ExtSimplex L'.unop.len,
          point (S.comap f D) s = point D (ExtSimplex.map f.unop.toOrderHom s) ∧
            (ends (S.comap f D)).fixed s.1 =
              (ends D).fixed (ExtSimplex.map f.unop.toOrderHom s).1

namespace DualChoice

variable {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι} (C : DualChoice S ax R₀ a₀)

/-- **The graphs at the times of the vertices.** -/
def toGraphChoice : GraphChoice S ax where
  intervals _ D := C.intervals D
  centre _ D := (C.ends D).centre
  plane _ D := (C.ends D).plane
  height w D := ((C.ends D).timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0
  source := C.source
  point := C.point
  point_mem := C.point_mem
  isPlaneField _ D := (C.isDualEnds D).isPlaneField
  contDiff_centre _ D := (C.isDualEnds D).contDiff_centre
  contDiff_height w D := ((C.isDualEnds D).isStraightFrame_timedFrame w).contDiff_timedHeight ax _
  placed := C.placed
  action := C.action
  share _ _ := 0
  isSource := C.isSource
  mem := C.mem
  share_congr _ _ _ _ := rfl
  share_natural _ _ _ _ := rfl
  congr w D D' h := by
    obtain ⟨hI, hs, hp⟩ := C.congr h
    exact ⟨hI, hs w, fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2,
      StraightFrame.timedHeight_congr (DualEnds.fieldsAt_congr _ _ _ _ (hp s).2 rfl) rfl ax⟩⟩
  natural f w D := by
    obtain ⟨hI, hs, hp⟩ := C.natural f D
    refine ⟨hI, hs w, fun s ↦ ⟨(hp s).1, congrArg (fun G ↦ G.centre 0) (hp s).2,
      congrArg (fun G ↦ G.plane 0) (hp s).2,
      StraightFrame.timedHeight_congr
        (DualEnds.fieldsAt_congr _ _ _ _ (hp s).2
          (congrArg (fun a ↦ 1 - a) (congrFun (acrossScale_pushforward w _) s.1))) ?_ ax⟩⟩
    simp [StraightFrame.moveTime, acrossScale_zero]

/-- **The stage of the move.** -/
def dualStage : S.Stage :=
  C.toGraphChoice.stage

/-- Its values are the graphs. -/
theorem toSimplex_dualStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) : S.toSimplex (C.dualStage.deform w D) = C.toGraphChoice.graph w D :=
  C.toGraphChoice.toSimplex_stage w D

/-- **At the time zero the heights are those of the starts.** -/
theorem height_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + n) → ℝ) :
    let E := C.ends D
    let z := y - E.centre s.1
    let r := z - (E.startFraming s.1 * E.startRows s.1) *ᵥ z
    let B := E.startRows s.1
    C.toGraphChoice.height (fun _ ↦ 0) D (y, s.1) = E.startProfile (y ax, s.1) +
      E.startFactor s.1 / 2 * (r ⬝ᵥ E.startProduct s.1 *ᵥ r - E.startShare s.1 * slopeScale
          (fun a ↦ R₀ a * orthoBasis (E.startProduct s.1))
          (E.startRows s.1 * orthoBasis (E.startProduct s.1)) *
        (B *ᵥ z ⬝ᵥ B *ᵥ z - (B *ᵥ z) (Fin.last i) * (B *ᵥ z) (Fin.last i))) :=
  (C.isDualEnds D).timedHeight_zero _ (DualEnds.contDiff_moveTime _)
    (by simp [StraightFrame.moveTime, acrossScale_zero]) ax y

/-- **At the time one they are those of the ends.** -/
theorem height_one {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (y : Fin (k + n) → ℝ) :
    let E := C.ends D
    let z := y - E.centre s.1
    let B := dualRows (R₀ a₀) (E.endFraming s.1)
    let r := z - (E.endFraming s.1 * B) *ᵥ z
    C.toGraphChoice.height (fun _ ↦ 1) D (y, s.1) = E.endProfile (y ax, s.1) +
      E.endFactor s.1 / 2 * (r ⬝ᵥ E.endProduct s.1 *ᵥ r - E.endScale s.1 *
        (B *ᵥ z ⬝ᵥ B *ᵥ z - (B *ᵥ z) (Fin.last i) * (B *ᵥ z) (Fin.last i))) :=
  (C.isDualEnds D).timedHeight_one _ (DualEnds.contDiff_moveTime _)
    (by simp [StraightFrame.moveTime, acrossScale_one]) ax y

end DualChoice

end TangleGeneral.Higher

end
