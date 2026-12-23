import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.OutKeep

/-!
# Walls out as a stage

Graphs of straight members chosen for data, held at the time zero, deform by natural moves of
their intervals when they stay placed and in the part; with the intervals ending at those of the
choice this joins on to its deformation.  For the moves out to walls the graphs are between walls
on the whole way, so placed.

## Main definitions

* `TangleGeneral.Higher.IntervalMove C`: natural moves of the intervals of graphs at the start.
* `TangleGeneral.Higher.IntervalMove.toGraphChoice`: the deformation.

## Main results

* `TangleGeneral.Higher.IntervalMove.toSimplex_stage_zero`, `_one`: its two ends.
* `TangleGeneral.Higher.IsStraightFrame.isPlanePlaced_wallsOut`: **the graphs are placed on the way
  out.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Stage

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)}

/-- Natural moves of the intervals of chosen graphs at the time zero which keep them placed and in
the part. -/
structure IntervalMove (C : GraphChoice S r) where
  /-- The intervals at given times. -/
  intervals : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len
  /-- The graphs are placed. -/
  placed : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    IsPlanePlaced (C.centre (fun _ ↦ 0) D) (C.plane (fun _ ↦ 0) D) (C.height (fun _ ↦ 0) D)
      (intervals w D)
  /-- They are in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    planeGraphLabelled (C.isPlaneField _ D) (C.contDiff_centre _ D) (C.contDiff_height _ D)
      (placed w D) C.action (C.share (fun _ ↦ 0) D) (C.source (fun _ ↦ 0) D)
      (sectionPoints _ (C.point D) (C.point_mem (fun _ ↦ 0) D))
      (fun q ↦ C.isSource (fun _ ↦ 0) D q.1.2) ∈ Z.obj L
  /-- They depend on the simplices alone. -/
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → intervals w D = intervals w D'
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    intervals (w ∘ f.unop.toOrderHom) (S.comap f D) =
      fun i ↦ (intervals w D i).spatial f.unop.toOrderHom

namespace IntervalMove

variable {C : GraphChoice S r} (M : IntervalMove C)

/-- **The graphs over the moving intervals.** -/
def toGraphChoice : GraphChoice S r where
  intervals := M.intervals
  centre _ D := C.centre (fun _ ↦ 0) D
  plane _ D := C.plane (fun _ ↦ 0) D
  height _ D := C.height (fun _ ↦ 0) D
  source _ D := C.source (fun _ ↦ 0) D
  point := C.point
  point_mem _ D := C.point_mem (fun _ ↦ 0) D
  isPlaneField _ D := C.isPlaneField _ D
  contDiff_centre _ D := C.contDiff_centre _ D
  contDiff_height _ D := C.contDiff_height _ D
  placed := M.placed
  action := C.action
  share _ D := C.share (fun _ ↦ 0) D
  isSource _ D := C.isSource _ D
  mem := M.mem
  share_congr := fun _ _ _ h ↦ C.share_congr _ h
  share_natural := fun f _ D ↦ C.share_natural f (fun _ ↦ 0) D
  congr := fun w _ _ h ↦
    ⟨M.congr w h, (C.congr (fun _ ↦ 0) h).2⟩
  natural := fun f w D ↦
    ⟨M.natural f w D, (C.natural f (fun _ ↦ 0) D).2⟩

/-- **It starts at the data** whose simplices are the graphs over the intervals at the start. -/
theorem toSimplex_stage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (h : S.toSimplex D = M.toGraphChoice.graph (fun _ ↦ 0) D) :
    S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 0) D) = S.toSimplex D :=
  (M.toGraphChoice.toSimplex_stage _ D).trans h.symm

/-- **It ends at the start of the choice** when the intervals end at its intervals. -/
theorem toSimplex_stage_one {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (h : M.intervals (fun _ ↦ 1) D = C.intervals (fun _ ↦ 0) D) :
    S.toSimplex (M.toGraphChoice.stage.deform (fun _ ↦ 1) D) = C.graph (fun _ ↦ 0) D := by
  rw [GraphChoice.toSimplex_stage]
  exact Subtype.ext <| planeGraphLabelled_congr
    (hU := fun q ↦ C.isSource (fun _ ↦ 0) D q.1.2) (hU' := fun q ↦ C.isSource (fun _ ↦ 0) D q.1.2)
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) h)
    rfl rfl rfl

end IntervalMove

end Stage

namespace IsStraightFrame

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι]
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} {R : (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {ax : Fin (k + n)}
  {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
  {c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ}
  {W : AxisWindow (ExtSimplex L.unop.len)} {N M : ExtSimplex L.unop.len → ℝ}
  (hN : ExtSimplex.IsSmooth N) (hM : ExtSimplex.IsSmooth M) (hN₀ : ∀ s, 0 ≤ N s)
  (hM₀ : ∀ s, 0 ≤ M s) (w : Fin (L.unop.len + 1) → ℝ)

/-- **The graphs are placed on the way out**, when at the start the member of each parameter is
between walls within the window and the numbers are far for the straight move. -/
theorem isPlanePlaced_wallsOut (h : IsStraightFrame R F) (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
    (hC : CoversBox p J W N M) (hs : IsSurrounded c J)
    (hfar : ∀ t, IsFar p (straightRestSign n i) (h.saddlePath hax hn hR hRc) W t (N t))
    (hstart : ∀ t,
      let M₀ := (h.saddlePath hax hn hR hRc).member (t, 0) (fun a b ↦ (J a).a b t)
        fun a b ↦ (J a).b b t
      IsWalledFold (outPlaces p c J hN hM hN₀ hM₀).side M₀ ∧
        ∃ B₀, IsWalled p (outPlaces p c J hN hM hN₀ hM₀).side B₀ M₀ ∧ W.left t ≤ B₀.left ∧
          B₀.right ≤ W.right t) :
    IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0)
      (outIntervals p (outPlaces p c J hN hM hN₀ hM₀) J w) :=
  h.isPlanePlaced_of_walled hax hn hR hRc (p := p) _ _ fun t τ hτ ↦ by
    obtain rfl : τ = 0 :=
      Subtype.ext (hτ.trans (by simp [StraightFrame.moveTime, acrossScale_zero]))
    obtain ⟨hF, B₀, h₀, hl, hr⟩ := hstart t
    obtain ⟨B, hB, hB'⟩ := (hfar t).exists_isWalled_out hN hM hN₀ hM₀ hC hs
      (h.isSaddle_saddlePath hax hn hR hp hRc) 0 h₀ hF ⟨hl, hr⟩ w
    exact ⟨_, B, hB, hB'⟩

end IsStraightFrame

end TangleGeneral.Higher
