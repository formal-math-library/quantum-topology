import Canon.TangleGeneral.Generation.Proofs.Arc.Stages
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphStage
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelGraph

/-!
# From the labels of graphs to those of models

When the graphs with moved labels at the end of a deformation through graphs stay in the part, two
deformations follow it.  The first keeps the bordisms and
moves the labels until each is the turn of the source plane onto the horizontal plane, pushed by
the differential of the height, so that at horizontal points the label is this turn.  The second
lets the turn wait at its start for half of the time, as the turns of restarted frames do.

## Main definitions

* `TangleGeneral.Higher.GraphChoice.relabelStage`: **the deformation of the labels.**
* `TangleGeneral.Higher.GraphChoice.waitStage`: **the waiting of the turns.**

## Main results

* `TangleGeneral.Higher.GraphChoice.relabelStage_zero`: it starts at the end of the graphs.
* `TangleGeneral.Higher.GraphChoice.relabelStage_one`: the waiting starts where it ends.
* `TangleGeneral.Higher.GraphChoice.toSimplex_waitStage`: the values of the waiting.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher.GraphChoice

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + n)} (C : GraphChoice S r)

variable {L : SimplexCategoryᵒᵖ}

/-- The graph at the end with moved labels. -/
def relabelled (D : S.Data L) (a b : C(ExtSimplex L.unop.len, ℝ)) (hb : ∀ s, 0 ≤ b s) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  relabelledGraph r (C.isPlaneField (fun _ ↦ 1) D) (C.contDiff_centre (fun _ ↦ 1) D)
    (C.contDiff_height (fun _ ↦ 1) D) (C.placed (fun _ ↦ 1) D) (C.source (fun _ ↦ 1) D) (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource (fun _ ↦ 1) D) a b hb

/-- **The relabelled graphs stay in the part.** -/
def RelabelMem : Prop :=
  ∀ {L : SimplexCategoryᵒᵖ} (D : S.Data L) (a b : C(ExtSimplex L.unop.len, ℝ))
    (hb : ∀ s, 0 ≤ b s), C.relabelled D a b hb ∈ Z.obj L

variable (hmem : C.RelabelMem)

/-- The time of a stage, continuously. -/
def timeShare (w : Fin (L.unop.len + 1) → ℝ) : C(ExtSimplex L.unop.len, ℝ) :=
  ⟨ExtSimplex.stepTime w, (isSmooth_stepTime w).continuous⟩

/-- The simplex of the moved labels. -/
def relabelledSimplex (D : S.Data L) (a b : C(ExtSimplex L.unop.len, ℝ)) (hb : ∀ s, 0 ≤ b s) :
    (Z : SSet).obj L :=
  ⟨C.relabelled D a b hb, hmem D a b hb⟩

/-- Equal data give equal simplices. -/
theorem relabelledSimplex_congr {D D' : S.Data L} (h : S.toSimplex D = S.toSimplex D')
    (a b : C(ExtSimplex L.unop.len, ℝ)) (hb : ∀ s, 0 ≤ b s) :
    C.relabelledSimplex hmem D a b hb = C.relabelledSimplex hmem D' a b hb := by
  obtain ⟨hI, hs, hp⟩ := C.congr (fun _ ↦ 1) h
  exact Subtype.ext <| relabelledGraph_congr r (C.isPlaneField (fun _ ↦ 1) D)
    (C.contDiff_centre _ D) (C.contDiff_height _ D) (C.placed _ D) (C.source (fun _ ↦ 1) D)
    (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource _ D) a b hb
    (hU' := C.isSource _ D')
    (planeGraphBordism_congr _ _ _ _ _ _ _ _ (fun s ↦ (hp s).2.1) (fun s ↦ (hp s).2.2.1)
      (fun y s ↦ (hp s).2.2.2 y) hI) hs (fun s ↦ (hp s).1) (fun s ↦ (hp s).2.2.1)
    fun y s ↦ (hp s).2.2.2 y

/-- The simplices commute with maps of vertices. -/
theorem relabelledSimplex_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (D : S.Data L)
    (a b : C(ExtSimplex L.unop.len, ℝ)) (hb : ∀ s, 0 ≤ b s)
    (a' b' : C(ExtSimplex L'.unop.len, ℝ)) (hb' : ∀ s, 0 ≤ b' s)
    (ha : ∀ s, a' s = a (ExtSimplex.map f.unop.toOrderHom s))
    (hbb : ∀ s, b' s = b (ExtSimplex.map f.unop.toOrderHom s)) :
    C.relabelledSimplex hmem (S.comap f D) a' b' hb' =
      (Z : SSet).map f (C.relabelledSimplex hmem D a b hb) := by
  obtain ⟨hI, hs, hp⟩ := C.natural f (fun _ ↦ 1) D
  exact Subtype.ext <| relabelledGraph_spatial r (C.isPlaneField (fun _ ↦ 1) D)
    (C.contDiff_centre _ D) (C.contDiff_height _ D) (C.placed _ D) (C.source (fun _ ↦ 1) D)
    (C.point D)
    (C.point_mem (fun _ ↦ 1) D) (C.isSource _ D) a b hb
    (hU₁ := C.isSource _ (S.comap f D)) (hb₁ := hb')
    f.unop.toOrderHom
    (planeGraphBordism_spatial _ _ _ _ _ _ _ _ f.unop.toOrderHom (fun s ↦ (hp s).2.1)
      (fun s ↦ (hp s).2.2.1) (fun y s ↦ (hp s).2.2.2 y) hI) hs (fun s ↦ (hp s).1)
    (fun s ↦ (hp s).2.2.1) (fun y s ↦ (hp s).2.2.2 y) ha hbb

/-- **The labels move to those of models**, without waiting. -/
def relabelStage : S.Stage where
  deform w D := S.choose (C.relabelledSimplex hmem D (timeShare w) 0 fun _ ↦ le_rfl)
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.relabelledSimplex_congr hmem h _ _ _
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.relabelledSimplex_natural hmem f D _ _ _ _ _ _
      (fun s ↦ (ExtSimplex.stepTime_map _ w s).symm) fun _ ↦ rfl

/-- **The turns wait.** -/
def waitStage : S.Stage where
  deform w D := S.choose (C.relabelledSimplex hmem D 1 (timeShare w)
    fun s ↦ (stepTime_mem w s).1)
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.relabelledSimplex_congr hmem h _ _ _
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.relabelledSimplex_natural hmem f D _ _ _ _ _ _
      (fun _ ↦ rfl) fun s ↦ (ExtSimplex.stepTime_map _ w s).symm

/-- **It starts at the end of the graphs**, when their values stay there. -/
theorem relabelStage_zero (D : S.Data L) (hshare : ∀ s, C.share (fun _ ↦ 1) D s = 1) :
    S.toSimplex ((C.relabelStage hmem).deform (fun _ ↦ 0) D) =
      C.graph (fun _ ↦ 1) D :=
  (S.toSimplex_choose _).trans <| Subtype.ext <|
    relabelledGraph_zero r _ _ _ _ _ _ _ (C.isSource (fun _ ↦ 1) D) _ _ (fun _ ↦ le_rfl)
      C.action hshare (fun s ↦ ExtSimplex.stepTime_zero s) fun _ ↦ rfl

/-- **The waiting starts where it ends.** -/
theorem relabelStage_one (D : S.Data L) :
    S.toSimplex ((C.relabelStage hmem).deform (fun _ ↦ 1) D) =
      S.toSimplex ((C.waitStage hmem).deform (fun _ ↦ 0) D) := by
  refine (S.toSimplex_choose _).trans (Eq.trans ?_ (S.toSimplex_choose _).symm)
  have e₁ : (timeShare fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) = 1 :=
    ContinuousMap.ext fun s ↦ ExtSimplex.stepTime_one s
  have e₀ : (timeShare fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) = 0 :=
    ContinuousMap.ext fun s ↦ ExtSimplex.stepTime_zero s
  simp only [e₀, e₁]

/-- **The values of the waiting.** -/
theorem toSimplex_waitStage (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (S.toSimplex ((C.waitStage hmem).deform w D)).1 =
      C.relabelled D 1 (timeShare w) fun s ↦ (stepTime_mem w s).1 :=
  congrArg Subtype.val (S.toSimplex_choose _)

end TangleGeneral.Higher.GraphChoice

end
