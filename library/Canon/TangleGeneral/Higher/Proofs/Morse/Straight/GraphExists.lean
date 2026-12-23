import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphCut
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowFrame

/-!
# Saddle graphs exist naturally

Let the families of a simplicial set be centred, with frames of the tangent planes at the centres
on which the rows take all values and with aligned Morse patches at the centres.  After smooth
choices of frames of the planes through the axes of the rows, of radii of graphs over them and of
radii at which these are cut off, which form a weak equivalence, the families have saddle graphs
which lift to them, naturally.

## Main definitions

* `TangleGeneral.Higher.SaddleSource.HasPatches`: patches at the centres.
* `TangleGeneral.Higher.SaddleSource.radiusMargins`, `cutMargins`: the two further choices.
* `TangleGeneral.Higher.SaddleSource.graphs`, `graphsProj`: the simplices with all choices.
* `TangleGeneral.Higher.SaddleSource.saddleGraph`, `saddleRadius`, `saddleNear`: what they give.

## Main results

* `TangleGeneral.Higher.SaddleSource.isWeakEquivalence_graphsProj`: choosing changes nothing.
* `TangleGeneral.Higher.SaddleSource.isLift_saddleGraph`: the graphs lift to the families.
* `TangleGeneral.Higher.SaddleSource.saddleGraph_map`, `saddleNear_map`: naturality.
-/

open CategoryTheory Opposite Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {X : SSet.{0}} {k n j : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- Saddle graphs with the same centres, frames and displacements are equal. -/
theorem SaddleGraph.eq_of_data {l : ℕ} {Γ Γ' : SaddleGraph k n j l} (hc : Γ.centre = Γ'.centre)
    (he : Γ.frame = Γ'.frame) (hr : Γ.rest = Γ'.rest) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases hc
  cases he
  cases hr
  rfl

namespace SaddleSource

variable (D : SaddleSource X k n j K)

/-- **The members have aligned Morse patches at the centres.** -/
def HasPatches : Prop :=
  ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : X.obj L) (s : ExtSimplex L.unop.len), ∃ B, D.centre x s ∈ B ∧
    HasMorsePatchOn (k := k) (n := n) j (timesSlice (k := k) (n := n) (D.family x).M s) B

/-- The chosen frames over a simplex. -/
abbrev chosenFrame {L : SimplexCategoryᵒᵖ} (w : D.frameMargins.marked.obj L) :
    ExtSimplex L.unop.len → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  fun t ↦ D.rowFrame t w

variable {L L' : SimplexCategoryᵒᵖ}

/-- The centres with the chosen frames. -/
theorem isFramedCentre (w : D.frameMargins.marked.obj L) :
    IsFramedCentre (D.family w.1.1) (D.centre w.1.1) (D.chosenFrame w) where
  smooth := (D.isCentred w.1.1).smooth
  mem := (D.isCentred w.1.1).mem
  smooth_frame := D.isSmooth_rowFrame w
  injective_frame t := D.injective_rowFrame t w
  transverse t _ hv h0 := D.eq_zero_of_coord_eq_zero t w hv h0

/-- The chosen frames pull back. -/
theorem chosenFrame_map (f : L ⟶ L') (w : D.frameMargins.marked.obj L) :
    D.chosenFrame (D.frameMargins.marked.map f w) =
      D.chosenFrame w ∘ ExtSimplex.map f.unop.toOrderHom :=
  funext fun t ↦ D.rowFrame_map w f t

/-- **The radii of the balls over which the members are graphs.** -/
def radiusMargins : SmoothMargins D.frameMargins.marked ℝ where
  Allows _ w s r :=
    0 < r ∧ ∃ δ, IsGraphBall (D.family w.1.1) (D.centre w.1.1) (D.chosenFrame w) s δ r
  map_iff _ _ f w s r := and_congr_right fun _ ↦ exists_congr fun δ ↦ by
    show IsGraphBall (D.family (X.map f w.1.1)) (D.centre (X.map f w.1.1))
      (D.chosenFrame (D.frameMargins.marked.map f w)) s δ r ↔ _
    rw [D.family_map, D.centre_map, D.chosenFrame_map]
    exact isGraphBall_spatial_iff _ _ _ f.unop.toOrderHom s δ r
  isOpen _ w := isOpen_iff_mem_nhds.2 fun q ⟨hq, δ, hb⟩ ↦ by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (show q ∈ _ from hq),
      (D.isFramedCentre w).eventually_isGraphBall hb hq.le] with p hp hp' using ⟨hp, δ, hp'⟩
  convex _ w s := (OrdConnected.convex ⟨fun a ha b hb r hr ↦
    ⟨ha.1.trans_le hr.1, hb.2.imp fun _ h ↦ h.mono hr.2⟩⟩)
  exists_allows _ w s := by
    obtain ⟨δ, r, hr, hb⟩ := (D.isFramedCentre w).exists_isGraphBall s
    exact ⟨r, hr, δ, hb⟩

variable {D} (hD : D.HasPatches)
include hD

/-- The centres with the chosen frames and radii. -/
theorem isSaddleChart (v : D.radiusMargins.marked.obj L) :
    IsSaddleChart j (D.family v.1.1.1.1) (D.centre v.1.1.1.1) (D.chosenFrame v.1.1) v.1.2 where
  toIsFramedCentre := D.isFramedCentre v.1.1
  horizontal := (D.isCentred v.1.1.1.1).horizontal
  frame_last t := D.rowFrame_last t v.1.1
  exists_row_axis t hj r hr :=
    D.exists_rowFrame_eq_axis t v.1.1 ⟨hj, by simpa using hr, by simp⟩
  exists_patch := hD v.1.1.1.1
  continuous_radius := ExtSimplex.IsSmooth.continuous v.2.1
  radius_pos s := (v.2.2 s).1
  exists_ball s := (v.2.2 s).2

/-- **The radii at which the graphs are cut off.** -/
def cutMargins : SmoothMargins D.radiusMargins.marked ℝ where
  Allows _ v s r :=
    IsCutRadius j (D.family v.1.1.1.1) (D.centre v.1.1.1.1) (D.chosenFrame v.1.1) v.1.2 s r
  map_iff _ _ f v s r := by
    show IsCutRadius j (D.family (X.map f v.1.1.1.1)) (D.centre (X.map f v.1.1.1.1))
      (D.chosenFrame (D.frameMargins.marked.map f v.1.1))
      (v.1.2 ∘ ExtSimplex.map f.unop.toOrderHom) s r ↔ _
    rw [D.family_map, D.centre_map, D.chosenFrame_map]
    exact isCutRadius_spatial_iff f.unop.toOrderHom s r
  isOpen _ v := (isSaddleChart hD v).isOpen_setOf_isCutRadius
  convex _ _ _ := (OrdConnected.convex ⟨fun _ ha _ hb _ hr ↦
    IsCutRadius.mono hb (ha.1.trans_le hr.1) hr.2⟩)
  exists_allows _ v s := (isSaddleChart hD v).exists_isCutRadius s

/-- The simplices with all choices. -/
abbrev graphs : SSet.{0} :=
  (cutMargins hD).marked

/-- The choices are forgotten. -/
def graphsProj : graphs hD ⟶ X :=
  (cutMargins hD).proj ≫ D.radiusMargins.proj ≫ D.frameMargins.proj

/-- **Choosing is a weak equivalence.** -/
theorem isWeakEquivalence_graphsProj : Canon.IsWeakEquivalence (graphsProj hD) :=
  (cutMargins hD).isWeakEquivalence_proj.comp
    (D.radiusMargins.isWeakEquivalence_proj.comp D.frameMargins.isWeakEquivalence_proj)

variable (z : (graphs hD).obj L)

/-- **The saddle graphs.** -/
def saddleGraph : SaddleGraph k n j L.unop.len :=
  (isSaddleChart hD z.1.1).cutGraph z.2.1 z.2.2

/-- Their radii. -/
def saddleRadius : ExtSimplex L.unop.len → ℝ :=
  z.1.2

/-- The neighbourhoods of the centres in which the families are the graphs. -/
def saddleNear : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len) :=
  graphNear (D.family z.1.1.1.1.1.1) (D.centre z.1.1.1.1.1.1) (D.chosenFrame z.1.1.1.1)
    z.1.1.1.2 z.1.2

/-- **The graphs lift to the families.** -/
theorem isLift_saddleGraph :
    (saddleGraph hD z).IsLift (D.family ((graphsProj hD).app L z)) (saddleRadius hD z)
      (saddleNear hD z) :=
  (isSaddleChart hD z.1.1).isLift_cutGraph z.2.1 z.2.2

/-- Their centres are those of the families. -/
theorem saddleGraph_centre :
    (saddleGraph hD z).centre = D.centre ((graphsProj hD).app L z) :=
  rfl

/-- The radii pull back. -/
theorem saddleRadius_map (f : L ⟶ L') :
    saddleRadius hD ((graphs hD).map f z) =
      saddleRadius hD z ∘ ExtSimplex.map f.unop.toOrderHom :=
  rfl

/-- **The graphs are natural.** -/
theorem saddleGraph_map (f : L ⟶ L') :
    saddleGraph hD ((graphs hD).map f z) = (saddleGraph hD z).spatial f.unop.toOrderHom := by
  have hc := D.centre_map f z.1.1.1.1.1.1
  have he := D.chosenFrame_map f z.1.1.1.1
  have hr : ∀ v t, (saddleGraph hD ((graphs hD).map f z)).rest v t =
      (saddleGraph hD z).rest v (ExtSimplex.map f.unop.toOrderHom t) := fun v t ↦ by
    show cutRest (D.family (X.map f z.1.1.1.1.1.1)) (D.centre (X.map f z.1.1.1.1.1.1))
      (D.chosenFrame (D.frameMargins.marked.map f z.1.1.1.1))
      (z.1.1.1.2 ∘ ExtSimplex.map f.unop.toOrderHom)
      (z.1.2 ∘ ExtSimplex.map f.unop.toOrderHom) v t = _
    rw [D.family_map, hc, he]
    exact cutRest_spatial f.unop.toOrderHom z.1.2 v t
  refine SaddleGraph.eq_of_data ?_ ?_ (funext fun v ↦ funext fun t ↦ hr v t)
  · exact hc
  · exact he

/-- **The neighbourhoods are natural.** -/
theorem saddleNear_map (f : L ⟶ L') :
    saddleNear hD ((graphs hD).map f z) =
      (fun q ↦ (q.1, ExtSimplex.map f.unop.toOrderHom q.2)) ⁻¹' saddleNear hD z := by
  show graphNear (D.family (X.map f z.1.1.1.1.1.1)) (D.centre (X.map f z.1.1.1.1.1.1))
    (D.chosenFrame (D.frameMargins.marked.map f z.1.1.1.1))
    (z.1.1.1.2 ∘ ExtSimplex.map f.unop.toOrderHom)
    (z.1.2 ∘ ExtSimplex.map f.unop.toOrderHom) = _
  rw [D.family_map, D.centre_map, D.chosenFrame_map]
  exact graphNear_spatial _ _ _ f.unop.toOrderHom _ _

end SaddleSource

end TangleGeneral.Higher
