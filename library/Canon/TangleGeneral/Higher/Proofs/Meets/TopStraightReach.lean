import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# The straight move at the top axis starts at normalised ends

At the top axis the height of a frame from a framing of the plane is read on the plane alone: at
the time zero it is the profile and the given form.  So graphs chosen for data over the planes and
centres of such frames, with these heights on the planes and the labels of their sources, are the
graphs of the frames at the time zero; there only the fixed vectors of the maps onto the planes
matter.

## Main results

* `TangleGeneral.Higher.GraphChoice.graph_eq_frameGraph`: graphs with the heights of frames on
  the planes are the graphs of the frames.
* `TangleGeneral.Higher.GraphChoice.graph_eq_topFrameGraph`: **those of frames at the top axis.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- Graphs over the same planes with the same heights on them are the same, whatever the maps onto
the planes. -/
theorem planeGraphSet_congr {k n l : ℕ} {kk : Fin (k + (n + 1)) → ℕ}
    {c c' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
    {P P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h h' : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
    (hcc : ∀ s : ExtSimplex l, c s.1 = c' s.1)
    (hPP : ∀ (s : ExtSimplex l) y, P s.1 y = y ↔ P' s.1 y = y)
    (hhh : ∀ y (s : ExtSimplex l), P' s.1 (y - c' s.1) = y - c' s.1 → h (y, s.1) = h' (y, s.1)) :
    planeGraphSet c P h J = planeGraphSet c' P' h' J := by
  ext x
  simp only [planeGraphSet, mem_ofPred_eq, hcc, hPP]
  exact ⟨fun ⟨hJ, hp, he⟩ ↦ ⟨hJ, hp, he.trans (hhh _ _ hp)⟩,
    fun ⟨hJ, hp, he⟩ ↦ ⟨hJ, hp, he.trans (hhh _ _ hp).symm⟩⟩

section Join

variable {k n i : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {S : SimplexData (Z : SSet)} {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}

/-- **Graphs with the heights of frames on their planes are the graphs of the frames**, when they
take the labels of the sources without shear. -/
theorem GraphChoice.graph_eq_frameGraph (G : GraphChoice S ax) (C : FrameChoice S ax R)
    {L : SimplexCategoryᵒᵖ} (w w' : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hI : G.intervals w D = C.intervals D) (hsource : G.source w D = C.source D)
    (hpoint : ∀ s, G.point D s = C.point D s) (haction : G.action = C.action)
    (hshare : G.share w D = 0)
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre w D s.1 = (C.frame D).centre s.1)
    (hplane : ∀ (s : ExtSimplex L.unop.len) y,
      G.plane w D s.1 y = y ↔ (C.frame D).plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len),
      (C.frame D).plane s.1 (y - (C.frame D).centre s.1) = y - (C.frame D).centre s.1 →
        G.height w D (y, s.1) = (C.frame D).timedHeight ax w' (y, s.1)) :
    G.graph w D = C.toGraphChoice.graph w' D := by
  refine Subtype.ext ((planeGraphLabelled_congr (hU := fun q ↦ G.isSource w D q.1.2)
    (hP' := (C.isStraightFrame D).isPlaneField) (hc' := (C.isStraightFrame D).contDiff_centre)
    (hh' := (C.isStraightFrame D).contDiff_timedHeight ax w') (hJ' := C.placed w' D)
    (ho' := C.point_mem D) (hU' := fun q ↦ C.isSource D q.1.2) (PBordSimplex.ext hI ?_) hsource
    (ContinuousMap.ext hpoint) hshare).trans ?_)
  · show planeGraphSet _ _ _ _ = planeGraphSet _ _ _ _
    exact (congrArg (planeGraphSet _ _ _) hI).trans (planeGraphSet_congr hcentre hplane hheight)
  · rw [haction]
    rfl

end Join

section Top

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1 + 1))} {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1 + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] {S : SimplexData (Z : SSet)} {ax : Fin (k + (n + 1))}
  {R₀ : ι → Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ}
  {F : ∀ {L}, S.Data L → TopFields k (n + 1) n L.unop.len}
  (C : FrameChoice S ax fun D ↦ (F D).readSlopes R₀)
  (hF : ∀ {L} (D : S.Data L), IsTopFields R₀ (F D))
  (hframe : ∀ {L} (D : S.Data L), C.frame D = (F D).frame R₀)
include hF hframe

/-- **Graphs with the profiles and forms of frames at the top axis on the planes are the graphs
of the frames at the time zero.** -/
theorem GraphChoice.graph_eq_topFrameGraph (G : GraphChoice S ax) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hI : G.intervals w D = C.intervals D) (hsource : G.source w D = C.source D)
    (hpoint : ∀ s, G.point D s = C.point D s) (haction : G.action = C.action)
    (hshare : G.share w D = 0)
    (hcentre : ∀ s : ExtSimplex L.unop.len, G.centre w D s.1 = (F D).centre s.1)
    (hplane : ∀ (s : ExtSimplex L.unop.len) y, G.plane w D s.1 y = y ↔ (F D).plane s.1 y = y)
    (hheight : ∀ y (s : ExtSimplex L.unop.len) z, y - (F D).centre s.1 = (F D).framing s.1 *ᵥ z →
      G.height w D (y, s.1) = (F D).profile (y ax, s.1) + 1 / 2 *
        (((F D).framing s.1 *ᵥ z) ⬝ᵥ (F D).hessian s.1 *ᵥ ((F D).framing s.1 *ᵥ z))) :
    G.graph w D = C.toGraphChoice.graph (fun _ ↦ 0) D := by
  refine G.graph_eq_frameGraph C w _ D hI hsource hpoint haction hshare
    (fun s ↦ by rw [hframe]; exact hcentre s) (fun s y ↦ by rw [hframe]; exact hplane s y)
    fun y s hy ↦ ?_
  rw [hframe] at hy ⊢
  obtain ⟨z, hz⟩ := (hF D).exists_framing_eq s hy
  exact (hheight y s z hz.symm).trans ((hF D).timedHeight_frame_zero ax s hz.symm).symm

end Top

end TangleGeneral.Higher

end
