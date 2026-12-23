import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducerEnd
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn

/-!
# The targets of walls in after a normalising zoom at the top axis

A natural zoom at the time one and parameters of a meet give natural intervals to move in to, those
of the starts in the slots of the data.  For the normalising zoom with scaled weights the shift in
the last time is the value at the inflection and the size there the cube of the radius.

## Main definitions

* `TangleGeneral.Higher.GraphZoom.meetTargets`: **the targets after a zoom.**

## Main results

* `TangleGeneral.Higher.FrameChoice.weightedZoom_last`: the zoom in the last time.
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Targets

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {π : C(W, Plane k (m + 1 + 1))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π V))).obj
    d).Subcomplex}
  {S : SimplexData (Z : SSet)} {r : Fin (k + (m + 1))} {C : GraphChoice S r} (G : GraphZoom C)
  (u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L)
  (hu : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → u D = u D')
  (hun : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    u (S.comap f D) = (meetFrameSet p g : SSet.{0}).map f (u D))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → slot D = slot D')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (D : S.Data L), slot (S.comap f D) = slot D)

/-- **The intervals of a meet to move in to after a zoom**, with its shifts and sizes at the time
one. -/
def GraphZoom.meetTargets : InTargets (n := m + 1) S d :=
  meetInTargets hone u hu hun slot hslot hslot' (fun D ↦ G.shift (fun _ ↦ 1) D)
    (fun D ↦ G.size (fun _ ↦ 1) D) (fun D ↦ G.contDiff_shift _ D) (fun D ↦ G.contDiff_size _ D)
    (fun D ↦ G.size_pos _ D) (fun h ↦ (G.congr _ h).2) fun f D ↦ (G.natural f (fun _ ↦ 1) D).2

end Targets

/-- **The normalising zoom in the last time**: to the value at the inflection by the cube of the
radius. -/
theorem FrameChoice.weightedZoom_last {k n i : ℕ} {X : Type} [TopologicalSpace X]
    {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex} {S : SimplexData (Z : SSet)}
    {ax : Fin (k + n)} {ι : Type} [Fintype ι]
    {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (C : FrameChoice S ax R)
    (hne : ∀ {L} (D : S.Data L) u,
      (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0)
    (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0) (K : CoordinateFactors k n S)
    (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
    (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len) :
    let G := (C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
    G.shift (fun _ ↦ 1) D s.1 (Fin.last (k + n)) = (C.frame D).endValue s.1 ∧
      G.size (fun _ ↦ 1) D s.1 (Fin.last (k + n)) =
        inflectionRadius ((C.frame D).endSlope s.1) ^ 3 := by
  constructor
  · simp [NormalNumbers.weightedZoom, NormalNumbers.shift, normalShift, FrameChoice.endNumbers]
  · simp [NormalNumbers.weightedZoom, NormalNumbers.weightedSize, normalSize, horizontalFactor,
      NormalNumbers.rampRadius, FrameChoice.endNumbers]

end TangleGeneral.Higher
