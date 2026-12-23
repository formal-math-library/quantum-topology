import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ClassicalLimit.NormalWord
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Arc

/-!
# Pieces of a diagram that return to their side

A diagram is transverse to a triangulation when its shadow crosses every interior edge
transversally. A back piece is a part of a strand that runs across one face from a side back to
the same side; it is empty when the shadow has no point on the side between its ends.

## Main declarations

* `Canon.IdealTriangulation.IsTransverseTangle`
* `Canon.IdealTriangulation.IsPiece`
* `Canon.IdealTriangulation.IsBackPiece`
* `Canon.IdealTriangulation.IsEmptyBackPiece`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- The shadow of a strand of a tangle, as a path on the surface. -/
def Skein.Tangle.strandShadow (α : Tangle S.punctured) (c : Fin α.numLoops ⊕ Fin α.numArcs)
    (t : ℝ) : S.carrier :=
  (strandPos α c t : S.carrier)

namespace IdealTriangulation

variable (T : IdealTriangulation S) (α : Tangle S.punctured)

/-- The shadow of the tangle crosses each interior edge transversally. -/
def IsTransverseTangle : Prop :=
  ∀ c, ∀ t ∈ times c, ∀ e, (T.edge e).IsInterior → α.strandShadow c t ∈ (T.edge e).inner →
    T.CrossesTransversally (α.strandShadow c) t e

/-- Between the times `a` and `b`, at which it is on the edges, the strand `c` is the image of a
path `z` in the open triangle `f`. -/
structure IsPiece (c : Fin α.numLoops ⊕ Fin α.numArcs) (a b : ℝ) (f : Fin T.numFaces)
    (z : ℝ → EuclideanPlane) : Prop where
  lt : a < b
  left_mem : a ∈ times c
  right_mem : b ∈ times c
  left_mem_skeleton : α.strandShadow c a ∈ T.skeleton
  right_mem_skeleton : α.strandShadow c b ∈ T.skeleton
  continuousOn : ContinuousOn z (Icc a b)
  mapsTo : MapsTo z (Ioo a b) stdTriangleInterior
  face_eq : ∀ t ∈ Icc a b, T.face f (z t) = α.strandShadow c t

/-- A piece of the triangle `p.1` from the side `p.2` back to it. -/
structure IsBackPiece (c : Fin α.numLoops ⊕ Fin α.numArcs) (a b : ℝ)
    (p : Fin T.numFaces × Fin 3) (z : ℝ → EuclideanPlane) : Prop
    extends T.IsPiece α c a b p.1 z where
  left_side : z a ∈ stdTriangleSide p.2
  right_side : z b ∈ stdTriangleSide p.2

/-- A back piece such that no point of the shadow lies on its side between its ends. -/
def IsEmptyBackPiece (c : Fin α.numLoops ⊕ Fin α.numArcs) (a b : ℝ)
    (p : Fin T.numFaces × Fin 3) (z : ℝ → EuclideanPlane) : Prop :=
  T.IsBackPiece α c a b p z ∧
    ∀ w ∈ openSegment ℝ (z a) (z b), T.face p.1 w ∉ α.surfaceShadow

variable {T α}

/-- The times of a strand form a preconnected set. -/
lemma isPreconnected_times {n m : ℕ} (c : Fin n ⊕ Fin m) : IsPreconnected (times c) := by
  rcases c with i | i
  exacts [isPreconnected_univ, isPreconnected_Icc]

/-- The shadow of a strand is continuous on its times. -/
lemma continuousOn_strandShadow (c : Fin α.numLoops ⊕ Fin α.numArcs) :
    ContinuousOn (α.strandShadow c) (times c) :=
  continuous_subtype_val.comp_continuousOn (contMDiffOn_strandPos c).continuousOn

/-- The shadow of a strand misses the marked points. -/
lemma strandShadow_notMem_marked (c : Fin α.numLoops ⊕ Fin α.numArcs) (t : ℝ) :
    α.strandShadow c t ∉ S.marked :=
  (strandPos α c t).2

/-- The points of the shadow are the points of the strands. -/
lemma mem_surfaceShadow_iff {x : S.carrier} :
    x ∈ α.surfaceShadow ↔ ∃ c, ∃ t ∈ times c, α.strandShadow c t = x := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hw with hw | hw
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
      exact ⟨.inl i, t, mem_univ t, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
      exact ⟨.inr i, t, ht, rfl⟩
  · rintro ⟨c, t, ht, rfl⟩
    refine ⟨_, ⟨α.strands c t, ?_, rfl⟩, rfl⟩
    rcases c with i | i
    exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)]

/-- The ends of a back piece lie on the edge of its side. -/
lemma IsBackPiece.left_mem_inner {c : Fin α.numLoops ⊕ Fin α.numArcs} {a b : ℝ}
    {p : Fin T.numFaces × Fin 3} {z : ℝ → EuclideanPlane} (h : T.IsBackPiece α c a b p z) :
    α.strandShadow c a ∈ (T.edge (T.side p.1 p.2)).inner ∧
      α.strandShadow c b ∈ (T.edge (T.side p.1 p.2)).inner :=
  ⟨h.face_eq a (left_mem_Icc.2 h.lt.le) ▸ (T.face_side p.1 p.2).mapsTo h.left_side,
    h.face_eq b (right_mem_Icc.2 h.lt.le) ▸ (T.face_side p.1 p.2).mapsTo h.right_side⟩

/-- Inside, a back piece runs in the open face. -/
lemma IsBackPiece.mem_openFace {c : Fin α.numLoops ⊕ Fin α.numArcs} {a b : ℝ}
    {p : Fin T.numFaces × Fin 3} {z : ℝ → EuclideanPlane} (h : T.IsBackPiece α c a b p z)
    {t : ℝ} (ht : t ∈ Ioo a b) : α.strandShadow c t ∈ T.openFace p.1 :=
  ⟨z t, h.mapsTo ht, h.face_eq t (Ioo_subset_Icc_self ht)⟩

/-- Near an inner time the shadow of a strand is smooth. -/
lemma contMDiffAt_strandShadow {c : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}
    (ht : t ∈ innerTimes c) : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (α.strandShadow c) t :=
  contMDiff_subtype_val.contMDiffAt.comp t ((contMDiffOn_strandPos c).contMDiffAt
    (mem_of_superset ((isOpen_innerTimes c).mem_nhds ht) (innerTimes_subset_times c)))

/-- A time at which a strand is over an interior edge is an inner time. -/
lemma mem_innerTimes_of_isInterior {c : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}
    (ht : t ∈ times c) {e : Fin T.numEdges} (he : (T.edge e).IsInterior)
    (h : α.strandShadow c t ∈ (T.edge e).inner) : t ∈ innerTimes c :=
  α.isTangle_strands.mem_innerTimes ht
    ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 (he h))

/-- At each crossing with an interior edge a strand passes from side to side. -/
lemma IsTransverseTangle.crossesAt (h : T.IsTransverseTangle α)
    {c : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ} (ht : t ∈ times c) {e : Fin T.numEdges}
    (he : (T.edge e).IsInterior) (hm : α.strandShadow c t ∈ (T.edge e).inner) :
    T.CrossesAt (α.strandShadow c) t := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e := T.exists_side_eq e
  exact crossesAt_of_crossesTransversally
    ((contMDiffAt_strandShadow (mem_innerTimes_of_isInterior ht he hm)).of_le (by simp)) he
    (h c t ht _ he hm)

end IdealTriangulation

end Canon

end
