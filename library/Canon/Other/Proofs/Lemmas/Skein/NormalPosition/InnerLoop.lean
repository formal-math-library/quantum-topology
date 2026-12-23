import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.InnerCircle
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.FlatLoop

/-!
# Loops that meet no edge

A loop of an embedded diagram that meets no edge runs in one open face, so it bounds a disc.

## Main results

* `Canon.IdealTriangulation.isTrivialLoop_of_forall_notMem_skeleton`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {α : Tangle S.punctured}

/-- A loop of an embedded diagram off the edges is trivial. -/
theorem isTrivialLoop_of_forall_notMem_skeleton (hd : α.IsEmbeddedDiagram) {l : Fin α.numLoops}
    (h : ∀ t, α.strandShadow (.inl l) t ∉ T.skeleton) : α.IsTrivialLoop l := by
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    (isPreconnected_range (f := α.strandShadow (.inl l))
      (continuousOn_univ.1 (continuousOn_strandShadow (.inl l))))
    (range_nonempty _) (disjoint_left.2 fun _ ⟨t, ht⟩ => ht ▸ h t)
  obtain ⟨c, hc⟩ := hd.exists_curve l
  obtain ⟨g, hg, hgc⟩ := boundsDisc_of_mem_openFace c (T := T) (f := f) fun t =>
    hf ⟨t, (congrArg Subtype.val (hc t)).symm⟩
  exact ⟨g, hg, hgc.trans (congrArg range (funext hc))⟩

end Canon.IdealTriangulation

end
