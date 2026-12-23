import Canon.Other.Proofs.Skein.Marked.Relations
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.CompressedPlane

/-!
# A window at the centre of the marked disc

The compressed plane, with and without a quarter turn, is a planar window; it carries the axes to
the diameters.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.discSurface

open SmoothDisc MarkedSurface

variable {P : Finset SmoothDisc}

lemma isPlanarWindow_centerWindow (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1) :
    IsPlanarWindow (discSurface P) centerWindow := by
  refine ⟨fun v => contMDiffAt_of_plane ?_, fun a b h => compress_injective ?_,
    fun z => ⟨mem_interior_iff.2 ?_, centerWindow_mem hP z, ?_⟩⟩
  · rw [funext val_centerWindow (f := SmoothDisc.val ∘ centerWindow)]
    exact contDiff_compress.contDiffAt
  · simpa [val_centerWindow] using congrArg SmoothDisc.val h
  · rw [val_centerWindow]; exact norm_compress_lt z
  · refine isPositiveFrame_iff.2 ?_
    erw [mfderiv_centerWindow, mfderiv_centerWindow, cross_chartJac, cross_fderiv_compress]
    simp [cross]
    positivity

lemma isPlanarWindow_turnedWindow (hP : ∀ p ∈ P, ‖SmoothDisc.val p‖ = 1) :
    IsPlanarWindow (discSurface P) turnedWindow := by
  have he : SmoothDisc.val ∘ turnedWindow = compress ∘ quarterTurn :=
    funext fun v => val_centerWindow (quarterTurn v)
  refine ⟨fun v => contMDiffAt_of_plane ?_, fun a b h => ?_,
    fun z => ⟨mem_interior_iff.2 ?_, centerWindow_mem hP _, ?_⟩⟩
  · rw [he]
    exact contDiff_compress.contDiffAt.comp v quarterTurn.contDiff.contDiffAt
  · have h' : quarterTurn a = quarterTurn b :=
      compress_injective (by simpa [turnedWindow, val_centerWindow] using congrArg SmoothDisc.val h)
    rw [quarterTurn_apply, quarterTurn_apply] at h'
    exact plane_ext (by simpa using congrArg (fun v => v 1) h')
      (by simpa using congrArg (fun v => v 0) h')
  · rw [turnedWindow, val_centerWindow]; exact norm_compress_lt _
  · refine isPositiveFrame_iff.2 ?_
    erw [mfderiv_turnedWindow, mfderiv_turnedWindow, cross_chartJac, cross_fderiv_compress]
    simp [cross, quarterTurn_apply]
    positivity

end Canon.discSurface
