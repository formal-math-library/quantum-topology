/-
The rims of the standard surface are smooth curves.
-/
import Canon.Surface.Wajnryb.Proofs.Relations.Model

/-!
# The rims of the holes are smooth

* `Canon.StandardSurface.exists_smooth_rimCircle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation planeOrientation)

variable {g : ℕ}

/-- A rim is a smooth curve. -/
theorem exists_smooth_rimCircle (g k : ℕ) :
    ∃ a : SimpleClosedCurve (𝓡 2) (Surface g), a.range = rimCircle g k := by
  obtain ⟨e, he, hr, hs⟩ := exists_equatorBand (g := g) (holeAt g k)
  refine ⟨he.parallel 0, Subset.antisymm (range_subset_iff.2 fun x => ?_) fun p hp => ?_⟩
  · have hz : incl (e (x, 0)) 2 = 0 := sign_eq_zero_iff.1 (by rw [(hs x 0).1, sign_zero])
    exact ⟨hz, factor_eq_zero_of_mem_collar (hr ▸ mem_range_self _) hz⟩
  · obtain ⟨⟨x, t⟩, rfl⟩ : p ∈ range e := by
      rw [hr]
      exact ⟨by rw [hp.2]; norm_num, by simpa [hp.1] using collarWidth_pos⟩
    have ht : t = 0 := sign_eq_zero_iff.1 (by rw [← (hs x t).1, hp.1, sign_zero])
    exact ⟨x, show e (x, 0) = _ by simp [ht]⟩

end Canon.StandardSurface
