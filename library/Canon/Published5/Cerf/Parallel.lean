/-
Parallels of the components of an attaching link.
-/
import Canon.Knot.Basic
import Canon.Published5.Cerf.AttachingLink

/-!
# Parallels of attaching links

A solid torus of an attaching link is the union of the parallels of its core, one for each point of
the disc.

## Main definitions

* `Published5.Cerf.AttachingLink.parallel`: the parallels of a component.
-/

open Manifold Metric
open scoped Manifold ContDiff

namespace Published5.Cerf.AttachingLink

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The curves on the solid tori of an attaching link that run along the cores are immersed. -/
theorem mfderiv_tube_ne_zero (L : AttachingLink M) (i : Fin L.numTubes) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun t => L.tube i (t, w)) t ≠ 0 := fun h => by
  have h' : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun t => L.tube i (t, w)) t = _ :=
    mfderiv_comp t ((L.isTubeFamily.contMDiff i).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [h, mfderiv_prod_left] at h'
  have := L.isTubeFamily.mfderiv_injective i t w hw
    ((congrArg (fun φ : ℝ →L[ℝ] _ => φ 1) h').symm.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst this : (1 : ℝ) = 0)

/-- The parallel of the component `i` of an attaching link at the point `w` of the closed unit disc:
the knot `t ↦ L.tube i (t, w)`, which is the component itself for `w = 0`. -/
def parallel (L : AttachingLink M) (i : Fin L.numTubes) (w : closedBall (0 : ℂ) 1) :
    Knot.Link (𝓡 4) M 1 where
  toFun _ t := L.tube i (t, w)
  contMDiff' _ := (L.isTubeFamily.contMDiff i).comp (contMDiff_id.prodMk contMDiff_const)
  periodic' _ t := L.isTubeFamily.periodic i t w
  mfderiv_ne_zero' _ := L.mfderiv_tube_ne_zero i (mem_closedBall_zero_iff.1 w.2)
  injective' _ _ s t h := ⟨Subsingleton.elim _ _,
    (L.isTubeFamily.injective i i s t w w (mem_closedBall_zero_iff.1 w.2)
      (mem_closedBall_zero_iff.1 w.2) h).2.2⟩

end Published5.Cerf.AttachingLink
