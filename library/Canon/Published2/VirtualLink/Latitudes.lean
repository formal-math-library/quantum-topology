/-
Trivial links in the thickened sphere.
-/
import Canon.Lemmas.Links2.VirtualLink.Latitude
import Canon.Lemmas.Links2.VirtualLink.ProductCurve
import Canon.Manifold.Orientation.Sphere
import Canon.Published2.VirtualLink.SurfaceLink
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Trivial links in the thickened sphere

Circles of different latitudes on the sphere are disjoint.  At one height in the thickened sphere
they form a trivial link; a single one, such as the equator, is the trivial knot.

## Main definitions

* `Published2.VirtualLink.latitudes c`: the link of the circles of the latitudes `c i`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.VirtualLink

/-- A **trivial link in the thickened sphere** `S² × [0, 1]`: the circles of the sphere at `n`
different latitudes `c i`, all at the height `1/2`.  With the one latitude `0` it is the equator, a
trivial knot.

See more: standard textbooks -/
def latitudes {n : ℕ} [NeZero n] (c : Fin n ↪ Set.Ioo (-1 : ℝ) 1) : Virtual.SurfaceLink :=
  haveI : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  ofConnected (by simp) (Manifold.sphereOrientation 2) (n := n)
    { toFun := fun i t => (latitude (c i) t, ⟨1 / 2, by norm_num, by norm_num⟩)
      contMDiff' := fun i => (contMDiff_latitude (c i)).prodMk contMDiff_const
      periodic' := fun i t => Prod.ext ((latitude_eq_iff _ _ _ _).2 ⟨rfl, by simp⟩) rfl
      mfderiv_ne_zero' := fun i t => mfderiv_prodMk_ne_zero_left
        ((contMDiff_latitude (c i)).mdifferentiableAt (by simp)) mdifferentiableAt_const
        (mfderiv_latitude_ne_zero (c i) t)
      injective' := fun i j s t h => by
        obtain ⟨h1, h2⟩ := (latitude_eq_iff _ _ _ _).1 (congrArg Prod.fst h)
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
        exact ⟨c.injective h1, k, by rw [hk, add_sub_cancel_left]⟩ }
    fun _ _ => ⟨by norm_num, by norm_num⟩

end Published2.VirtualLink
