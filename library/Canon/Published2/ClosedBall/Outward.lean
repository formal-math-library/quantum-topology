/-
The outward normal in front of the frames of the unit sphere.
-/
import Canon.Lemmas.Links2.Manifold.ClosedBallFrames
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames
import Canon.Published2.OrientedFrames.Principal

/-!
# The unit sphere as the boundary of the closed unit ball

A positively oriented frame of the unit sphere becomes one of the closed unit ball by putting the
outward normal in front.  Along this map of frames a spin structure of the ball gives one of the
sphere.

## Main definitions

* `Published2.ClosedBall.outwardFrame n`: the map of frames.
* `Published2.ClosedBall.boundarySpin σ`: the spin structure of the sphere.
-/

open scoped Manifold
open Manifold Module Published2.OrientedFrames

noncomputable section

namespace Published2.ClosedBall

/-- The **outward normal first** map from the oriented frame bundle of the unit sphere `Sⁿ` to the
one of the closed unit ball of `ℝⁿ⁺¹`.  It sends a positively oriented frame `(v₁, …, vₙ)` of the
sphere at the point `x` to the frame `(ν, v₁, …, vₙ)` of the ball at `x`, where `ν` is the outward
normal, the tangent vector at `x` with coordinates `x`.

See more: standard textbooks -/
def outwardFrame (n : ℕ) :
    C(OrientedFrameBundle (sphereOrientation n), OrientedFrameBundle (orientation (n + 1))) where
  toFun p := ⟨(ofSphere (projection _ p), fun i =>
    outwardVectors p (finCongr finrank_euclideanSpace_fin i)), isOrientedFrame_outwardVectors p⟩
  continuous_toFun := Continuous.subtype_mk ((contMDiff_ofSphere.continuous.comp
    (map_continuous (projection _))).prodMk
      (continuous_pi fun _ => continuous_outwardVectors _)) _

private theorem finrank_add_one (n : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

private theorem outwardFrame_succ (n : ℕ) (p : OrientedFrameBundle (sphereOrientation n))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    (outwardFrame n p).1.2 (Fin.cast (finrank_add_one n) i.succ) =
      ⟨ofSphere p.1.1, mfderiv (𝓡 n) (𝓡∂ (n + 1)) ofSphere p.1.1 (p.vec i)⟩ := by
  refine Eq.trans (b := tangentMap (𝓡 n) (𝓡∂ (n + 1)) ofSphere (p.1.2 i)) rfl ?_
  rw [← OrientedFrameBundle.totalSpaceMk_vec p]
  rfl

attribute [local instance] connectedSpace_sphere connectedSpace

/-- The spin structure of the unit sphere `Sⁿ`, for `n ≥ 1`, that a spin structure `σ` of the closed
unit ball of `ℝⁿ⁺¹` **induces on the boundary**.  Its value on a loop of frames of the sphere is the
value of `σ` on the loop of frames of the ball with the outward normal in front.

See more: klug-arf-proper-link p.22
Convention: the outward normal comes first; a spin structure is given by its values on the loops based at one frame. -/
def boundarySpin {n : ℕ} [NeZero n] {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (σ : SpinStructureB (orientation (n + 1)) (outwardFrame n p₀)) :
    SpinStructureB (sphereOrientation n) p₀ :=
  ⟨σ.1.comp (FundamentalGroup.map (outwardFrame n) p₀), fun p i j h g hg => by
    have h1 : Fin.cast (finrank_add_one n) i.succ ≠ Fin.cast (finrank_add_one n) j.succ :=
      fun e => h (Fin.succ_injective _ (Fin.cast_injective _ e))
    exact σ.2 _ _ _ h1 _ ((hg.map (outwardFrame n)).of_homotopic
      (FurtherNotions.SpinSurface.homotopic_comp_rotationLoop
        (fun p => ⟨rfl, outwardFrame_succ n p⟩) p h h1))⟩

end Published2.ClosedBall
