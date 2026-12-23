/-
The oriented frame bundle of the sphere as a space of tuples of vectors.
-/
import Canon.Lemmas.Links2.SphereFrames

/-!
# The frame bundle of the sphere

## Main definitions

* `Published2.sphereFrameHomeomorph n`: the oriented frame bundle of the sphere `Sⁿ` is the space of
  its frames as tuples of vectors of `ℝⁿ⁺¹`.
-/

noncomputable section

namespace Published2

/-- The **frame bundle of the sphere** as a space of tuples of vectors.  The homeomorphism from the
bundle of positively oriented frames of the unit sphere `Sⁿ` of `ℝⁿ⁺¹`, with its standard
orientation, to the space of frames of the sphere: it sends the frame `v₁, …, vₙ` of the tangent
space at `x` to `(x, dι v₁, …, dι vₙ)`, where `dι` is the differential at `x` of the inclusion of
the sphere into `ℝⁿ⁺¹`.

See more: standard textbooks -/
def sphereFrameHomeomorph (n : ℕ) :
    Manifold.OrientedFrameBundle (Manifold.sphereOrientation n) ≃ₜ sphereFrames n :=
  SphereFrames.isHomeomorph_ofFrame.homeomorph SphereFrames.ofFrame

end Published2
