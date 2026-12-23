/-
The spin structure of a framed manifold and of a manifold immersed in a vector space.
-/
import Canon.Lemmas.Links2.SpinStructure.VectorSpace
import Canon.Published2.SpinStructure.Pullback

/-!
# Spin structures from framings and immersions

A framing of a connected oriented manifold, a positively oriented frame at every point that depends
continuously on the point, gives a spin structure.  An oriented vector space has exactly one spin
structure, and a manifold immersed in a vector space of the same dimension inherits it.

## Main definitions

* `Published2.SpinStructure.ofFraming s hs p₀`: the spin structure of the framing `s`.
* `Published2.SpinStructure.ofImmersion hf hc h p₀`: the spin structure of an immersion `f`.
-/

open scoped Manifold
open Manifold Module Published2.OrientedFrames

noncomputable section

namespace Published2.SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Manifold.Orientation I M}

/-- The **spin structure of a framing** of a connected oriented manifold `M`.  The framing is a
continuous map `s` that gives every point a positively oriented frame at this point.  Its spin
structure is the one that takes the value `1` on every loop of frames of `s`; there is exactly one,
by `existsUnique_framing`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.227.
See more: Nicolaescu, Notes on the Reidemeister Torsion
Convention: frames are all positive bases, not orthonormal ones. -/
def ofFraming (s : C(M, OrientedFrameBundle o)) (hs : ∀ x, projection o (s x) = x)
    (p₀ : OrientedFrameBundle o) : SpinStructureB o p₀ :=
  (existsUnique_framing s hs p₀).choose

/-- The **spin structure of an immersion** `f` of a connected oriented manifold `M` in an oriented
real vector space `V` of the same dimension, such as `ℝⁿ` or the quaternions, that preserves the
orientation: the pull-back of the spin structure of `V`, of which there is exactly one by
`existsUnique_vectorSpace`.  The differential of `f` identifies the tangent spaces of `M` with `V`,
and the spin structure is that of the framings of `M` that come from a basis of `V`.

See more: standard textbooks
Convention: the immersion has codimension zero: its differential is bijective and preserves the orientation at every point. -/
def ofImmersion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))} {f : M → V}
    (hf : o.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) f) (hc : ContMDiff I 𝓘(ℝ, V) 1 f)
    (h : finrank ℝ E = finrank ℝ V) (p₀ : OrientedFrameBundle o) : SpinStructureB o p₀ :=
  pullback hf hc h (existsUnique_vectorSpace _).choose

end Published2.SpinStructure
