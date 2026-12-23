/-
The monodromy of a framed knot of a thickened surface with respect to a spin structure.
-/
import Canon.Skein.Algebra
import Canon.Manifold.SpinStructure

/-!
# The spin monodromy of a framed knot

Let `F` be an oriented surface and `K` a framed knot of the thickened surface `F × ℝ`: a knot
with a vector field along it that is nowhere tangent to it.  The velocity of the knot and the
framing vector, completed by a third vector to a positively oriented frame, form a closed curve
in the bundle of oriented frames of `F × ℝ`.  A spin structure is a double covering of this
bundle, and the frame loop of `K` either lifts to a closed curve of the covering or does not:
this alternative is the monodromy of `K` with respect to the spin structure, an element of
`ℤ/2`.

The surface need not be connected.  A spin structure is taken in cohomological form, as the
mod 2 class of its double covering: for every frame a homomorphism from the fundamental group
of the frame bundle at that frame to `{1, -1}`, with value `-1` on the rotation loops, and these
homomorphisms correspond under the changes of base frame along paths.  A loop lifts to a closed
curve of the covering exactly when the homomorphism at its base frame is `1` on its class.  A
framed knot is given by a band, as for the framed links of this library.

## Main definitions

* `Skein.IsSpinMonodromy.SpinStructure o`: spin structures on an oriented manifold that need
  not be connected, as compatible homomorphisms on the fundamental groups of the frame bundle at
  all base frames.
* `Skein.IsSpinMonodromy σ b s`: the element `s` of `ℤ/2` is the monodromy of the framed knot of
  the band `b` with respect to the spin structure `σ` of the thickened surface.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Skein

section SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **spin structure** on the manifold `M` with orientation `o`, which need not be connected,
in cohomological form: a mod 2 class of the bundle of oriented frames of `M` with value `-1` on
the loops that turn a coordinate plane of a frame once around.  The class is given by its values
on loops at all base frames: for every positively oriented frame `p`, a homomorphism `ξ p` from
the fundamental group of the frame bundle at `p` to the group `{1, -1}` of units of `ℤ`.  The
homomorphisms at the two ends of a path of frames correspond under the change of base point
along the path, and each of them takes the value `-1` on the rotation loops
(`Manifold.IsSpinClass`).

It is the class of a double covering of the frame bundle whose restriction to each fibre is the
nontrivial double covering of the fibre: `ξ p` is `1` on the loops at `p` that lift to closed
curves of the covering, and `-1` on the others.  On a connected manifold the homomorphism at one
frame determines the others, and is a spin structure in the form `Manifold.SpinStructureB` at
that frame.  In dimension one there is no rotation loop, and every mod 2 class of the frame
bundle is one. -/
abbrev IsSpinMonodromy.SpinStructure (o : Manifold.Orientation I M) : Type _ :=
  {ξ : ∀ p : Manifold.OrientedFrameBundle o,
      FundamentalGroup (Manifold.OrientedFrameBundle o) p →* ℤˣ //
    (∀ (p q : Manifold.OrientedFrameBundle o) (γ : Path p q)
      (g : FundamentalGroup (Manifold.OrientedFrameBundle o) p),
      ξ q (FundamentalGroup.fundamentalGroupMulEquivOfPath γ g) = ξ p g) ∧
    ∀ p : Manifold.OrientedFrameBundle o, Manifold.IsSpinClass (ξ p)}

end SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The element `s` of `ℤ/2` is the **monodromy** of a framed knot of the thickened surface
`F × ℝ`, where `F` is a surface with orientation `o`, with respect to the spin structure `σ` of
`F × ℝ`.

The surface need not be connected.  The spin structure is an `IsSpinMonodromy.SpinStructure`: for
every frame `p` of `F × ℝ`, a homomorphism `σ.1 p` from the fundamental group of the bundle of
oriented frames at `p` to `{1, -1}`, with value `-1` on the rotation loops, the homomorphisms at
the two ends of a path of frames corresponding under the change of base point.  It is the class
of a double covering of the frame bundle: `σ.1 p` is `1` on the loops at `p` that lift to closed
curves of the covering and `-1` on the others.

The framed knot is given by a band `b : ℝ × ℝ → F × ℝ`, one embedded annulus in the sense of
`Skein.IsBandFamily`: the knot is the closed curve `t ↦ b (t, 0)`, of period `1`, and its framing
at the point of parameter `t` is the derivative of `b` across the band.  A *frame loop* of `b` is
a closed curve `φ` of positively oriented frames of `F × ℝ` such that, for every real `t`, the
frame `φ (exp (2πit))` has the velocity `∂b/∂t (t, 0)` of the knot as first vector and the
framing vector `∂b/∂s (t, 0)` as second vector; it is then a frame at the point `b (t, 0)`, and
its third vector is any vector completing the first two to a positively oriented basis.

The relation says: `b` is a band, `F × ℝ` has dimension three, and there is a frame loop `φ` of
`b` such that the homomorphism of `σ` at the frame `φ 1` takes the value `(-1) ^ s` on the class
of the loop `t ↦ φ (exp (2πit))`, `0 ≤ t ≤ 1`.  So `s = 0` when the lift of the frame loop closes
up and `s = 1` when it does not.

See more: bonahon-wong-quantum-traces p.11
See more: bonahon-wong-quantum-traces p.12
See more: bonahon-wong-quantum-traces p.11
See more: bonahon-wong-quantum-traces p.12
Convention: the spin structure is given on the thickened surface `F × ℝ` (the line for the interval), as the mod 2 class of its double covering; frames are positive bases (velocity, framing vector, any third vector), not orthonormal ones; the knot is given by a parametrised band. -/
def IsSpinMonodromy {o : Manifold.Orientation I F}
    (σ : IsSpinMonodromy.SpinStructure (thickenedOrientation o))
    (b : ℝ × ℝ → F × ℝ) (s : ZMod 2) : Prop :=
  IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => b) ∧
    ∃ (h : 3 = finrank ℝ (E × ℝ))
      (φ : C(Circle, Manifold.OrientedFrameBundle (thickenedOrientation o))),
      (∀ t : ℝ,
        (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
            ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (1, 0)⟩ ∧
          (φ (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
            ⟨b (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (t, 0) (0, 1)⟩) ∧
        σ.1 (φ 1) (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop φ))) = (-1) ^ s.val

end Skein
