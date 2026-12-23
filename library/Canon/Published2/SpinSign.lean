import Canon.Manifold.SpinStructure
import Canon.Skein.FramedLink

/-!
# The sign of a framed link in a spin 3-manifold

Along a framed knot in an oriented 3-manifold the velocity and the framing vector are the first two
vectors of a closed curve of frames. A spin structure is a double covering of the bundle of frames,
so this curve lifts to a closed curve or it does not. These alternatives give the knot a sign, and a
framed link has the product of the signs of its components. Under the change of the parameter from
`A` to `-A` the class of a framed link in the Kauffman bracket skein module is multiplied by its
sign.

## Main definitions

* `Published2.IsSpinSign σ b ε`: the sign of a framed link for a spin structure.
-/

open scoped Manifold
open Module Manifold

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]

/-- `ε` is the *sign* of a framed link of the connected oriented 3-manifold `M` for the spin
structure `σ`. The components of the link are given by bands: the `i`-th knot is `t ↦ b i (t, 0)`,
of period `1`, and its framing is the derivative of `b i` across the band. Along this knot runs a
closed curve `φ i` of positively oriented frames, with the velocity as first and the framing vector
as second vector. The sign of the knot is `-1` if the curve lifts to a closed curve in the double
covering of the frame bundle that `σ` is, which means that `σ` has the value `1` on it; otherwise
the sign is `1`, as for the trivial knot with the framing of a disc. The sign of the link is the
product of the signs of its components.

See more: przytycki-sikora p.5
See more: bonahon-wong-representations-I p.11
Convention: the sign is `(-1) ^ Spin(K)` for a knot `K`; the link is given with bands that parametrise it; frames need not be orthonormal, and their third vector is free. -/
def IsSpinSign {o : Manifold.Orientation I M} {p₀ : OrientedFrameBundle o}
    (σ : SpinStructureB o p₀) {n : ℕ} (b : Fin n → ℝ × ℝ → M) (ε : ℤˣ) : Prop :=
  Skein.IsBandFamily I b ∧
    ∃ (h : 3 = finrank ℝ E) (φ : Fin n → C(Circle, OrientedFrameBundle o))
      (g : Fin n → FundamentalGroup (OrientedFrameBundle o) p₀),
      (∀ i (t : ℝ),
        (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (1, 0)⟩ ∧
          (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (0, 1)⟩) ∧
      (∀ i, FundamentalGroup.RepresentsLoop (g i) (φ i)) ∧
      ε = ∏ i, -σ.1 (g i)

end Published2
