/-
Twisting a 3-manifold and its links along an unknotted circle.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rolfsen twists

Cut a 3-manifold open along an embedded disc, turn one of the two sides by `n` full turns and glue
them together again.  Off the boundary circle of the disc this is a homeomorphism, and it carries
the links that miss the circle to other links: the strands through the disc get `n` full twists.

The disc is given by a chart `φ : ℂ × ℝ → M`, as for `Knot.BoundsFlatDisc`: it is the image of the
unit disc of the plane `ℂ × {0}`.

## Main definitions

* `Published3.IsRolfsenTwist φ n T`: the bijection `T` of `M` is the Rolfsen twist of order `n`.
* `Published3.IsTwistedAlong φ n L L'`: the link `L'` arises from the link `L` by `n` full twists.
-/

namespace Published3

/-- The unit circle of the plane `ℂ × {0}`, the boundary of the unit disc of this plane. -/
def modelCircle : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ = 1 ∧ p.2 = 0}

/-- The **meridian angle** of the point `(x, t)` about the unit circle of the plane `ℂ × {0}`.  It
vanishes in this plane outside the unit disc, grows by `2π` along every small loop that runs once
around the circle, and jumps from `-π` to `π` on the way up through the disc. -/
noncomputable def meridianAngle (p : ℂ × ℝ) : ℝ :=
  Complex.arg ⟨‖p.1‖ ^ 2 + p.2 ^ 2 - 1, 2 * p.2⟩

/-- The bijection `T` of the space `M` is a **Rolfsen twist** of order `n` along the circle that the
chart `φ` makes of the unit circle of `ℂ × {0}`.  It fixes every point of the circle and every
point off the chart, and it is a homeomorphism off the circle.  In the chart it turns each point
`(x, t)` about the axis `x = 0` by an angle that jumps by `n` full turns at the unit disc: this
angle is `-n` times the meridian angle, up to a continuous real function `b` of `(‖x‖, t)` that has
a limit `β` at infinity.

See more: kegel-legendrian-knot-complement p.3
See more: kegel-legendrian-knot-complement p.4
Convention: for a chart that preserves orientation and `n > 0` the strands through the disc get `n` right-handed full twists; `b` may be any such function for which `T` is continuous, and the twist does not depend on it up to isotopy off the circle; `M` is any space, meant to be a 3-manifold. -/
def IsRolfsenTwist {M : Type*} [TopologicalSpace M] (φ : ℂ × ℝ → M) (n : ℤ) (T : M ≃ M) : Prop :=
  Topology.IsOpenEmbedding φ ∧ (∀ y ∉ φ '' modelCircleᶜ, T y = y) ∧
    ContinuousOn T (φ '' modelCircle)ᶜ ∧ ContinuousOn T.symm (φ '' modelCircle)ᶜ ∧
    ∃ (b : ℝ × ℝ → ℝ) (β : ℝ), ContinuousOn b {q | 0 ≤ q.1 ∧ q ≠ (1, 0)} ∧
      Filter.Tendsto b (Filter.cocompact (ℝ × ℝ)) (nhds β) ∧ ∀ p ∉ modelCircle, T (φ p) =
        φ (Complex.exp ((b (‖p.1‖, p.2) - n * meridianAngle p : ℝ) * Complex.I) * p.1, p.2)

/-- The link `L'` arises from the link `L` by `n` **full twists** along the circle that the chart
`φ` makes of the unit circle of `ℂ × {0}`: the link `L` misses the circle, and a Rolfsen twist of
order `n` along the circle carries `L` to `L'`.

See more: kegel-legendrian-knot-complement p.4
See more: thurston-gt3m-notes p.162
Convention: the components keep their numbers and parametrizations; the circle itself is not a component of the two links. -/
def IsTwistedAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {m : ℕ} (φ : ℂ × ℝ → M) (n : ℤ) (L L' : Knot.Link I M m) : Prop :=
  Disjoint L.carrier (φ '' modelCircle) ∧
    ∃ T : M ≃ M, IsRolfsenTwist φ n T ∧ ∀ i t, L' i t = T (L i t)

end Published3
