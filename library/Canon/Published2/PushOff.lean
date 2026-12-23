/-
Parallel copies of links and of cores of solid tori.
-/
import Canon.Knot.Tube
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Push-offs

A neighbourhood of a knot is parametrised by the solid torus `S¹ × D²`, the knot being `S¹ × {0}`.
For every point `w` of the disc the circle `S¹ × {w}` runs alongside the knot: the knot has been
pushed off itself to the point `w` of its normal disc.

## Main definitions

* `Published2.PushOff.pushOff T w`: the smooth link that arises from a link when its components are
  pushed off along a tubular neighbourhood `T` to the points `w i`.
* `Published2.PushOff.parallelCurve f w`: the closed curve `z ↦ f (z, w)` in a space `X` that
  contains a solid torus `f : S¹ × D² → X`.
-/

open scoped Manifold ContDiff

namespace Published2.PushOff

section Link

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The *push-off* of the link `L` along the tubular neighbourhood `T` to the points `w i` of the
normal plane: its `i`-th component is `t ↦ T i (t, w i)`, which runs alongside the `i`-th component
of `L`, in the same direction.  A single component is pushed off by taking the corresponding
component of this link.

See more: clay-rolfsen-ordered-groups p.61
Convention: the source's parallel of a knot is the case `w i = 1`, on the boundary of the solid torus; here every component has its own point, which may also be `0`, where the component stays in place, or lie outside the unit disc, as a tube embeds `S¹ × ℂ`. -/
def pushOff (T : Knot.Tube L) (w : Fin n → ℂ) : Knot.Link (𝓡 3) M n where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun i t := T i (t, w i)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id contDiff_const
  periodic' i t := T.periodic i t _
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff i) (hasDerivAt_id t) (hasDerivAt_const t _)
      (Or.inl one_ne_zero) (T.mfderiv_injective i _)
  injective' _ _ _ _ h := ⟨(T.injective h).1, (T.injective h).2.2⟩

end Link

/-- The closed curve in the space `X` that runs alongside the core of a solid torus
`f : S¹ × D² → X` at the point `w` of the disc: `z ↦ f (z, w)`.  For `w = 0` it is the core, and for
`w = 1` the longitude, or parallel, on the boundary torus.

See more: clay-rolfsen-ordered-groups p.61
Convention: defined for every continuous map of the solid torus into a space and for every point of the closed disc; the source has an embedding into the 3-sphere and the points `0` and `1`. -/
noncomputable def parallelCurve {X : Type*} [TopologicalSpace X]
    (f : C(Circle × Metric.closedBall (0 : ℂ) 1, X)) (w : Metric.closedBall (0 : ℂ) 1) :
    C(Circle, X) where
  toFun z := f (z, w)

end Published2.PushOff
