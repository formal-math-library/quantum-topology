import Canon.Published2.ThinPosition

/-!
# Thick levels

Between two consecutive critical values of a height function on a knot the number of points at a
level does not change.  It is larger than just outside when the lower critical value is that of a
minimum and the upper one that of a maximum.

## Main definition

* `Published2.ThinPosition.IsThickLevel K h t`: `t` is a thick level of the knot `K`.
-/

open scoped Manifold ContDiff

namespace Published2.ThinPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The level `t` is a **thick level** of the knot `K`, in general position with respect to the
height `h`: it lies between two consecutive critical values of the height on the knot, the lower one
taken at a local minimum and the upper one at a local maximum.

See more: scharlemann-thin-position p.12 -/
def IsThickLevel (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ) : Prop :=
  IsGeneric K h ∧ ∃ a b : ℝ, IsLocalMin (fun s => h (K 0 s)) a ∧ IsLocalMax (fun s => h (K 0 s)) b ∧
    t ∈ Set.Ioo (h (K 0 a)) (h (K 0 b)) ∧
      ∀ x ∈ criticalPoints K h, h x ∉ Set.Ioo (h (K 0 a)) (h (K 0 b))

end Published2.ThinPosition
