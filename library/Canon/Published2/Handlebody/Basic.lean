/-
Handlebodies of dimension three.
-/
import Canon.Manifold3.Handlebody

/-!
# Handlebodies

A disc with `g` holes times an interval is the standard handlebody of genus `g`, and a topological
space is a handlebody of genus `g` when it is homeomorphic to this one. The two pieces of a
Heegaard splitting are handlebodies of the same genus.

## Main definitions

* `Published2.Handlebody.IsHandlebody g X`: the space `X` is a handlebody of genus `g`.
-/

namespace Published2.Handlebody

/-- The space `X` is a **handlebody of genus `g`**: it is homeomorphic to the product of the disc
with `g` holes and the unit interval.

See more: korinman-stated-skein-survey p.39
See more: sarkar-wang-algorithm-heegaard-floer p.2
See more: korinman-stated-skein-survey p.39 -/
def IsHandlebody (g : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ Manifold3.handlebody g)

end Published2.Handlebody
