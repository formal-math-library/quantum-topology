/-
Sets of rest points that no orbit of a flow connects.
-/
import Canon.Published2.Dynamics.GradientLike

/-!
# Orbits from one set of points to another

An orbit of a flow connects a point `p` with a point `q` if it tends to `p` as time goes to `-∞` and
to `q` as time goes to `+∞`. If no orbit leads from one set of critical points of a Morse function
to another, the function can be rearranged so that the first set lies above the second, or the two
can be separated by a surface transverse to the flow.

## Main definition

* `Published2.Dynamics.HasNoConnection φ K L`: no orbit of `φ` leads from `K` to `L`.
-/

namespace Published2.Dynamics

/-- The flow `φ` has *no connection from* `K` *to* `L`: the unstable set of `K` and the stable set of
`L` have no point in common, so no orbit comes from a point of `K` and goes to a point of `L`. For
the flow of a gradient-like field of a Morse function on a three-manifold, `K` the critical points
of index two and `L` those of index one this says that the function and the field are separable.

See more: jtz-naturality-mapping-class p.40 ; jtz-naturality-mapping-class p.47 ; standard
Convention: the source's condition on unstable and stable manifolds alone (its other clause is on birth-death points, which a Morse function lacks); `K` and `L` are any sets; a rest point is an orbit from itself to itself; `φ` runs along the field, in whose direction the Morse function increases. -/
def HasNoConnection {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (K L : Set X) : Prop :=
  Disjoint (unstableSet φ K) (stableSet φ L)

end Published2.Dynamics
