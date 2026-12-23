import Canon.Bordism.Basic
import Canon.Lemmas.Links2.ProjectionConnection.Tangent
import Canon.Manifold.Integral
import Canon.Published2.ProjectionConnection.PontryaginForm

/-!
# The first Pontryagin number of a four-manifold

## Main definitions

* `Published2.Bordism.pontryaginNumber`: the first Pontryagin number `p₁[M]` of a closed oriented
  four-manifold.
-/

open scoped Manifold

namespace Published2.Bordism

open ProjectionConnection

/-- The **first Pontryagin number** `p₁[M]` of a closed oriented four-manifold `M`: the integral
over `M` of the first Pontryagin form of its tangent bundle, which is a direct summand of a trivial
bundle.

Original citation: Milnor, Stasheff, Characteristic Classes, §16.
See more: standard notion (Freed, Bordism: old and new, (11.39)–(11.40); Robbin–Salamon, Introduction to
Differential Topology)
Convention: the form is taken for a chosen trivial bundle and a chosen projection onto the tangent bundle; the integral is the same for all of them. -/
noncomputable def pontryaginNumber (M : BordismB.ClosedOrientedManifold 4) : ℝ :=
  Manifold.integral (𝓡 4) M.orientation
    (pontryaginForm (exists_summand_tangentSpace (𝓡 4) M.carrier).choose_spec.some)

end Published2.Bordism
