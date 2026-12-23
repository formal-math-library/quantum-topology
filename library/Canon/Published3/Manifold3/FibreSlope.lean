/-
The fibre slope on the boundary of a Seifert fibred 3-manifold.
-/
import Canon.Manifold3.SeifertFibred
import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Basic

/-!
# The fibre slope

The boundary tori of a Seifert fibred 3-manifold are unions of fibres.  The fibres on one boundary
torus are parallel circles, and their class, with either sign, is the fibre slope of that torus.
When two Seifert fibred 3-manifolds are glued along a boundary torus, their fibrations fit together
only if the fibre slopes agree.

## Main definitions

* `Published3.HasFibreSlope S γ`: the loop `γ` on the boundary has the fibre slope of the Seifert
  fibration `S`.
-/

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- The loop `γ` on the boundary of the 3-manifold `M` has the **fibre slope** of the Seifert
fibration `S` of `M`: it is freely homotopic, inside the boundary of `M`, to a loop `e` that runs
once around a fibre of `S`, in one direction or the other.

See more: boyer-clay-foliations-orders-representations p.7
See more: budney-jsj-knot-complements p.12
Convention: the slope is given by a loop on the boundary in place of its class, up to sign, in the first homology of a boundary torus; loops of a torus are freely homotopic exactly when they are homologous.
-/
def HasFibreSlope (S : Manifold3.SeifertFibration M) (γ : C(Circle, TopManifold.boundary 3 M)) :
    Prop :=
  ∃ e : C(Circle, TopManifold.boundary 3 M), Function.Injective e ∧
    Subtype.val '' Set.range e ∈ S.fibres.classes ∧ γ.Homotopic e

end Published3
