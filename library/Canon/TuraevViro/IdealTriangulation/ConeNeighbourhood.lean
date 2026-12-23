/-
Neighbourhoods of a point that are open cones.
-/
import Canon.Lemmas.Topology.OpenCone

/-!
# Open cone neighbourhoods

The open cone on a space `L` is the quotient of `[0, ∞) × L` in which `{0} × L` becomes one point,
the apex.  The open cone on the 2-sphere is a ball, with the apex at its centre.  The open cone on
any other closed surface is not a manifold at its apex.

## Main definitions

* `ComparisonTheorems.IdealTriangulation.IsOpenConeNeighbourhood p V L`: the neighbourhood `V` of the
  point `p` is an open cone on `L` with apex `p`.
-/

namespace ComparisonTheorems.IdealTriangulation

/-- The set `V` is an *open cone neighbourhood* of the point `p` over the space `L`: it is an open
neighbourhood of `p`, and there is a homeomorphism from `V` onto the open cone on `L` that takes `p`
to the apex.

See more: neumann-extended-bloch-group p.10
See more: neumann-extended-bloch-group p.26
See more: ayala-francis-tanaka-stratified p.6 -/
def IsOpenConeNeighbourhood {M : Type*} [TopologicalSpace M] (p : M) (V : Set M) (L : Type*)
    [TopologicalSpace L] : Prop :=
  IsOpen V ∧ ∃ (hp : p ∈ V) (e : V ≃ₜ Topology.OpenCone L), e ⟨p, hp⟩ = Topology.OpenCone.apex

end ComparisonTheorems.IdealTriangulation
