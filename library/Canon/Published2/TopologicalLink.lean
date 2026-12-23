/-
Links in a topological space: embeddings of a finite disjoint union of circles.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Links in a topological space

A link in a topological space is given by a finite family of closed curves, parametrized by the
unit circle, that together embed the disjoint union of as many circles.  The curves need not be
smooth or polygonal, so that wild links are allowed.  Smooth links in a manifold are `Knot.Link`,
and tame links of the 3-sphere are singled out by `Knot.IsTameLink`.

## Main definition

* `Published2.IsTopologicalLink L`: the family `L` of closed curves is a link.
-/

namespace Published2

/-- The closed curves `L 0, …, L (n - 1)` in a topological space `M`, parametrized by the unit
circle, form a *link* with `n` components if together they are an embedding of the disjoint union
of `n` circles: the map `(i, z) ↦ L i z` from this disjoint union to `M` is injective, and a
homeomorphism onto its image.  A knot is the case `n = 1`.

See more: kotorii-mizusawa-implementation-habegger-lin p.1
Convention: `M` is any topological space, the case of the source being the 3-sphere; the components are numbered and parametrized, and their number may be zero. -/
def IsTopologicalLink {M : Type*} [TopologicalSpace M] {n : ℕ} (L : Fin n → Circle → M) : Prop :=
  Topology.IsEmbedding fun x : Σ _ : Fin n, Circle => L x.1 x.2

end Published2
