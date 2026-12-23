/-
Vertex degrees of plumbed knot complements.
-/
import Canon.GukovManolescu.Zhat

/-!
# Vertex degrees of plumbed knot complements

A plumbing tree `Γ` with a distinguished vertex `v₀` describes a plumbed knot complement: the knot
is the component of `v₀` in the plumbed manifold of the other vertices.  The relative spinᶜ
structures have as labels the integer vectors with the parities of the degrees
(`Plumbing.Graph.IsSpinCLabel`), the edges at `v₀` counted.

## Main definitions

* `Published2.PlumbedKnot.degreeVector Γ`: the vector of the degrees.
-/

namespace Published2.PlumbedKnot

open Plumbing

/-- The vector `δ` of the degrees of the vertices of a plumbing graph `Γ`.  In the graph of a
plumbed knot complement the distinguished vertex is one of the vertices, so the edge that joins it
to another vertex counts in the degree of both.

See more: gukov-manolescu-two-variable-series p.30 -/
noncomputable def degreeVector {s : ℕ} (Γ : Graph s) : Fin s → ℤ := fun v => Γ.degree v

end Published2.PlumbedKnot
