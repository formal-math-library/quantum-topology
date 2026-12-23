/-
Complexes of dimension two without free edges, with orientable regions.
-/
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Signed complexes of dimension two

The complexes onto which we collapse a four-manifold before drawing a shadow without boundary:
they consist of triangles, at least two at each edge, and have orientations of all regions.

* `HandleCalculus.Shadow.IsSignedCore`: these complexes.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The faces lie in triangles, every edge is in at least two of them, and signs on the triangles
are opposite across the edges in exactly two. -/
structure IsSignedCore (K : SimplicialComplex ℝ E) : Prop where
  card_le : ∀ s ∈ K.faces, s.card ≤ 3
  exists_triangle : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t
  two_le : ∀ a b : E, a ≠ b → ({a, b} : Finset E) ∈ K.faces →
    2 ≤ {t | t ∈ K.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t}.ncard
  orientable : Nonempty K.RegionOrientation

end HandleCalculus.Shadow
