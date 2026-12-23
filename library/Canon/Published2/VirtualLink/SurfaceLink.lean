/-
Links in the thickening of a connected surface, and the reversal of the orientation of the surface.
-/
import Canon.Virtual.SurfaceLink

/-!
# Links in thickened surfaces

A virtual link is represented by a link in a thickened closed oriented surface each of whose
connected components meets the link.  In the thickening of a connected surface, such as the torus or
the sphere, every link with at least one component will do.

## Main definitions

* `Published2.VirtualLink.ofConnected hE o L hL`: the link `L` in the thickening of a connected
  surface with the orientation `o`.
* `Published2.VirtualLink.reverseSurface P`: the link `P` with the orientation of the surface
  reversed.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.VirtualLink

/-- A link `L` with at least one component in the interior of the thickened surface `S × [0, 1]`,
where `S` is a **connected closed surface** with the orientation `o`, as a link in a thickened
oriented surface.  For the torus `S = S¹ × S¹` it is a link in the thickened torus.

See more: kuperberg-what-is-a-virtual-link p.1
Convention: the link lies in the interior `S × (0, 1)` and has components, since it has to meet the surface. -/
def ofConnected {E H S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : finrank ℝ E = 2)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] [CompactSpace S] [BoundarylessManifold I S]
    [PreconnectedSpace S] (o : Manifold.Orientation I S) {n : ℕ} [NeZero n]
    (L : Knot.Link (I.prod (𝓡∂ 1)) (S × unitInterval) n)
    (hL : ∀ i t, 0 < ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) < 1) : Virtual.SurfaceLink where
  E := E
  H := H
  model := I
  finrank_eq := hE
  S := S
  orientation := o
  n := n
  link := L
  mem_interior := hL
  meets x := ⟨0, 0, by
    rw [PreconnectedSpace.connectedComponent_eq_univ x]
    exact Set.mem_univ _⟩

/-- The link `P` in a thickened surface `F × [0, 1]` with the **orientation of the surface
reversed**, a link in the thickening of `-F`.  The link and its heights are kept.

See more: carter-kamada-saito-stable-equivalence p.5 -/
def reverseSurface (P : Virtual.SurfaceLink) : Virtual.SurfaceLink :=
  { P with orientation := -P.orientation }

end Published2.VirtualLink
