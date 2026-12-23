/-
The homeomorphism of link complements induced by an ambient isotopy.
-/
import Canon.Knot.Complement
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Ambient isotopies and link complements

An ambient isotopy that carries a link onto another one moves the points outside the first link to
the points outside the second.  So the complements of equivalent links are homeomorphic, and their
topological invariants, such as the knot group, are invariants of links.

## Main definition

* `Published2.AmbientIsotopy.complementHomeomorph`: the homeomorphism of the complements.
-/

open scoped Manifold

namespace Published2

namespace AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {n : ℕ}

/-- The *homeomorphism of link complements* induced by an ambient isotopy `ψ` that carries the link
`L` onto the link `L'`: a point outside `L` goes to the point outside `L'` at which `ψ` makes it
arrive at the time `1`.

See more: kegel-legendrian-knot-complement p.3
See more: purcell-hyperbolic-knot-theory p.14
Convention: the links lie in any Hausdorff smooth manifold; `ψ` carries the set of points of `L` onto that of `L'`, and may permute the components and change their parametrisations. -/
noncomputable def complementHomeomorph (ψ : AmbientIsotopy I M) {L L' : Knot.Link I M n}
    (h : ψ.stage 1 '' L.carrier = L'.carrier) : L.complement ≃ₜ L'.complement :=
  (ψ.stage 1).toHomeomorph.subtype fun x => by
    change x ∉ L.carrier ↔ ψ.stage 1 x ∉ L'.carrier
    exact h ▸ not_congr (ψ.stage 1).injective.mem_set_image.symm

end AmbientIsotopy

end Published2
