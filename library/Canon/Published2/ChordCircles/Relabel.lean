/-
Isomorphisms of spaces of chord diagrams given by bijections of the circles.
-/
import Canon.Lemmas.ChordDiagram.Relabel

/-!
# Renumbering the circles of chord diagrams

A homeomorphism `f : X → Y` of oriented one-dimensional manifolds, here unions of circles, carries
chord diagrams on `X` to chord diagrams on `Y` and induces an isomorphism `𝒜(X) ≅ 𝒜(Y)`. As chord
diagrams are taken up to orientation preserving homeomorphisms of each circle, the isomorphism is
determined by the bijection that `f` gives between the circles of `X` and those of `Y`.

## Main definitions

* `Published2.ChordCircles.relabel`: the isomorphism of the spaces of chord diagrams modulo the
  four-term relations.
* `Published2.ChordCircles.relabelReduced`: the isomorphism of the spaces of chord diagrams modulo
  the four-term and the one-term relations.
-/

noncomputable section

namespace Published2.ChordCircles

open ChordDiagram

variable {k l : ℕ} (R : Type*) [CommRing R]

/-- The isomorphism `𝒜(X) ≅ 𝒜(Y)` of the spaces of chord diagrams modulo the four-term relations,
for a union `X` of `k` numbered oriented circles and a union `Y` of `l` such circles, induced by an
orientation preserving homeomorphism from `X` to `Y` that carries the circle `c` of `X` to the
circle `e c` of `Y`. It sends the class of a diagram `D` to the class of the diagram in which
every chord has kept its end points while the circle `c` has got the number `e c`.

See more: le-murakami-universal-vk-arxiv p.2
Convention: the supports are unions of circles, without intervals, and the homeomorphism is given by the bijection `e` of the circles, on which alone the isomorphism depends; a bijection exists only for `k = l`, and then the map is the renumbering of the circles by the permutation `e`. -/
def relabel (e : Fin k ≃ Fin l) : Space R k ≃ₗ[R] Space R l :=
  match l, e, Fin.equiv_iff_eq.mp ⟨e⟩ with
  | _, e, rfl => Space.reindex R e

/-- The isomorphism of the spaces of unframed chord diagrams, that is, modulo the four-term and the
one-term relations, on `k` and on `l` numbered oriented circles, induced by an orientation
preserving homeomorphism that carries the circle `c` to the circle `e c`. It sends the class of a
diagram `D` to the class of the diagram in which every chord has kept its end points while the
circle `c` has got the number `e c`.

See more: le-murakami-universal-vk-arxiv p.2
Convention: the source has the isomorphism modulo the four-term relations, and this is the map that it induces modulo the one-term relations as well; the homeomorphism is given by the bijection `e` of the circles, on which alone the isomorphism depends. -/
def relabelReduced (e : Fin k ≃ Fin l) : ReducedSpace R k ≃ₗ[R] ReducedSpace R l :=
  match l, e, Fin.equiv_iff_eq.mp ⟨e⟩ with
  | _, e, rfl => ReducedSpace.reindex R e

end Published2.ChordCircles

end
