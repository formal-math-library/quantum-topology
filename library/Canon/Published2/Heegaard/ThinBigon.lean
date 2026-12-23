/-
The thin bigons between two circles of a Heegaard diagram that are small translates of one another.
-/
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Thin bigons

When the `i`-th circle of the second family of a Heegaard diagram is a small translate of the `i`-th
circle of the first family, the two circles cross in two points and are separated by two thin bigons
with these corners.

## Main definition

* `Published2.Heegaard.IsThinBigon α β i x y R`: the region `R` is one of the two bigons, with
  corners `x` and `y`.
-/

open Set Manifold3

namespace Published2.Heegaard

variable {S : Type*} [TopologicalSpace S] {n : ℕ}

/-- The set `R` is one of the two *thin bigons* that separate the circles `α i` and `β i` of a
diagram on the surface `S`, with corners `x` and `y`: the two circles meet in exactly two points,
`x` and `y`, and the closures of `R` and of another bigon region of the diagram meet in the same two
points.  So one side of each bigon is an arc of `α i` and the other one is an arc of `β i`.

See more: manolescu-ozsvath-khovanov-knot-floer p.14 ; sarkar-wang-algorithm-heegaard-floer p.4
Convention: the corners of a bigon region are the crossings in its closure, and their order plays no role; the other circles are free, and that `β i` is a small translate of `α i` is said by the two bigons. -/
structure IsThinBigon (α β : Fin n → Circle → S) (i : Fin n) (x y : S) (R : Set S) : Prop where
  /-- The region is an open disc with two corners. -/
  isPolygonRegion : IsPolygonRegion univ (circleSet α) (circleSet β) 2 R
  /-- The circles meet in `x` and `y` only. -/
  inter_eq : range (α i) ∩ range (β i) = {x, y}
  /-- The two points are different. -/
  ne : x ≠ y
  /-- A second bigon region meets the first one in the two points only. -/
  exists_closure_inter_eq : ∃ R', IsPolygonRegion univ (circleSet α) (circleSet β) 2 R' ∧
    closure R ∩ closure R' = {x, y}

/-- The two points lie in the closure of the region. -/
theorem IsThinBigon.subset_closure {α β : Fin n → Circle → S} {i : Fin n} {x y : S} {R : Set S}
    (h : IsThinBigon α β i x y R) : {x, y} ⊆ closure R := by
  obtain ⟨R', -, hR'⟩ := h.exists_closure_inter_eq
  exact hR' ▸ inter_subset_left

end Published2.Heegaard
