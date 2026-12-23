/-
The edges of a closed surface glued from triangles.
-/
import Canon.Published2.TriangleGluing.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Edges of a gluing of triangles

## Main definitions

* `Published2.TriangleGluing.edgeSetoid`, `Published2.TriangleGluing.Edge`: sides that are equal or
  glued to each other, and their classes, the edges of the surface.
* `Published2.TriangleGluing.edgeAt`: the edge on which a side lies.
* `Published2.TriangleGluing.IsLoop`: the sides whose two ends are one vertex of the surface.
* `Published2.TriangleGluing.boundary`: the boundary modulo 2 of a chain of triangles; that of a
  chain of edges is `Published2.TriangleGluing.edgeBoundary`.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- The **identification of the sides** of the triangles in the surface: two sides are identified
when they are equal or glued to each other.

See more: rst-traversing-three-manifold p.2 -/
def edgeSetoid : Setoid (τ × Fin 3) where
  r s s' := s' = s ∨ s' = g.partner s
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro s s' (rfl | rfl)
        exacts [.inl rfl, .inr (g.partner_partner s).symm]
      trans := by
        rintro s s' s'' (rfl | rfl) (rfl | rfl)
        exacts [.inl rfl, .inr rfl, .inr rfl, .inl (g.partner_partner s)] }

/-- The **edges** of the surface: the sides of the triangles, glued in pairs.

See more: rst-traversing-three-manifold p.12 -/
def Edge : Type u := Quotient g.edgeSetoid

/-- The **edge of the surface at a side** of a triangle: the image of the side.

See more: rst-traversing-three-manifold p.12 -/
def edgeAt (s : τ × Fin 3) : g.Edge := Quotient.mk _ s

/-- The side `s` is a **loop** of the surface: its two ends are the same vertex. The ends of the
side `(t, i)`, opposite the vertex `i`, are the corners `(t, i + 1)` and `(t, i + 2)`, modulo `3`.

See more: bonahon-wong-representations-III p.8 -/
def IsLoop (s : τ × Fin 3) : Prop := g.vertexAt (s.1, s.2 + 1) = g.vertexAt (s.1, s.2 + 2)

/-- The **boundary modulo 2** of chains of triangles. A chain gives each triangle a value modulo 2;
the value of its boundary at an edge is the sum of the values of the triangles on the two sides of
the edge. So the boundary of one triangle is the sum of its three sides, and a triangle with two
sides glued to each other does not contribute to their common edge.

See more: dklp-topological-quantum-memory p.7
Convention: triangles in place of the square plaquettes of the page; chains are arbitrary functions with values modulo 2, for finitely many triangles the formal sums. -/
def boundary : (τ → ZMod 2) →ₗ[ZMod 2] g.Edge → ZMod 2 where
  toFun z e := Quotient.lift (s := g.edgeSetoid) (fun s => z s.1 + z (g.partner s).1) (by
    rintro s s' (rfl | rfl)
    exacts [rfl, by rw [g.partner_partner, add_comm]]) e
  map_add' z w := funext fun e => Quotient.inductionOn e fun s => add_add_add_comm _ _ _ _
  map_smul' a z := funext fun e => Quotient.inductionOn e fun s => (mul_add _ _ _).symm

end Published2.TriangleGluing
